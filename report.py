import re, json, hashlib, os, io
from contextlib import redirect_stdout
from pathlib import Path
from collections import Counter
root = Path('verification')
root.mkdir(exist_ok=True)
src = Path('QBI.lean')
source = src.read_text()
log = (root/'lean.log').read_text(errors='replace') if (root/'lean.log').exists() else ''
try:
    status = int((root/'exit.txt').read_text())
except (OSError, ValueError):
    status = None
expected = re.findall(r'^\s*#print axioms\s+(\S+)\s*$', source, re.M)
pairs = re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.M)
pairs += [(n,'') for n in re.findall(r"^'([^']+)' does not depend on any axioms", log, re.M)]
allowed = {'propext','Classical.choice','Quot.sound'}
bad = {}
for n,a in pairs:
    axioms = set(re.findall(r'[^,\s]+',a))
    if axioms - allowed:
        bad.setdefault(n, set()).update(axioms)
bad = {n: sorted(a) for n,a in bad.items()}
counts = Counter(n for n,a in pairs)
registrations = Counter(expected)
duplicate_expected = {n:c for n,c in registrations.items() if c != 1}
duplicates = {n:c for n,c in counts.items() if c != 1}
missing = sorted(set(expected)-set(counts))
unexpected = sorted(set(counts)-set(expected))
# Retain complete multiline diagnostics, stopping at the next diagnostic or axiom report.
header = re.compile(r'^(?:.*?:\s+)?(error|warning|info)(?:\([^)]*\))?:', re.I)
axiom_header = re.compile(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)")
errors, warnings = [], []
current = None
for line in log.splitlines():
    match = header.match(line)
    if match:
        current = None
        kind = match.group(1).lower()
        if kind in ('error','warning'):
            current = [line]
            (errors if kind == 'error' else warnings).append(current)
    elif axiom_header.match(line):
        current = None
    elif current is not None:
        current.append(line)
errors = ['\n'.join(x).rstrip() for x in errors]
warnings = ['\n'.join(x).rstrip() for x in warnings]
accepted = sum(n in registrations and registrations[n]==1 and counts[n]==1 and n not in bad for n in counts)
ok = bool(expected) and status == 0 and accepted == len(expected) and not any([bad,duplicates,duplicate_expected,missing,unexpected,errors,warnings])
report = dict(expected=len(expected), reports=len(pairs), accepted=accepted, lean_exit=status, missing=missing, unexpected=unexpected, duplicates=duplicates, duplicate_expected=duplicate_expected, disallowed=bad, errors=errors, warnings=warnings, source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(), green=ok)
(root/'verification.json').write_text(json.dumps(report,indent=2))
output = io.StringIO()
with redirect_stdout(output):
    print('QBI formal verification | report v3')
    print(f'Reports: {len(pairs)} / {len(expected)}')
    print(f'Accepted reports: {accepted} / {len(expected)}')
    print(f'Lean exit: {status} | Errors: {len(errors)} | Warnings: {len(warnings)}')
    print(f'Missing: {len(missing)} | Unexpected: {len(unexpected)} | Duplicates: {len(duplicates)} | Duplicate registrations: {len(duplicate_expected)} | Disallowed: {len(bad)}')
    if not ok:
        for label, value in [('Missing reports',missing),('Unexpected reports',unexpected),('Duplicate reports',duplicates),('Duplicate registrations',duplicate_expected),('Disallowed dependencies',bad)]:
            if value:
                print(f'{label}: {json.dumps(value, ensure_ascii=False)}')
        for label, blocks in [('Lean errors',errors),('Lean warnings',warnings)]:
            if blocks:
                print(f'--- {label} ---')
                print('\n\n'.join(blocks))
        # Only fall back to non-axiom output for an unexplained Lean failure.
        if status != 0 and not errors:
            print('--- Unclassified Lean diagnostics ---')
            residual = '\n'.join(line for line in log.splitlines() if not axiom_header.match(line)).strip()
            print(residual or '(No diagnostic output available; check setup steps.)')
        if not expected:
            print('No axiom registrations found in QBI.lean.')
    print('Verification: GREEN (PASSED)' if ok else 'Verification: NOT GREEN')
    print(f"Source SHA256: {report['source_sha256']}")
    print(f"Axiom audit: {'PASSED' if not any([bad, missing, unexpected, duplicates, duplicate_expected]) and expected else 'FAILED'}")
text = output.getvalue()
print(text, end='', flush=True)
(root/'report.txt').write_text(text)
if os.environ.get('GITHUB_STEP_SUMMARY'):
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a', encoding='utf-8') as summary:
        summary.write('## QBI formal verification\n\n```text\n' + text + '```\n')
if not ok: raise SystemExit(1)
