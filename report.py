import re, json, hashlib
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
