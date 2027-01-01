EXPECTED_SHA = 'a2dd0ac60a44760f65b1257499b57722189d3304b3b78a3d7bbb893814c46c42'
PARTS = [{'start': 0, 'end': 15915, 'header': '', 'footer': '', 'count': 1046}, {'start': 15915, 'end': 30004, 'header': 'import QBIStage00\n\nnoncomputable section\nset_option maxHeartbeats 12000000\nopen scoped BigOperators\n\n', 'footer': '\nend QBIR88Hadamard\n', 'count': 842}, {'start': 30004, 'end': 45047, 'header': 'import QBIStage01\n\nnoncomputable section\nset_option maxHeartbeats 12000000\nopen scoped BigOperators\nnamespace QBIR88Hadamard\nnoncomputable section\nset_option maxHeartbeats 1000000\nset_option Elab.async false\nset_option maxErrors 10000\nset_option maxRecDepth 4096\nset_option synthInstance.maxHeartbeats 50000\nset_option linter.unusedVariables false\nset_option linter.unnecessarySeqFocus false\n\n', 'footer': '\nend QBIR88Hadamard\n', 'count': 1374}, {'start': 45047, 'end': 59899, 'header': 'import QBIStage02\n\nnoncomputable section\nset_option maxHeartbeats 12000000\nopen scoped BigOperators\nnamespace QBIR88Hadamard\nnoncomputable section\nset_option maxHe
import hashlib, json, pathlib, re, sys
P=pathlib.Path
source=P('QBI.lean').read_bytes().replace(b'\r\n', b'\n')
if hashlib.sha256(source).hexdigest() != EXPECTED_SHA:
    raise SystemExit('QBI.lean differs from R90; install the supplied R90 source before using this split.')
lines=source.decode('utf-8').splitlines(keepends=True)
for i,p in enumerate(PARTS):
    body=''.join(lines[p['start']:p['end']])
    P(f'QBIStage{i:02d}.lean').write_text(p['header']+body+p['footer'],encoding='utf-8')
    assert len(re.findall(r'^\s*#print axioms\s+\S+\s*$',body,re.M))==p['count']
if len(sys.argv)>1:
    i=int(sys.argv[1]); h=hashlib.sha256()
    for name in ['lean-toolchain','lakefile.toml','lake-manifest.json','split_qbi.py']+[f'QBIStage{j:02d}.lean' for j in range(i+1)]:
        h.update(P(name).read_bytes())
    print('key='+h.hexdigest())
