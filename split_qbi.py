import hashlib
import pathlib
import re
import sys

P = pathlib.Path
EXPECTED_SHA = "a2dd0ac60a44760f65b1257499b57722189d3304b3b78a3d7bbb893814c46c42"
BOUNDS = [0, 15915, 30004, 45047, 59899, 75074, 90108,
          105064, 119952, 134501, 149959, 164973, 180091, 186417]
COUNTS = [1046, 842, 1374, 1162, 1790, 1055, 752,
          619, 604, 544, 770, 620, 188]
source = P("QBI.lean").read_bytes().replace(b"\r\n", b"\n")
actual = hashlib.sha256(source).hexdigest()
if actual != EXPECTED_SHA:
    raise SystemExit("Source SHA mismatch: " + actual)
lines = source.decode("utf-8").splitlines(keepends=True)
assert len(lines) == BOUNDS[-1]
assert sum(COUNTS) == 11366
for i, count in enumerate(COUNTS):
    body = "".join(lines[BOUNDS[i]:BOUNDS[i+1]])
    assert len(re.findall(r"^\s*#print axioms\s+\S+\s*$", body, re.M)) == count
    header = ""
    if i:
        header = f"import QBIStage{i-1:02d}\n\n"
        header += "noncomputable section\n"
        header += "set_option maxHeartbeats 12000000\n"
        header += "open scoped BigOperators\n"
    if i >= 2:
        header += "namespace QBIR88Hadamard\n"
        header += "noncomputable section\n"
        header += f"set_option maxHeartbeats {1000000 if i < 5 else 12000000}\n"
        header += "set_option Elab.async false\n"
        header += "set_option maxErrors 10000\n"
        header += "set_option maxRecDepth 4096\n"
        header += f"set_option synthInstance.maxHeartbeats {50000 if i < 5 else 600000}\n"
        header += "set_option linter.unusedVariables false\n"
        header += "set_option linter.unnecessarySeqFocus false\n"
    if i == 12:
        header += "section\n"
        footer = ""
    else:
        footer = ""
    if i == 12:
        assert body.endswith("end QBIR88Hadamard\n")
        body = body[:-len("end QBIR88Hadamard\n")] + "end\nend QBIR88Hadamard\n"
    P(f"QBIStage{i:02d}.lean").write_text(header + body + footer, encoding="utf-8")
if len(sys.argv) > 1:
    i = int(sys.argv[1])
    h = hashlib.sha256()
    names = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "split_qbi.py"]
    names += [f"QBIStage{j:02d}.lean" for j in range(i+1)]
    for name in names:
        h.update(P(name).read_bytes())
    print("key=" + h.hexdigest())
