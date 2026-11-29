"""Usage: python3 replay.py FORMAL_CONJECTURES LEAN PRIVATE_BUILD_DIRECTORY"""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys

if len(sys.argv) != 4:
    raise SystemExit(__doc__)
source = Path(__file__).resolve().parent
fc, lean, out = (Path(p).resolve() for p in sys.argv[1:])
if out == fc or fc in out.parents or out == source.parent or source.parent in out.parents:
    raise SystemExit("Use a private output directory separate from both source trees.")
if subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip() != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
    raise SystemExit("This proof uses formal-conjectures revision 9097e2f90e66.")
if hashlib.sha256((source / "Certificate.lean").read_bytes()).hexdigest() != "6a09e36884aa3f6962d9d77a488d2173242ce47acc8a4d2d5396ea3fa4b3fe42":
    raise SystemExit("The standalone proof differs from the checked source.")
out.mkdir(parents=True, exist_ok=True)
libraries = [out, fc / ".lake/build/lib/lean", *sorted(fc.glob(".lake/packages/*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))
catalogue = [Path("FormalConjectures/ErdosProblems/396.lean"), Path("FormalConjectures/ErdosProblems/727.lean"),
             Path("FormalConjectures/Wikipedia/Schinzel.lean")]
registered = sorted((source.parent / "OMAReductions").glob("*.lean"), key=lambda p: len(p.name))
files = ([(fc / name, name) for name in catalogue] +
         [(p, p.relative_to(source.parent)) for p in registered] +
         [(source.parent / name, Path(name)) for name in ("Aligned727.lean", "Originals.lean")] +
         [(source / name, Path(name)) for name in ("Certificate.lean", "UnderSchinzel.lean")])
required = {"OMA.solution", "Erdos396.SchinzelRoute.under_schinzel", "Erdos396.SchinzelRoute.aligned_under_schinzel"}
for src, name in files:
    target = out / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, target)
    result = subprocess.run([lean, "-o", target.with_suffix(".olean"), target],
                            env=env, cwd=out, capture_output=True, text=True)
    log = result.stdout + result.stderr
    if result.returncode:
        raise SystemExit(log)
    if name.name == "UnderSchinzel.lean":
        audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log)
        assert {n for n, _ in audits} == required, log
        for theorem, axioms in audits:
            assert set(re.findall(r"[\w.]+", axioms)) <= {"propext", "Classical.choice", "Quot.sound"}, (theorem, axioms)
        print(log.strip())
    print(name, "passed", flush=True)
