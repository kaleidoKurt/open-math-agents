"""Replay with PYTHON replay.py FORMAL_CONJECTURES LEAN PRIVATE_BUILD_DIRECTORY."""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

if len(sys.argv) != 4:
    raise SystemExit(__doc__)
package = Path(__file__).resolve().parent
fc, lean, out = (Path(arg).resolve() for arg in sys.argv[1:])
pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
if subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip() != pin:
    raise SystemExit("Use the specified formal-conjectures revision.")
if out == fc or fc in out.parents or out == package or package in out.parents:
    raise SystemExit("Choose a build directory separate from the sources.")
out.mkdir(parents=True, exist_ok=True)
libraries = [out, fc / ".lake/build/lib/lean",
             *sorted(fc.glob(".lake/packages/*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))
originals = ["FormalConjectures/ErdosProblems/396.lean",
             "FormalConjectures/ErdosProblems/727.lean",
             "FormalConjectures/Wikipedia/Schinzel.lean"]
registered = sorted((package / "OMAReductions").glob("*.lean"), key=lambda path: len(path.name))
modules = ["NormalizedCRT", "QuotientSupply", "ExclusiveRoots", "WindowTransfers", "ResidueCarry", "PolynomialCarry", "WindowBridge",
           "DirectTests", "Aligned727", "ExactHypotheses", "Originals"]
for source, relative in ([(fc / name, Path(name)) for name in originals] +
                         [(p, p.relative_to(package)) for p in registered] +
                         [(package / (name + ".lean"), Path(name + ".lean")) for name in modules]):
    local = out / relative
    local.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, local)
    run = subprocess.run([lean, "-o", local.with_suffix(".olean"), local],
                         cwd=out, env=env, text=True, capture_output=True)
    log = run.stdout + run.stderr
    if run.returncode:
        raise SystemExit(log)
    audited = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", log)
    for theorem, axioms in audited:
        if set(re.findall(r"[\w.]+", axioms)) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((theorem, axioms))
    if relative.name == "Originals.lean":
        assert any(name == "Erdos396.SchinzelRoute.both_originals" for name, _ in audited)
    if relative.name == "ExactHypotheses.lean":
        assert len(audited) == 1 and audited[0][0].endswith(".main")
    print(relative, "passed", ", ".join(name for name, _ in audited), flush=True)
subprocess.run([sys.executable, "-B", package / "verify.py"], cwd=package, check=True)

