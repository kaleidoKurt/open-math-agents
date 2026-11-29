"""Replay the integer certificates and kernel-check the actual-prime theorems."""
import os
from pathlib import Path
import re
import subprocess
import sys


here = Path(__file__).resolve().parent
if not __debug__:
    sys.exit("Run without Python optimization so every arithmetic assertion is checked.")
integer_only = sys.argv[1:] == ["--integers-only"]
if not integer_only and len(sys.argv) != 4:
    sys.exit("usage: replay.py --integers-only | FORMAL_CHECKOUT LEAN_BINARY BUILD_DIR")

scripts = ("signs.py", "quotients.py", "eight.py", "cores.py", "supports.py", "local_demo.py")
for name in scripts:
    subprocess.run([sys.executable, "-B", here / name], cwd=here, check=True)
if integer_only:
    print(f"Replayed all {len(scripts)} integer programs.")
    sys.exit(0)

formal, lean, build = (Path(argument).resolve() for argument in sys.argv[1:])
pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
revision = subprocess.check_output(["git", "-C", formal, "rev-parse", "HEAD"], text=True).strip()
assert revision == pin
assert "version 4.33.1" in subprocess.check_output([lean, "--version"], text=True)
build.mkdir(parents=True, exist_ok=True)
libraries = [build, formal / ".lake/build/lib/lean",
             *sorted(formal.glob(".lake/packages/*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)))

modules = (
    "PencilFactorization", "HornerDense", "PrimeRemainder", "CyclotomicRows",
    "Signs165", "Euclidean165", "Actual165", "Sample165", "RowDegrees",
    "SmoothDegree", "ResidueCarry", "PackedVectors", "IdentifyTop", "Cyclo1155",
    "NumericSigns", "Bounds1155", "InteriorPrime", "LocalMod8", "NormalizedBounds",
    "TopCarry1155", "TrueQuotient", "Window1155",
)
permitted = {"propext", "Quot.sound", "Classical.choice"}
for module in modules:
    source = here / (module + ".lean")
    result = subprocess.run([lean, "-o", build / (module + ".olean"), source],
                            cwd=here, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    # Tactic-style suggestions are advisory. Reject any other warning, including sorry.
    for warning in re.findall(r"^.*?warning:\s*(.*)$", result.stdout, flags=re.MULTILINE):
        if warning != "Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice":
            sys.exit(f"Unexpected Lean warning in {module}: {warning}")
    expected = re.findall(r"^#print axioms (\S+)", source.read_text(), flags=re.MULTILINE)
    reports = re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         result.stdout)
    if len(reports) != len(expected):
        sys.exit(f"Missing or unexpected axiom report in {module}")
    for (name, group), printed in zip(reports, expected, strict=True):
        if name != printed and not name.endswith("." + printed):
            sys.exit(f"Expected an axiom report for {printed}, received {name}")
        extra = {term.strip() for term in group.split(",") if term.strip()} - permitted
        if extra:
            sys.exit(f"Unexpected axioms for {name}: {sorted(extra)}")
print(f"Replayed all integer certificates and {len(modules)} Lean modules.")
