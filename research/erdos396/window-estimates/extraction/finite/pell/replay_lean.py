"""Check the Pell width-19 theorem with the supplied Lean and compiled Mathlib."""
import argparse
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("lean", "formal", "output"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    lean, tree, out = (value.resolve() for value in (args.lean, args.formal, args.output))
    if "4.33.1" not in subprocess.check_output([lean, "--version"], text=True):
        raise SystemExit("This proof was checked with Lean 4.33.1.")
    source = Path(__file__).resolve().parent / "lean"
    out.mkdir(parents=True, exist_ok=True)
    libraries = [out, tree / ".lake/build/lib/lean",
                 *sorted(tree.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, libraries))}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for module in ("LocalPermutation", "PellOrbit", "PellFinite", "OrbitGuard", "SquareDigits", "EqualWidthPell", "RisingTrace"):
        path = source / (module + ".lean")
        result = subprocess.run([lean, "-o", out / (module + ".olean"), path],
                                cwd=source, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if result.returncode:
            raise SystemExit(result.stdout)
        declarations = re.findall(r"^#print axioms (\S+)", path.read_text(), re.M)
        for declaration in declarations:
            pattern = "'" + re.escape(declaration) + r"' depends on axioms:\s*\[([^\]]*)\]"
            report = re.search(pattern, result.stdout)
            if report and set(re.split(r",\s*", report[1].strip())) <= allowed:
                continue
            if "'" + declaration + "' does not depend on any axioms" not in result.stdout:
                raise SystemExit(result.stdout)
        print(module, "checked;", len(declarations), "axiom reports verified", flush=True)


if __name__ == "__main__":
    main()
