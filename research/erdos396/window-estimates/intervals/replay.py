"""Compile the interval comparison and its consequence for the exact Erdős #727."""
import argparse
import os
import re
import shutil
import subprocess
from pathlib import Path

MODULES = (
    "WindowTransfers", "IntervalDeficiency", "PivotSplits", "WindowExceptions", "WindowPower",
    "ActualWindows", "CarryDigits", "DeficientWords", "SharpOrigin", "UnconditionalWindows",
    "CrowdedWindows",
)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--formal", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    lean, formal, output = (p.resolve() for p in (args.lean, args.formal, args.output))
    source = Path(__file__).resolve().parent
    if output.is_relative_to(formal) or output.is_relative_to(source):
        parser.error("Choose a separate writable build directory.")
    output.mkdir(parents=True, exist_ok=True)
    marker = output / "interval-comparison-replay"
    if not marker.is_file() and any(output.iterdir()):
        parser.error("Choose an empty directory or the directory from an earlier replay.")
    marker.touch()
    libs = [output, formal/".lake/build/lib/lean", *sorted(formal.glob(".lake/packages/*/.lake/build/lib/lean"))]
    environment = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str,libs))}

    def compile_module(origin, relative):
        target = output/relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(origin,target)
        run = subprocess.run([lean,"-o",target.with_suffix(".olean"),target], cwd=output,
                             env=environment, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout)
        return run.stdout

    catalogue = Path("FormalConjectures/ErdosProblems/727.lean")
    compile_module(formal/catalogue,catalogue)
    for name in MODULES:
        path = source/(name+".lean")
        result = compile_module(path,path.name)
        guards = re.findall(r"^#print axioms (\S+)",path.read_text(),re.MULTILINE)
        for theorem in guards:
            quoted = re.escape("'"+theorem+"' ")
            report = re.search(quoted+r"depends on axioms:\s*\[([^\]]*)\]",result)
            if report:
                found = set(re.split(r",\s*",report.group(1).strip()))
                if not found <= AXIOMS:
                    raise RuntimeError(f"{theorem} depends on {sorted(found - AXIOMS)}")
            elif not re.search(quoted+r"does not depend on any axioms",result):
                raise RuntimeError(f"Missing kernel report for {theorem}")
        print(f"{name} compiled. Checked {len(guards)} axiom reports.",flush=True)

if __name__=="__main__":
    main()
