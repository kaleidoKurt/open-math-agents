"""Check the progression criterion and the separate registered density implication."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("lean", "formal", "output"):
        cli.add_argument("--"+name, required=True, type=Path)
    args = cli.parse_args()
    lean, formal, output = (p.resolve() for p in (args.lean, args.formal, args.output))
    src = Path(__file__).resolve().parent/"lean"
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise SystemExit("Use a separate empty directory for compiled modules.")
    if "4.33.1" not in subprocess.check_output([lean, "--version"],text=True):
        raise SystemExit("This replay uses Lean 4.33.1.")
    libraries = [output, formal/".lake/build/lib/lean",
                 *sorted(formal.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = {**os.environ, "LEAN_PATH":os.pathsep.join(map(str,libraries))}
    allowed = {"propext","Classical.choice","Quot.sound"}
    compiled = set()

    def check(path, relative, declarations):
        copy = output/relative
        copy.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,copy)
        proc = subprocess.run([lean,"-o",copy.with_suffix(".olean"),copy],cwd=output,env=env,
                              text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(proc.stdout)
        for name in declarations:
            quoted = re.escape(name)
            match = re.search("'"+quoted+r"' depends on axioms:\s*\[([^\]]*)\]",proc.stdout)
            if match:
                actual = set(re.split(r",\s*",match[1].strip()))
                if actual <= allowed:
                    continue
            if "'"+name+"' does not depend on any axioms" not in proc.stdout:
                raise ValueError(f"Unaccepted or missing axiom report for {name}: {proc.stdout}")
        print(f"{relative} compiled. {len(declarations)} axiom reports checked.",flush=True)

    for problem in (396,727):
        rel = Path(f"FormalConjectures/ErdosProblems/{problem}.lean")
        check(formal/rel,rel,[])

    def visit(name):
        if name in compiled:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        path = src/rel
        data = path.read_text()
        for dep in re.findall(r"^import\s+([^\s]+)",data,re.M):
            if dep.startswith(("Mathlib","FormalConjectures")):
                continue
            visit(dep)
        guards = re.findall(r"^#print axioms (\S+)",data,re.M)
        check(path,rel,guards)
        compiled.add(name)

    for name in ("ProgressionCriterion","PopulationImplications"):
        visit(name)


if __name__=="__main__":
    main()
