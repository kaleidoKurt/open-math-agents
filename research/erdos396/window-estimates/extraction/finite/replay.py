"""Replay the finite progression criterion against the pinned catalogue."""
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
    lean, formal, out = (p.resolve() for p in (args.lean, args.formal, args.output))
    pkg = Path(__file__).resolve().parent
    source_roots = [pkg/"lean", pkg.parent/"lean"]
    if "4.33.1" not in subprocess.check_output([lean,"--version"],text=True):
        raise SystemExit("The event toolchain is Lean 4.33.1.")
    out.mkdir(exist_ok=True,parents=True)
    libs = [out, formal/".lake/build/lib/lean", *sorted(formal.glob(".lake/packages/*/.lake/build/lib/lean"))]
    env = {**os.environ,"LEAN_PATH":os.pathsep.join(map(str,libs))}
    done = set()

    def compile_module(name):
        if name in done:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        if name.startswith("FormalConjectures.ErdosProblems."):
            src = formal/rel
        else:
            src = next((root/rel for root in source_roots if (root/rel).is_file()),None)
            if src is None:
                raise ValueError("Missing bundled source "+name)
        data = src.read_text()
        for dep in re.findall(r"^import\s+(\S+)",data,re.M):
            dep = dep.replace("«","").replace("»","")
            if dep.startswith("Mathlib") or dep.startswith("FormalConjectures.") and \
                    not dep.startswith("FormalConjectures.ErdosProblems."):
                continue
            compile_module(dep)
        dest = out/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dest)
        p=subprocess.run([lean,"-o",dest.with_suffix(".olean"),dest],cwd=out,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            raise SystemExit(p.stdout)
        guards=re.findall(r"^#print axioms (\S+)",data,re.M)
        for guard in guards:
            q=re.escape(guard)
            m=re.search("'"+q+r"' depends on axioms:\s*\[([^\]]*)\]",p.stdout)
            if m and set(re.split(r",\s*",m[1].strip())) <= {"propext","Classical.choice","Quot.sound"}:
                continue
            if "'"+guard+"' does not depend on any axioms" not in p.stdout:
                raise ValueError("Unexpected axiom report for "+guard+"\n"+p.stdout)
        print(name, "checked,",len(guards),"audited declarations",flush=True)
        done.add(name)

    for module in ("FiniteCriterion","FrozenChild","Threshold","RelativeNineteen","StepCost",
                   "OfficialProof","TopThree","FiniteMenu","Short727","QuadraticCoprime",
                   "SameWidth727","AlignedParent","PolynomialExamples","Intersective727","MixedDensity",
                   "SharpEndpoint","MidpointSharpness","MidpointStability","MinimalSix","MovingBand",
                   "PeriodicAnchors","ExactSupply","Dilation"):
        compile_module(module)


if __name__=="__main__":
    main()
