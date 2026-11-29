"""Verify one larger partition, checking independent pieces in parallel.

Run after building Erdos1052ElevenCensus and CensusLayers with verify_partitions.py.
Use the same pinned Lean environment and build directory for both commands.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import gzip
from pathlib import Path
import os
import re
import subprocess


def layers(case, source, width):
    start = source.index("private def node0")
    end = source.index("theorem certified :")
    pieces = re.split(r"(?=^private def node\d+ :)", source[start:end], flags=re.M)[1:]
    ranks = []
    dependencies = []
    levels = []
    for index, piece in enumerate(pieces):
        if not piece.startswith(f"private def node{index} :"):
            raise ValueError(f"Unexpected node at {index}")
        refs = [int(ref) for line in re.findall(r"apply cut_sound \(refs := \[([^\]]*)\]\)", piece)
                for ref in re.findall(r"point(\d+)", line)]
        rank = 1 + max((ranks[ref] for ref in refs), default=-1)
        if rank == len(levels):
            levels.append([])
        ranks.append(rank)
        dependencies.append(refs)
        levels[rank].append(index)
    if set().union(*map(set, dependencies)) != set(range(len(pieces) - 1)):
        raise ValueError("The listed dependencies do not form one exhaustive certificate.")

    name = "Pieces" + case
    namespace = re.search(r"^namespace (\S+)$", source[:start], re.M).group(1)
    module_for = {}
    groups = []
    for rank, indices in enumerate(levels):
        level = []
        for offset in range(0, len(indices), width):
            ids = indices[offset:offset+width]
            last = len(pieces) - 1 in ids
            module = name if last else f"{name}Level{rank}Part{offset//width}"
            imports = {module_for[ref] for i in ids for ref in dependencies[i]} or {"CensusLayers"}
            body = "".join(pieces[i] for i in ids)
            body = re.sub(r"^private (def|theorem) ",r"\1 ",body,flags=re.M)
            header = source[:start].replace("import CensusLayers\n", "".join("import "+m+"\n" for m in sorted(imports)), 1)
            ending = source[end:] if last else "end "+namespace+"\n"
            level.append((module, header+body+ending))
            for i in ids:
                module_for[i] = module
        groups.append(level)
    if levels[-1] != [len(pieces)-1]:
        raise ValueError("The final theorem does not refer to a unique root.")
    return groups


def verify(module_and_source, build, lean, env):
    module, code = module_and_source
    path = build / (module+".lean")
    if path.is_file() and path.read_text() != code:
        raise ValueError("Unrelated source at "+str(path))
    path.write_text(code)
    result = subprocess.run([lean,"-j1","-o",module+".olean",path.name],cwd=build,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if result.returncode:
        raise RuntimeError(module+"\n"+result.stdout[-2500:])
    return result.stdout.strip()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build",type=Path)
    p.add_argument("case")
    p.add_argument("--jobs",type=int,default=3)
    p.add_argument("--lean",default="lean")
    p.add_argument("--plan",action="store_true")
    args = p.parse_args()
    if not re.fullmatch(r"(Present|Absent)[1-5]+",args.case) or not 1 <= args.jobs <= 8:
        p.error("Invalid case or worker count.")
    source_dir = Path(__file__).resolve().parent
    source = source_dir / ("Pieces"+args.case+".lean")
    if source.is_file():
        contents = source.read_text()
    else:
        with gzip.open(str(source)+".gz","rt",encoding="utf-8") as f:
            contents = f.read()
    groups = layers(args.case,contents,7)
    print("Modules per independent level:",[len(l) for l in groups],flush=True)
    if args.plan:
        raise SystemExit(0)
    build = args.build.resolve()
    if not (build/"CensusLayers.olean").is_file() or build == source_dir:
        p.error("Choose the separate directory containing the compiled census.")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None,[str(build),env.get("LEAN_PATH")]))
    total = sum(map(len,groups))
    finished = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for level in groups:
            tasks = iter(level)
            inflight = {pool.submit(verify,pair,build,args.lean,env) for pair in
                        [next(tasks) for _ in range(min(args.jobs,len(level)))]}
            while inflight:
                ready, inflight = wait(inflight,return_when=FIRST_COMPLETED)
                for future in ready:
                    output = future.result()
                    if output:
                        print(output,flush=True)
                    finished += 1
                    if finished % 20 == 0 or finished == total:
                        print(args.case,finished,"/",total,flush=True)
                    pair = next(tasks,None)
                    if pair is not None:
                        inflight.add(pool.submit(verify,pair,build,args.lean,env))
