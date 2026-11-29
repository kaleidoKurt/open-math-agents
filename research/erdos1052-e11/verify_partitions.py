"""Check finite census proofs in small Lean modules using the project's pinned environment.

    lake env python3 verify_partitions.py BUILD_DIRECTORY Present41 Present32

The supplied directory holds generated modules. The final public theorem for a
case such as Present41 is OMA.ElevenPiecesPresent41.certified.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess


def compile_lean(source, build, lean, env):
    result = build / source.with_suffix(".olean").name
    subprocess.run(
        [lean, "-j1", "-o", str(result), source.name],
        cwd=source.parent, env=env, check=True,
    )


def verify_case(case, directory, build, lean, env):
    name = "Pieces" + case
    source = (directory / (name + ".lean")).read_text()
    start = source.index("private def node0")
    final = source.index("theorem certified :")
    header = source[:start]
    namespace = re.search(r"^namespace (\S+)$", header, re.M).group(1)
    pieces = re.split(r"(?=^private def node\d+ :)", source[start:final], flags=re.M)[1:]
    if not pieces:
        raise ValueError("No certificates in " + name)
    previous = "CensusLayers"
    per_module = 7
    for offset in range(0, len(pieces), per_module):
        last = offset + per_module >= len(pieces)
        module = name if last else name + "Group" + str(offset // per_module + 1)
        filename = build / (module + ".lean")
        chunk = "".join(pieces[offset:offset + per_module])
        # Earlier groups' lemmas must be visible to their children.
        chunk = re.sub(r"^private (def|theorem) ", r"\1 ", chunk, flags=re.M)
        ending = source[final:] if last else "end " + namespace + "\n"
        contents = header.replace("import CensusLayers\n", "import " + previous + "\n", 1)
        contents += chunk + ending
        if filename.exists() and filename.read_text() != contents:
            raise ValueError("Unrelated contents at " + str(filename))
        filename.write_text(contents)
        compile_lean(filename, build, lean, env)
        print(case, min(offset + per_module, len(pieces)), "/", len(pieces), flush=True)
        previous = module


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build_directory", type=Path)
    parser.add_argument("cases", nargs="+")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    build = args.build_directory.resolve()
    if directory == build:
        parser.error("Choose a build directory apart from the source directory.")
    build.mkdir(exist_ok=True, parents=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(build), env.get("LEAN_PATH")]))
    for case in args.cases:
        if not re.fullmatch(r"(Present|Absent)[1-5]+", case):
            parser.error("Invalid case " + case)
        if not (directory / ("Pieces" + case + ".lean")).is_file():
            parser.error("Missing certificate source for " + case)
    for base in ["Erdos1052ElevenCensus", "CensusLayers"]:
        compile_lean(directory / (base + ".lean"), build, args.lean, env)
    for case in args.cases:
        verify_case(case, directory, build, args.lean, env)
