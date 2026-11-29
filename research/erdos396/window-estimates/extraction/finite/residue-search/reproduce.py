"""Regenerate and check the 53,516 width-19 endpoint certificates."""
import argparse
import gzip
import os
from pathlib import Path
import subprocess
import sys


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", required=True, type=Path, help="empty scratch directory")
    out = cli.parse_args().output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise SystemExit("Use an empty output directory to preserve existing files.")
    src = Path(__file__).resolve().parent
    for name in ("scan", "proofs"):
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        src/(name+".cpp"), "-o", out/name], check=True)
    endpoints = subprocess.check_output([sys.executable, "-IBS", src/"candidates.py"])
    obstructions = subprocess.check_output([out/"scan"], input=endpoints)
    records = subprocess.check_output([out/"proofs"], input=obstructions)
    for name, data in (("obstructions", obstructions), ("proofs", records)):
        (out/(name+".txt.gz")).write_bytes(gzip.compress(data, mtime=0))
    subprocess.run([sys.executable, "-IBS", src/"verify.py", out], check=True)


if __name__ == "__main__":
    main()
