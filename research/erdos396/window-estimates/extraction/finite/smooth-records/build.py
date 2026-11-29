"""Rebuild factor tables using the preinstalled SymPy. Verify with verify.py."""
from math import gcd, prod
from pathlib import Path
import json

from sympy import factorint, isprime
from records import source_intervals


def split(n):
    factors = {int(q): int(a) for q, a in factorint(n, limit=1_000_000).items()}
    assert prod(q ** a for q, a in factors.items()) == n
    assert all(isprime(q) for q in factors), ("unfactored", n, factors)
    return factors


def certify(p):
    if p < 1000 or p in proofs:
        return
    factors = split(p - 1)
    for q in factors:
        certify(q)
    for a in range(2, 1000):
        if pow(a, p-1, p) == 1 and all(gcd(pow(a, (p-1)//q, p)-1, p) == 1 for q in factors):
            proofs[p] = [a, factors]
            return
    raise ValueError(("no certificate", p))


if __name__ == "__main__":
    proofs, rows = {}, {}
    for name, start, length in source_intervals():
        for number in range(start, start+length):
            factors = split(number)
            for p in factors:
                certify(p)
            rows[number] = factors
        print("certified", name, flush=True)
    Path(__file__).with_name("factors.json").write_text(json.dumps([rows, proofs], separators=(",", ":")) + "\n")
