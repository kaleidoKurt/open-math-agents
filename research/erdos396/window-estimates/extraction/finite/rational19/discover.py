"""Bounded factor discovery for verify.py. Requires SymPy."""
from functools import cache
from math import gcd
import json
import sympy
from verify import HERE, orders, windows


@cache
def simple(m):
    result = []
    for p in small:
        if m % p == 0:
            result.append(p)
            while m % p == 0:
                m //= p
    if m > 1 and sympy.isprime(m):
        result.append(m)
    return result


@cache
def deeper(m):
    return [int(p) for p in sympy.factorint(m, limit=100000) if sympy.isprime(p)]


def obstruction(n, known):
    for p in known:
        if any(t % p == 0 for t in range(n-18,n+1)):
            demand, supply = orders(n,p)
            if demand > supply:
                return p
    for step in (simple, deeper):
        for m in range(n-18,n+1):
            for p in reversed(step(m)):
                demand, supply = orders(n,p)
                if demand > supply:
                    return p


def certify(p, entries):
    if p < 10000 or p in entries:
        return
    fac = sympy.factorint(p-1, limit=300000)
    remaining = sorted(((int(q),e) for q,e in fac.items() if sympy.isprime(q)),
                       key=lambda qe: qe[0]**qe[1], reverse=True)
    known = 1
    witnesses = []
    for q,e in remaining:
        certify(q, entries)
        base = next(a for a in range(2,1025) if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1)
        witnesses.append([q,e,base])
        known *= q**e
        if known**2 > p:
            break
    assert known**2 > p, (p,fac)
    entries[p] = witnesses


if __name__ == "__main__":
    small = list(sympy.primerange(2, 2000))
    ends = {}
    previous = set()
    missing = []
    for n in sorted(windows()):
        p = obstruction(n, previous)
        if p is None:
            missing.append(n)
        else:
            previous.add(p)
            ends[n] = p
    print("Unresolved", missing, flush=True)
    if missing:
        raise SystemExit(1)
    cert = {}
    for p in sorted(previous):
        certify(p,cert)
    (HERE/"certificate.json").write_text(json.dumps({"endpoints":ends,"primes":cert},separators=(",",":"))+"\n")
