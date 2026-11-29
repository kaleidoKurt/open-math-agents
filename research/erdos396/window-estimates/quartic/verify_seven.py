"""Verify a genuine deficient prime for each of 49,656 width-19 windows."""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json


def factorial_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def verify():
    with gzip.open(Path(__file__).with_name("seven_exclusions.json.gz"), "rt") as f:
        data = json.load(f)
    certificates = {int(q): record for q,record in data["lucas"].items()}

    @cache
    def prime(p):
        if p < 10000:
            return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))
        g, factors = certificates[p]
        assert len({q for q,e in factors}) == len(factors)
        assert all(1 < q < p and e > 0 and prime(q) for q,e in factors)
        return (prod(q**e for q,e in factors) == p-1 and pow(g,p-1,p) == 1
                and all(gcd(pow(g,(p-1)//q,p)-1,p) == 1 for q,e in factors))

    ts = [t for t in range(25,149001) if t%48 in (9,21,27,39)]
    assert len(ts) == len(data["rows"]) == 12414
    for t, record in zip(ts,data["rows"]):
        a = (t*t-133)//4
        m = (a*a-77)//4
        n = (m*m-1)//24
        assert 4*a == t*t-133 and 4*m == a*a-77 and 24*n == m*m-1 and m%12==11
        ps = record if isinstance(record,list) else [record]*4
        assert len(ps) == 4
        for j, p in enumerate(ps):
            assert prime(p)
            endpoint = n+j
            demand = factorial_order(endpoint,p)-factorial_order(endpoint-19,p)
            supply = factorial_order(2*endpoint,p)-2*factorial_order(endpoint,p)
            assert demand > supply, (t,j,p)
    print("Verified every rejection in",4*len(ts),"width-19 windows.")


if __name__ == "__main__":
    verify()
