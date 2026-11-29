"""Exact endpoint enumeration in three designated sets below 2^63."""
from math import prod

P = 347471049150225
PRIME_POWERS = (81,125,49,121,169,289,361,23,29,31)
Q = prod(PRIME_POWERS)
LIMIT = 1<<63


def mixed_roots():
    roots = [0]
    step = 1
    for q in PRIME_POWERS:
        inverse = pow(step,-1,q)
        roots = [a+step*((r-a)*inverse%q) for a in roots for r in (0,-1)]
        step *= q
    assert len(set(roots)) == 1024
    return sorted(roots)


def family():
    mid = (P-1)//2
    result = {
        "midpoint": range(mid,LIMIT,P),
        "six": range(P+6,LIMIT,P),
        "mixed": [n for n in mixed_roots() if 19<=n<LIMIT],
    }
    assert Q>LIMIT
    return result


if __name__ == "__main__":
    for values in family().values():
        for n in values:
            print(n)
