"""Exact planar example with four compulsory cross-ratios and shared midpoint labels."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random


def norm2(v):
    return sum(c*c for c in v)


def line(p, q):
    a, b = p[1] - q[1], q[0] - p[0]
    c = -a * p[0] - b * p[1]
    scale = gcd(gcd(a, b), c)
    if a < 0 or (a == 0 and b < 0):
        scale = -scale
    return a // scale, b // scale, c // scale


def check():
    primes = (3, 5, 7, 11)
    base = [v for v in product(range(2), repeat=4) if norm2(v) == 2]
    eligible = [(u, v) for u in base for v in base if sum(a*b for a, b in zip(u, v)) == 1]
    assert len(base) == 6 and len(eligible) == 24
    rng = Random(10167)
    coefficients = [[rng.randrange(1, 10**9) for _ in range(2*len(primes) + 4)] for _ in range(2)]
    common = 45

    def project(i, t, u, v):
        tag = [0] * (2 * len(primes))
        tag[2*i], tag[2*i+1] = 1-t, t
        raw = tag + [(1-t)*a+t*b for a, b in zip(u, v)]
        scaled = [Fraction(z)*common for z in raw]
        assert all(z.denominator == 1 for z in scaled)
        return tuple(sum(w*int(z) for w, z in zip(row, scaled)) for row in coefficients)

    points, expected = set(), {}
    for i, prime in enumerate(primes):
        t = Fraction(2, 2-prime)
        for u, v in eligible:
            a, b, c, d = [project(i, h, u, v) for h in (0, 1, 2, t)]
            pts = [a, b, c, d]
            assert all(x + z == 2*y for x, y, z in zip(a, b, c))
            g = lambda h: Fraction(a[0]-h[0], b[0]-h[0])
            assert g(c)/g(d) == prime
            key = line(a, b)
            assert key not in expected
            expected[key] = (prime, frozenset(pts))
            points.update(pts)
    all_lines = Counter(line(p, q) for p, q in combinations(points, 2))
    assert max(all_lines.values()) == 6
    assert set(key for key, pairs in all_lines.items() if pairs == 6) == set(expected)
    counts = Counter(prime for prime, _ in expected.values())
    assert all(counts[p] == 24 for p in primes)
    print(f"{len(points)} distinct integer points, {len(expected)} actual four-point lines; "
          f"all {len(expected)} pass the midpoint equation. Cross-ratio counts {dict(counts)}.")


if __name__ == "__main__":
    check()
