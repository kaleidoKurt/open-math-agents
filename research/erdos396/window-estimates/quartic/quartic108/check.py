"""Verify the 108 pencil, all residue classes, and its four-site square."""

from collections import Counter
from functools import cache
from math import gcd, isqrt, prod


MOD = 840
PERIOD = 216 * MOD
UNITS = [s for s in range(MOD) if gcd(s, MOD) == 1]


def prime(p):
    if p == 899161339140167:
        factors = [2, 3361, 133763960003]
        assert prod(factors) == p - 1 and all(prime(q) for q in factors)
        return pow(5, p - 1, p) == 1 and all(
            gcd(pow(5, (p - 1) // q, p) - 1, p) == 1 for q in factors)
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def kappa(n, p):
    power = p
    count = 0
    while power <= 2 * n:
        count += 2 * (n % power) >= power
        power *= p
    return count


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def coordinates(t):
    a = 16273 + PERIOD * t
    m, rem = divmod(a*a - 14185, 216)
    assert rem == 0 and m % MOD == 349
    n, rem = divmod(m*m - 2521, MOD)
    assert rem == 0
    assert (m + 108 - a) * (m + 108 + a) == MOD * n
    for i, root in [(1, 41), (2, 29), (3, 1)]:
        assert MOD * (n + i) == (m - root) * (m + root)
    return a, m, n


@cache
def top_classes(baseline, direction):
    rows = Counter()
    adverse = []
    for s in UNITS:
        z = (baseline * pow(s, -1, MOD)) ** 2 % MOD
        rows[z] += 1
        if 0 < z < 420 or (z == 0 and direction > 0) or (z == 420 and direction < 0):
            adverse.append(s)
    return rows, frozenset(adverse)


def residuals(a, m):
    return [(m + 1, -1), (m - 1, 1), (m - 41, 1),
            (m + 108 + a, -1), (m + 108 - a, 1)]


def check_classes():
    a, m, _ = coordinates(0)
    rows = [top_classes(f % MOD, s) for f, s in residuals(a, m)]
    low = Counter({144: 32, 456: 32, 576: 32, 624: 32, 744: 32, 816: 32})
    assert [r for r, _ in rows] == [{700: 192}, low, {616: 96, 784: 96}, {700: 192}, low]
    assert [len(e) for _, e in rows] == [0, 32, 0, 0, 32]
    assert rows[1][1].isdisjoint(rows[4][1])
    minimal = []
    number_adverse = Counter()
    for residue in range(PERIOD):
        m, rem = divmod(residue*residue - 14185, 216)
        if rem or m*m % MOD != 1:
            continue
        counts = [len(top_classes(f % MOD, s)[1]) for f, s in residuals(residue, m)]
        number_adverse[sum(c > 0 for c in counts)] += 1
        assert sum(counts) >= 64
        if sum(counts) == 64:
            minimal.append(residue)
    assert number_adverse == {2: 48, 3: 200, 4: 416, 5: 360}
    assert minimal == [16273, 29087, 61633, 74447, 106993, 119807, 152353, 165167]
    for c, roots in [(41, [73]), (29, [89]), (-29, [143]), (1, [61, 229]),
                     (-1, [14401]), (-41, [23041])]:
        discriminant = 14185 - 216*c
        if c in (41, 29, -29):
            assert roots[0] ** 2 == discriminant
        else:
            assert prod(roots) == discriminant and all(prime(p) and gcd(p, MOD) == 1 for p in roots)
    assert prime(2521) and gcd(2521, MOD) == 1


def check_witness():
    for t, deficient_prime in enumerate([17, 3529, 251, 1019, 13249, 35521]):
        _, _, n = coordinates(t)
        p = deficient_prime
        assert prime(p)
        assert kappa(n - 1, p) < 2 * sum(valuation(n + i, p) for i in range(4))
    a, m, n = coordinates(6)
    assert (a, m, n - 1) == (1104913, 5652003349, 38029930782270491)
    rows = [
        [2, 2, 3, 13, 101, 61507, 39242351],
        [11, 31, 552493, 201857261],
        [2, 19, 109, 181, 359, 1279, 110477],
        [3, 5, 23, 349, 3583, 4507, 19559],
    ]
    factors = Counter()
    for i, row in enumerate(rows):
        assert prod(row) == n + i and all(prime(p) for p in row)
        factors.update(row)
    for p, exponent in sorted(factors.items()):
        assert 2 * exponent <= kappa(n - 1, p)
        print(f"{p:10d}  demand {2*exponent:2d}  supply {kappa(n - 1, p):2d}")
    for t, i, p, b in [(7, 3, 638388899, 12), (50484, 0, 899161339140167, 432)]:
        a, m, n = coordinates(t)
        f = m - 1 if i else m + 108 - a
        assert prime(p) and f == p*b and b*b % MOD == 144
        assert p > 10*a if i else p*p > a**3
        assert p**3 > 2*(n+i) and kappa(n+i, p) == 0
        assert valuation(n+i, p) == 1 and kappa(n-1, p) == 1
    print("Checked 1,024 progression classes, 22 witness primes and both top failures.")


if __name__ == "__main__":
    check_classes()
    check_witness()
