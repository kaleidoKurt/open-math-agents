"""Exact standalone certificate for the first square on the finer progression."""

from collections import Counter
from math import gcd, isqrt, prod


PERIOD = 39_191_040
ROWS = (
    (2, 2, 3, 5, 5, 151, 4127, 5417, 6529, 8839, 16493),
    (29, 79, 24197, 1351697, 12863969579),
    (2, 11, 11, 31, 37, 67, 73, 113, 157, 233, 241, 712711),
    (3, 3, 13, 19, 281, 3391, 22453, 40111, 505277),
)


def site(t):
    a = 16_273 + PERIOD * t
    m, remainder = divmod(a*a - 108**2 - 2521, 216)
    assert remainder == 0
    n, remainder = divmod(m*m - 2521, 840)
    assert remainder == 0 and m % 840 == 349
    return a, m, n


def prime(p):
    # Complete Lucas certificates for the two large failure primes.
    factorizations = {
        71_428_102_549: (2, 2, 3, 11, 23, 479, 49117),
        116_615_629_823_739_870_493: (2, 2, 3, 3, 17, 2999, 5179, 101873, 120427),
    }
    if p in factorizations:
        factors = factorizations[p]
        assert prod(factors) == p - 1 and all(prime(q) for q in factors)
        return pow(2, p - 1, p) == 1 and all(
            gcd(pow(2, (p - 1) // q, p) - 1, p) == 1 for q in set(factors))
    if p % 2 == 0:
        return p == 2
    return p > 1 and all(p % q for q in range(3, isqrt(p) + 1, 2))


def factorial_valuation(n, p):
    count = 0
    while n:
        n //= p
        count += n
    return count


def tests(n, p):
    # Legendre's identity at the four-term rising product and the binomial base.
    base = n - 1
    demand = 2 * (factorial_valuation(n + 3, p) - factorial_valuation(base, p))
    supply = factorial_valuation(2 * base, p) - 2 * factorial_valuation(base, p)
    return demand, supply


def check_large_failures():
    for t, offset, p, cofactor in [(8, 3, 71_428_102_549, 6372),
                                    (608905, 0, 116_615_629_823_739_870_493, 22608)]:
        a, m, n = site(t)
        q = n + offset
        if offset == 3:
            assert m - 1 == cofactor * p and p > 10 * a
        else:
            assert m + 108 - a == cofactor * p and p**2 > a**3
        assert prime(p) and q % p == 0 and q % p**2 != 0
        assert cofactor**2 % 840 == 144
        assert 2 * (q % p**2) < p**2 and 2 * q < p**3
        assert factorial_valuation(2*q, p) == 2 * factorial_valuation(q, p)
        assert tests(n, p) == (2, 1)
        print(f"t={t} fails at {p}: demand 2, supply 1.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks.")
    for t, p, expected in [(0, 17, (4, 2)), (1, 12101, (2, 1))]:
        _, _, n = site(t)
        assert prime(p) and tests(n, p) == expected
        print(f"t={t} fails at {p}: demand {expected[0]}, supply {expected[1]}")

    a, m, n = site(2)
    assert (a, m, n) == (78_398_353, 28_455_100_708_789, 963_919_948_032_528_869_264_100)
    factors = Counter()
    for offset, row in enumerate(ROWS):
        assert prod(row) == n + offset
        factors.update(row)
    assert all(prime(p) for p in factors)
    for p, e in sorted(factors.items()):
        demand, supply = tests(n, p)
        assert demand == 2 * e <= supply
        print(f"{p:11d}  demand {demand:2d}  supply {supply:2d}")
    print(f"t=2 passes at base {n - 1} over all {len(factors)} primes.")

    multiplier, remainder = divmod(PERIOD, 181_440)
    assert (multiplier, remainder) == (216, 0)
    previous_indices = (6, 7, 50484)
    assert tuple(index % multiplier for index in previous_indices) == (6, 7, 156)
    check_large_failures()


if __name__ == "__main__":
    main()
