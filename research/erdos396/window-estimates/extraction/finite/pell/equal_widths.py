"""Verify the same-width formulas directly against factorials and at Pell endpoints."""
from math import comb, factorial, isqrt, log


def primes(limit):
    return [p for p in range(2, limit + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def valuation(n, p):
    assert n > 0
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result


def binomial_order(n, p):
    # Legendre's formula, independent of the upper-digit estimates.
    doubled = 2 * n
    result = 0
    while doubled >= p:
        n //= p
        doubled //= p
        result += doubled - 2 * n
    return result


def local(n, d, p):
    w = sum(valuation(n - i, p) for i in range(n % p, d, p))
    if not w:
        return False, True, True
    ordinary = binomial_order(n, p)
    square = binomial_order(n - d, p)
    if p > 2 * d:
        assert square == ordinary + w
    assert 2 * w > square or w <= ordinary
    return True, w <= ordinary, 2 * w <= square


def check():
    small = primes(180)
    for n in range(1, 90):
        for d in range(1, min(n, 19) + 1):
            tests = [local(n, d, p) for p in small]
            assert all(t[1] for t in tests) == (comb(2 * n, n) % (factorial(n) // factorial(n - d)) == 0)
            assert all(t[2] for t in tests) == (factorial(2 * (n - d)) % factorial(n) ** 2 == 0)

    d = 19
    ps = primes(5000)
    ordinary_only = []
    large_hits = 0
    # Multiply U_{2r}+V_{2r} sqrt(24) by 49+10 sqrt(24).
    u, v = 1, 0
    for r in range(1, 121):
        u, v = 49 * u + 240 * v, 10 * u + 49 * v
        n = 2 + 49 * v * v
        for p in ps:
            hit, ordinary, square = local(n, d, p)
            large_hits += int(hit and p > 2 * d)
            if ordinary and not square:
                assert p <= 2 * d
                ordinary_only.append((r, p))
    assert large_hits > 0 and ordinary_only
    for p in primes(2 * d):
        rho = (p // 2) / p
        assert 1.8 * (rho - 0.2) ** 2 / log(p) > 1 / 40
    print("Factorial comparisons checked through endpoint 89 and width 19.")
    print("120 Pell endpoints and", len(ps), "primes through 5000.")
    print(large_hits, "occupied large-prime tests verified.")
    print(len(ordinary_only), "local ordinary passes with square failure. First six:", ordinary_only[:6])


if __name__ == "__main__":
    check()
