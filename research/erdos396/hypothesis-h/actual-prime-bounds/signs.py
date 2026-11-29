"""Exact monic division, reciprocal-series cross-check, and polynomial sign certificates."""
from functools import cache
from math import comb, isqrt, prod


def trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def multiply(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        if a:
            for j, b in enumerate(g):
                out[i + j] += a * b
    return trim(out)


def divide(f, g):
    assert g[-1] == 1
    r = list(f)
    quotient = [0] * max(0, len(f) - len(g) + 1)
    for i in reversed(range(len(quotient))):
        quotient[i] = q = r[i + len(g) - 1]
        if q:
            for j, a in enumerate(g):
                r[i + j] -= q * a
    return trim(quotient or [0]), trim(r)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


@cache
def cyclo(n):
    f = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        f, r = divide(f, cyclo(d))
        assert r == [0]
    return f


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def squarefree(n):
    return all(n % (p * p) for p in range(2, isqrt(n) + 1) if prime(p))


def mobius(n):
    assert squarefree(n)
    return (-1) ** sum(prime(p) for p in divisors(n))


def reciprocal_check(g, h, k, d):
    # 1/Phi_2h(x)^k = product (1+x^e)^(-k*mu(h/e)).
    c = [1] + [0] * g
    for e in divisors(h):
        positive = mobius(h // e) < 0
        for _ in range(k):
            if positive:
                for j in range(g, e - 1, -1):
                    c[j] += c[j - e]
            else:
                for j in range(e, g + 1):
                    c[j] -= c[j - e]
    c[g] += 1
    j = next(j for j in range(g - k * d + 1, g + 1) if c[j])
    return k * d - g + j, c[j]


def shifted_positive(f, origin):
    # Positive constant and nonnegative coefficients after x -> origin+x.
    upper = len(f) - 1
    coeff = [sum(f[i] * comb(i, j) * origin ** (i - j)
                 for i in range(j, upper + 1)) for j in range(upper + 1)]
    return coeff[0] > 0 and all(x >= 0 for x in coeff)


def level(g, h, k):
    H = cyclo(2 * h)
    d = len(H) - 1
    assert k * d <= g
    hk = [1]
    for _ in range(k):
        hk = multiply(hk, H)
    _, r = divide([1] + [0] * (g - 1) + [1], hk)
    delta = k * d - len(r) + 1
    assert reciprocal_check(g, h, k, d) == (delta, r[-1])
    return d, delta, r, hk


def report(g):
    table = []
    for h in divisors(g):
        k = 2 if h == g else 3
        d, delta, r, hk = level(g, h, k)
        c = -r[-1]
        assert c > 0 and 2 * delta < k * d
        # Certify 0 < -R/H^k < 2c/z^delta for real z >= 8.
        upper = [2 * c * a for a in hk]
        for j, val in enumerate(r):
            upper[j + delta] += val
        assert shifted_positive([-x for x in r], 8)
        assert shifted_positive(upper, 8)
        guard = hk[:]
        guard[2 * delta] -= 1
        assert shifted_positive(guard, 8)  # H(z)^k > z^(2*delta), so p>b
        table.append((h, d, k, delta, c))
    print("g =", g, "(h, deg H, level, drop, abs leading coefficient)")
    for row in table:
        print(*row)


def least_possible_coprime(g):
    factors = []
    p = 3
    while True:
        if g % p and prime(p):
            factors.append(p)
            n = prod(factors)
            if 2 * prod(q - 1 for q in factors) <= n:
                return factors, n
        p += 2


def check_extension(base, q):
    for h in divisors(base):
        k = 2 if h == base else 3
        d, delta, r, _ = level(base, h, k)
        assert q > k * d
        if k == 3:
            assert q * (2*d - h) > 2*d
        assert reciprocal_check(base*q, h, k, d)[1] < 0
        assert reciprocal_check(base*q, h*q, k, d*(q-1)) == (q*delta-k*d, r[-1])
    print(f"All {2*len(divisors(base))} rows independently checked at g={base*q}.")


if __name__ == "__main__":
    candidates = [g for g in range(1, 165, 2)
                  if squarefree(g) and 2 * (len(cyclo(2 * g)) - 1) <= g]
    assert candidates == [105]
    d, delta, r, _ = level(105, 105, 2)
    assert (d, delta, r[-1]) == (48, 1, 3) and 3 * d > 105
    for g in [165, 195]:
        report(g)
        fs, bound = least_possible_coprime(g)
        print(f"First possible coprime exponent: {bound}, from {len(fs)} primes.")
    odd_primes = []
    p = 3
    while not odd_primes or 4 * prod(q-1 for q in odd_primes) >= prod(odd_primes):
        if prime(p):
            odd_primes.append(p)
        p += 2
    assert len(odd_primes) == 21 and odd_primes[-1] == 79
    print("Disjoint pair lower bound on the product:", prod(odd_primes))
    check_extension(165, 163)
