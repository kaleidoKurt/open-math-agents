"""Check the local window identities using independent factorial valuations."""

from math import factorial


def valuation(n, p):
    assert n > 0
    count = 0
    while n % p == 0:
        count += 1
        n //= p
    return count


def factorial_valuation(n, p):
    exponent = 0
    while n:
        n //= p
        exponent += n
    return exponent


def kappa(n, p):
    return factorial_valuation(2*n, p) - 2*factorial_valuation(n, p)


def excluded_low_levels(i, p):
    power = p
    count = 0
    while power <= 2*i:
        count += 2*((-i) % power) < power
        power *= p
    return count


def check():
    pivots = 0
    starts = list(range(1500)) + [10**20 + i for i in range(120)]
    for width in (1, 2, 3, 7, 18, 19):
        for start in starts:
            for p in (2, 3, 5, 7, 11, 19, 37, 41):
                powers = [valuation(start+i, p) for i in range(1, width+1)]
                e = max(powers)
                product_valuation = sum(powers)
                end_k = kappa(start+width, p)
                anchor_k = kappa(start, p)
                if p > 2*width:
                    full = all(v <= kappa(start+i, p) for i, v in enumerate(powers, 1))
                    assert full == (product_valuation <= end_k) == (2*product_valuation <= anchor_k)
                if p**e <= 2*width:
                    continue
                i = powers.index(e) + 1
                j = width-i
                u = (start+i)//p**e
                assert u % p and powers.count(e) == 1
                assert product_valuation == e+valuation(factorial(i-1)*factorial(j), p)
                assert end_k == kappa(u, p)+kappa(j, p)
                assert anchor_k == e-excluded_low_levels(i, p)+kappa(u, p)-valuation(2, p)
                pivots += 1
    print(f"Confirmed the upper and lower anchor identities in {pivots:,} pivot cases.")


if __name__ == "__main__":
    check()
