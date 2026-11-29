"""Finite checks for the aligned-window identities and uniform residue bound."""

from collections import Counter
from math import comb, factorial


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def kappa(n, p):
    total = 0
    power = p
    while power <= 2 * n:
        total += (2 * n) // power - 2 * (n // power)
        power *= p
    return total


def missed_low_carries(i, p):
    misses = 0
    power = p
    while power <= 2 * i:
        misses += 2 * ((-i) % power) < power
        power *= p
    return misses


def run():
    cases = 0
    for length in (1, 2, 3, 6, 18, 19):
        for p in (2, 3, 5, 7, 11, 17, 19, 23, 31, 37, 41):
            for i in range(1, length + 1):
                delta = valuation(factorial(i - 1) * factorial(length - i), p)
                misses = missed_low_carries(i, p)
                for e in (1, 3, 8, 17):
                    if p**e <= 2 * length:
                        continue
                    for u in (1, 5, 12, 33, 104, p**4 - 1, p**7 + 1):
                        if u % p == 0:
                            continue
                        start = p**e * u - i
                        demand = sum(valuation(start + j, p) for j in range(1, length + 1))
                        assert demand == e + delta
                        assert kappa(start, p) == e - misses + kappa(u, p) - valuation(2, p)
                        assert kappa(start + length, p) == kappa(u, p) + kappa(length - i, p)
                        if p > 2 * length:
                            self_run = all(valuation(start + j, p) <= kappa(start + j, p)
                                           for j in range(1, length + 1))
                            assert (2 * demand <= kappa(start, p)) == self_run
                            assert (demand <= kappa(start + length, p)) == self_run
                        cases += 1
    blocks = 0
    for p in (2, 3, 5, 7, 11):
        for d in (1, 2, 3, 4):
            modulus = p**d
            deficient = {r for r in range(1, modulus) if valuation(r, p) > kappa(r, p)}
            for base in (modulus, modulus**4 + 5, 7**53 + 8, p**85 - modulus // 2):
                failures = [m for m in range(base, base + modulus) if valuation(m, p) > kappa(m, p)]
                assert all(m % modulus in deficient or m % modulus == 0 for m in failures)
                assert len(failures) <= len(deficient) + 1
                blocks += 1
    for digits in range(1, 14):
        observed = Counter()
        for a in range(2**digits):
            k = 0
            while k + 1 <= (a + k + 1).bit_count():
                k += 1
            observed[k] += 1
        expected = Counter({k: comb(digits, k) for k in range(digits + 1)})
        expected[0] -= 1
        expected[2] += 1
        assert observed == expected
    print(f"{cases} shifted valuation identities, {blocks} translated residue blocks, "
          "and 13 exact dyadic maximum histograms verified.")


if __name__ == "__main__":
    run()
