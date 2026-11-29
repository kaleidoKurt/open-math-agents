"""Trial factorization and full factorial valuations for actual descending endpoints."""

from collections import Counter
from math import prod


def factor(x):
    factors = Counter()
    p = 2
    while p * p <= x:
        while x % p == 0:
            factors[p] += 1
            x //= p
        p = 3 if p == 2 else p + 2
    if x > 1:
        factors[x] += 1
    return factors


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def central(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def certify(n, p, j):
    rows = [factor(n - i) for i in range(6)]
    assert all(prod(q**v for q, v in row.items()) == n - i for i, row in enumerate(rows))
    demand = sum(rows, Counter())
    assert all(v <= central(n, q) for q, v in demand.items())
    failed = [(i, q, v - central(n - i, q)) for i, row in enumerate(rows)
              for q, v in row.items() if v > central(n - i, q)]
    assert failed == [(j, p, 1)]
    print(f"n={n}, p={p}, j={j}, residues n mod (27,25,7)={tuple(n % q for q in (27,25,7))}")
    for i, row in enumerate(rows):
        print(f"  n-{i} =", " * ".join(str(q) if v == 1 else f"{q}^{v}" for q, v in row.items()))
    print("  (prime, descending demand, endpoint supply)", [(q, v, central(n, q)) for q, v in sorted(demand.items())])
    print("  target demand/supply", rows[j][p], central(n - j, p))


if __name__ == "__main__":
    optimal_modulus = 27 * 25 * 7
    for n, p, j in [(7939455977474, 3, 5), (1235485629, 5, 4), (250355979549, 7, 4)]:
        assert n * (n + 1) % (optimal_modulus // p) == 0
        assert n * (n + 1) % optimal_modulus != 0
        certify(n, p, j)
    for witness in [(138064100, 3, 5), (48499531254, 5, 4), (140051797865, 3, 5),
                    (212384764800, 7, 5)]:
        certify(*witness)
