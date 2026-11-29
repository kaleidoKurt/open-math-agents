"""Certify the rational density bounds and classify 4,096 Land parameters."""
from collections import Counter
from fractions import Fraction as Q

from cubic_sample import factors, factorial_valuation


def log_upper(x):
    z = (x-1)/(x+1)
    assert 0 <= z < 1
    return (sum(2*z**j/j for j in range(1, 42, 2))
            + 2*z**43/(43*(1-z*z)))


def tail(j):
    return (sum(log_upper(Q(h+1, h))/2**(h-1) for h in range(j, 42))
            + Q(1, 42 * 2**40))


def bounds():
    s = Q(49, 40)
    upper_high = (1 + 2*(s-1)**2)/s
    assert upper_high == Q(881, 980)
    upper_triple = Q(5,12)*log_upper(Q(3)) + 6*tail(4)
    upper_fourth = tail(2)
    lower = 1 - (upper_triple + upper_fourth + upper_high)/2
    assert lower > Q(1676953, 10**8)
    assert lower - 7*tail(8)/2 > Q(1090382, 10**8)
    print("One-prime lower bound:", float(lower), "with small primes passing:",
          float(lower-7*tail(8)/2))


def finite_sample():
    counts = Counter()
    first = {}
    for t in range(4096):
        m = 840*t + 391
        n, rem = divmod(m*m-2521, 840)
        assert rem == 0 and n+4 == 840*t*t + 782*t + 183
        primes = {p for i in range(1, 5) for p in factors(n+i)}
        bad = {}
        for p in primes:
            diff = 2*factorial_valuation(n+4, p)-factorial_valuation(2*n, p)
            if diff > 0:
                bad[p] = diff
        state = 0 if not bad else 1 if sum(bad.values()) == 1 else 2
        counts[state] += 1
        first.setdefault(state, (t, n, bad))
    assert counts == {0: 59, 1: 698, 2: 3339}
    assert first[0] == (277, 64669153, {})
    assert first[1] == (47, 1892493, {1892497: 1})
    print("Full passes, one missing prime copy, other:", [counts[i] for i in range(3)])


if __name__ == "__main__":
    bounds()
    finite_sample()
