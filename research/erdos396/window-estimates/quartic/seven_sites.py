"""Exact factor, residue and rational integral checks for SevenSites.md (SymPy)."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, gcd

from sympy import Poly, QQ, symbols


t = symbols("t")
D = 98304
P = Poly(((t*t - 133)**2 - 16*77)**2 - 4096, t, domain=QQ)
assert P.all_coeffs() == [1, 0, -532, 0, 103670, 0, -8755124, 0, 270828753]
derivatives = [P.diff((t, k)) / factorial(k) for k in range(1, 8)]
derivatives = [Poly(f, t, domain=QQ) for f in derivatives]


@cache
def factors(i):
    constant, fs = (P - D*i).factor_list()
    assert constant == 1 and all(e == 1 for f, e in fs)
    return tuple(f for f, _ in fs)


@cache
def frozen_weights(s):
    """Fraction of reduced prime classes with no carry after 0,...,7 frozen levels."""
    coeff = [int(P.nth(k)) for k in range(9)]
    series = [sum(comb(k, j)*coeff[k]*s**(k-j) for k in range(j, 9)) for j in range(9)]
    v = 39-s
    tail = [sum(series[k]*v**(k-j) for k in range(j, 9)) for j in range(9)]
    survivors = [u for u in range(D) if gcd(u, D) == 1]  # u is the inverse of p
    count = len(survivors)
    assert count == 32768 and all(series[j] for j in range(1, 8))
    weights = [Q(1)]
    for j in range(2, 9):
        def misses(u):
            residue = (tail[j]*pow(v*u, j, D)) % D
            if residue == 0:
                return series[j-1] > 0
            if 2*residue == D:
                return series[j-1] < 0
            return 2*residue < D
        survivors = [u for u in survivors if misses(u)]
        weights.append(Q(len(survivors), count))
    return tuple(weights)


def log_enclosure(r):
    z = (r-1)/(r+1)
    assert 0 < z <= Q(1, 17)
    partial = 2*sum(z**j/j for j in range(1, 16, 2))
    return partial, partial + 2*z**17/(17*(1-z*z))


@cache
def integral(mask, s):
    low = high = Q(0)
    thresholds = {Q(k, k+1) for k in range(1, 8)}
    for h in range(8, 64):
        left, right = Q(8, h+1), Q(8, h)
        cuts = sorted({left, right} | {b for b in thresholds if left < b < right})
        for l, r in zip(cuts, cuts[1:]):
            x = (l+r)/2
            u = sum(m == "D" or x < Q(k, k+1) for k, m in enumerate(mask, 1))
            frac = frozen_weights(s)[7-u] if s is not None else Q(1)
            mass = frac / (2**(h-8+u))
            log_lo, log_hi = log_enclosure(r/l)
            low += mass*log_lo
            high += mass*log_hi
    high += Q(1, 64*2**55)
    return low, high


def check_window(first, last, masks, decimal):
    fs = [f for i in range(first, last+1) for f in factors(i)]
    assert len(fs) == len(set(fs))
    counts = Counter()
    lo = hi = Q(0)
    for f in fs:
        remainders = [g.rem(f) for g in derivatives]
        assert all(not g.is_zero for g in remainders)
        mask = "".join("D" if g.degree() else "C" for g in remainders)
        counts[mask] += 1
        s = int(-f.nth(0)/f.nth(1)) if f.degree() == 1 else None
        if s is not None:
            assert f.eval(s) == 0
        a, b = integral(mask, s)
        lo += a
        hi += b
    assert [counts[k] for k in ("DDDDDDD", "DCDCDCD", "DCDDDDD", "CCCCCCC")] == masks
    assert sum(masks) == len(fs)
    lower = Q(decimal)
    assert lower < 1-hi <= 1-lo < lower+Q(1, 10**9)
    print(f"Rows {first} through {last}: passing lower-bound expression in",
          f"({decimal}, {float(lower+Q(1, 10**9)):.9f}); degrees", sorted(Counter(f.degree() for f in fs).items()))


if __name__ == "__main__":
    for s, nonzero in [(13, [1]), (-13, [1]), (11, [1]), (9, [1]),
                       (-11, [1, 1, Q(1, 2)]), (-9, [1, 1, 1, 1])]:
        assert frozen_weights(s) == tuple(nonzero + [0]*(8-len(nonzero)))
    check_window(0, 18, [21, 10, 2, 4], "0.855892585")
    check_window(-3, 18, [24, 10, 2, 4], "0.850864840")
    check_window(0, 56, [63, 11, 2, 6], "0.773578118")
    check_window(-19, 75, [102, 13, 2, 6], "0.687834956")
    loss = Q(1, 400) + Q(6**41, factorial(41))
    assert loss < Q(2501, 10**6) and Q("0.687834956")-80*loss > Q("0.4877")
    assert Q("0.687834956")-160*log_enclosure(Q(800, 799))[1] > Q("0.4877")
    assert Q("0.687834956")-160*log_enclosure(Q(250, 249))[1] > Q("0.0465")
    print("The two disjoint prime ranges pass together on more than 48.77% of the progression.")
