"""Rational lower sums for the translated three-term factorial-window sieve."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, floor


SCALE = 10**15
TERMS = 60
GRID = 4000


@cache
def log_bounds(x):
    """Bounds on log(x) with a fixed rational denominator."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    partial = sum(2 * z**k / k for k in range(1, 36, 2))
    remainder = 2 * z**37 / (37 * (1 - z*z))
    return Q(floor(partial*SCALE), SCALE), Q(ceil((partial+remainder)*SCALE), SCALE)


@cache
def band_tail(h):
    if h >= TERMS:
        return Q(0), Q(4, h * 2**(h-2))
    lo, hi = log_bounds(Q(h+1, h))
    tail_lo, tail_hi = band_tail(h+1)
    return tail_lo + 4*lo/2**(h-1), tail_hi + 4*hi/2**(h-1)


@cache
def mass(x):
    if x == 0:
        return Q(0), Q(0)
    h = floor(1 / x)
    if h >= TERMS:
        return band_tail(h)
    tail_lo, tail_hi = band_tail(h+1)
    lo, hi = log_bounds(x*(h+1))
    return tail_lo + 4*lo/2**(h-1), tail_hi + 4*hi/2**(h-1)


def cap(x):
    return min(x, (1-x)/2)


def certificates():
    assert mass(Q(1,3))[1] < 1
    gain = area = Q(0)
    answers = {}
    for step in range(1, 2025):
        l, r = Q(step-1,GRID), Q(step,GRID)
        c = min(cap(l), cap(r))
        v = mass(c)[0]
        delta = max(Q(0), mass(r)[0] - mass(l)[1])
        gain += (v - v*v/2)*delta
        survival = 1 - mass(r)[1] + gain
        # The exact bound decreases, since (v-v^2/2) <= 1/2.
        area += max(Q(0), survival)/(4*GRID)
        if r in (Q(1,2), Q(101,200), Q(2023,4000)):
            answers[str(r)] = floor(survival*10**7)/10**7
        if r == Q(1,2):
            assert survival > Q(38,1000)
        if r == Q(101,200):
            assert survival > Q(5,1000)
        if r == Q(2023,4000):
            assert survival > 0
    assert area > Q(884091, 10**7)
    return answers, floor(area*10**7)/10**7


def check_ordered_inequality():
    # Exercise all sets of actual marks and all pair selections on five labels.
    labels = range(5)
    pairs = list(combinations(labels, 2))
    for mask in range(1 << 5):
        marks = {p for p in labels if mask & (1 << p)}
        for choice in range(1 << len(pairs)):
            lower = 1 - len(marks)
            for i, (q, p) in enumerate(pairs):
                if choice & (1 << i) and {p, q} <= marks:
                    lower += 1 - sum(r < q for r in marks)
            assert lower <= int(not marks)


if __name__ == "__main__":
    check_ordered_inequality()
    bounds, area = certificates()
    print("Certified lower survivor fractions", bounds)
    print("Certified lower coefficient of K log K", area)
