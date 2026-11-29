"""Rational bounds for the asymmetric two-flank calculation."""

from fractions import Fraction as F
from math import floor, prod


def log_bounds(x):
    assert x >= 1
    y = (x - 1) / (x + 1)
    n = 18
    value = sum(2 * y ** (2*j+1) / (2*j+1) for j in range(n))
    tail = 2 * y ** (2*n+1) / ((2*n+1)*(1-y*y))
    return value, value + tail


def cost_bounds(e):
    cap = 36
    lower = upper = F(0)
    for j in range(floor(1/e), cap+1):
        first, last = log_bounds((j+1) * min(e, F(1, j)))
        weight = F(1, 2**(j-1))
        lower += first*weight
        upper += last*weight
    return lower, upper + F(1, (cap+1)*2**(cap-1))


def limiting_bounds(e, s_left=F(1,4), s_right=None):
    if s_right is None:
        s_right = F(1,2)-e-s_left
    lo_a, hi_a = log_bounds(2*(1-s_left))
    lo_b, hi_b = log_bounds(2*(1-s_right))
    lo_t, hi_t = cost_bounds(e)
    return 1-hi_a-hi_b-2*hi_t, 1-lo_a-lo_b-2*lo_t


def check(name, e, left, right, expected, min_margin):
    def intervals(starts):
        return [(F(x,10**6), F(x+1,10**6)) for x in starts]

    left, right = intervals(left), intervals(right)
    all_bins = left + right
    for bins in (left, right):
        assert all(bins[j][1] < bins[j+1][0] for j in range(len(bins)-1))
        assert sum(b for a,b in bins) < F(1,4)
    for a,b in all_bins:
        j = floor(1/b)
        assert F(1,j+1) < a < b < F(1,j)
        assert b < e
    assert e + sum(b for a,b in all_bins) < F(1,2)
    lo_left, lo_right = (sum(a for a,b in bins) for bins in (left, right))
    limit, _ = limiting_bounds(e, lo_left, lo_right)
    cost = sum(F(1,2**(floor(1/b)-1)) for a,b in all_bins)
    margin = limit-cost
    assert margin > min_margin
    defects = tuple(floor((1-s)/e) for s in (lo_left,lo_right))
    assert defects == expected
    # Each weight is bounded by prod floor(1/a). Since log(1+x)>=x/(1+x),
    # each bin's normalized reciprocal-prime mass is at least (b-a)/b.
    lower_mass_ratio = prod((b-a)/(b*floor(1/a)) for a,b in all_bins)
    assert lower_mass_ratio * margin > F(513, 2**511)
    print(f'{name}: normalized surplus above {min_margin}; possible bad primes {defects}')


if __name__ == '__main__':
    check('0.147', F(147,1000), [49950,49955,49960,49965,49970],
          [34385,34390,34395], (5,6), F(1,2500))
    check('0.144', F(144,1000), [43960,43970,43980,43990,44000],
          [45345,45350,45355], (5,5), F(1,5000))
    check('0.142', F(142,1000), [58950,59650,60290], [58950,59650,60290],
          (5,5), F(1,3000))
    assert limiting_bounds(F(14750,100000))[0] > 0
    assert limiting_bounds(F(14751,100000))[1] < 0
    assert limiting_bounds(F(148,1000))[1] < -F(7,10000)
    print('Limiting common cutoff belongs to (0.14750,0.14751).')
