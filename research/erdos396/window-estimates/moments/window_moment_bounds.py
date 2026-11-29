"""Outward rational bounds for the failed-prime factorial-moment estimates."""
from fractions import Fraction as F
from math import factorial


def log_interval(ratio, terms=9):
    z = (ratio - 1) / (ratio + 1)
    assert 0 <= z < 1
    lower = 2 * sum(z**(2*j+1) / (2*j+1) for j in range(terms))
    error = 2*z**(2*terms+1) / ((2*terms+1)*(1-z*z))
    return lower, lower+error


def t_interval(r, last=60):
    low, high = F(0), F(0)
    for h in range(r, last+1):
        log_low, log_high = log_interval(F(h+1, h))
        low += log_low / 2**(h-1)
        high += log_high / 2**(h-1)
    high += F(1, 2**(last-1)*(last+1))
    return low, high


def polynomial_bounds(coeff, lo, hi):
    lower = sum(a * (lo if a >= 0 else hi)**i for i, a in enumerate(coeff))
    upper = sum(a * (hi if a >= 0 else lo)**i for i, a in enumerate(coeff))
    return lower, upper


for length, cutoff, expected_lo, expected_hi in [
    (18,4,'0.4029','0.4260'), (19,4,'0.3787','0.4073'),
    (18,5,'0.69799','0.69805'), (19,5,'0.68418','0.68426'),
]:
    lo, hi = (length*v for v in t_interval(cutoff))
    odd = cutoff - (cutoff % 2 == 0)
    even = cutoff - (cutoff % 2 == 1)
    def partial(degree):
        return polynomial_bounds([F((-1)**j, factorial(j)) for j in range(degree+1)], lo, hi)
    lower, upper = partial(odd)[0], partial(even)[1]
    assert F(expected_lo) < lower <= upper < F(expected_hi)
    print(length, cutoff, float(lower), float(upper))

for length, exponent in [(18,F(8,25)), (19,F(5,16))]:
    lo, hi = t_interval(4)
    blo, bhi = log_interval(4*exponent)
    lo, hi = length*(lo+blo/4), length*(hi+bhi/4)
    assert hi < 2
    lower, _ = polynomial_bounds([1, -1, F(5,12), F(-1,12)], lo, hi)
    assert lower > F(1,125)
    print(length, exponent, 'cubic lower bound', float(lower))
