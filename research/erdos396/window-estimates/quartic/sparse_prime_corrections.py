"""Check factorial denominator products and certify the width-four threshold."""

from fractions import Fraction as Q
from math import factorial, gcd
from functools import cache


@cache
def denominator(n, k):
    top = factorial(n+k)**2
    return top // gcd(top, factorial(2*n))


def log_interval(x):
    assert x >= 1
    z = (x-1)/(x+1)
    partial = sum(2*z**j/j for j in range(1, 56, 2))
    return partial, partial + 2*z**57/(57*(1-z*z))


def threshold_test():
    # On (1/3,1/2), T(x) = S_3 + log(3x)/2.
    lower = upper = Q(0)
    for h in range(3, 62):
        lo, hi = log_interval(Q(h+1, h))
        lower += lo / 2**(h-1)
        upper += hi / 2**(h-1)
    upper += Q(1, 62*2**60)
    xlow, xhigh = Q(43249327, 10**8), Q(43249328, 10**8)
    assert upper + log_interval(3*xlow)[1]/2 < Q(1,4)
    assert lower + log_interval(3*xhigh)[0]/2 > Q(1,4)
    area_lower = (xlow-Q(1,3))/2 + sum(Q(1, 2**(h-1)*h*(h+1)) for h in range(3, 62))
    assert area_lower > Q(7995227, 10**8)
    return float(xlow), float(xhigh)


def check_windows():
    pairs = 0
    for n in (*range(90), 211, 438, 1393):
        for width in range(19):
            full = denominator(n, width)
            for k in range(width+1):
                left = denominator(n, k)
                right = denominator(n+k, width-k)
                assert full % (left*right) == 0
                pairs += 1
    # A strict inequality and the central-binomial identity at width zero.
    assert denominator(10, 4) > denominator(10, 2)*denominator(12, 2)
    assert all(denominator(n, 0) == 1 for n in range(100))
    return pairs


if __name__ == "__main__":
    print("Direct adjacent-product checks:", check_windows())
    print("Certified interval for the width-four threshold:", threshold_test())
