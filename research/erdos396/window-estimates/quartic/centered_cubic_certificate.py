"""Exact arithmetic in the rank-one exclusion of a partly split fourth fiber."""

from fractions import Fraction
from math import isqrt, lcm


def poly_mul(a, b):
    result = [0]*(len(a)+len(b)-1)
    for i, coeff in enumerate(a):
        for j, other in enumerate(b):
            result[i+j] += coeff*other
    return result


def verify_height_bound(f, g, identities, bits):
    """Coefficients in each chart run from constant to leading."""
    constants = []
    lower_ratios = []
    for F, G, (a, b, c) in zip((f, f[::-1]), (g, g[::-1]), identities):
        left = poly_mul(F, a)
        right = poly_mul(G, b)
        size = max(len(left), len(right))
        left += [0]*(size-len(left))
        right += [0]*(size-len(right))
        assert [x+y for x,y in zip(left, right)] == [c]+[0]*(size-1)
        constants.append(c)
        lower_ratios.append(Fraction(sum(map(abs, a+b)), c))
    # Two homogenized identities bound the common divisor by this lcm.
    # In the real chart with |t|≤1 the triangle inequality gives lower_ratios.
    loss = lcm(*constants)*max(lower_ratios)
    growth = max(sum(map(abs, f)), sum(map(abs, g)))
    assert max(growth, loss) <= 2**bits
    return growth, loss


def add_generator(point):
    gx, gy = Fraction(-2), Fraction(6)
    x, y = point
    if x == gx:
        assert y == gy
        slope = (3*x*x-12)/(2*y)
    else:
        slope = (y-gy)/(x-gx)
    xx = slope*slope-x-gx
    return xx, slope*(x-xx)-y


def is_square(value):
    return (value >= 0 and isqrt(value.numerator)**2 == value.numerator
            and isqrt(value.denominator)**2 == value.denominator)


def check():
    double = verify_height_bound(
        [144,-160,24,0,1], [80,-48,0,4,0],
        [([-64,0,4], [180,-20,0,-1], 5184),
         ([81,-60,-904,1840], [15,-260,3320,-3312], 81)], 20)
    projection = verify_height_bound(
        [4,-8,4,0], [20,-12,0,1],
        [([9,-2,-1], [0,4], 36),
         ([3,32,-20], [9,-12,4], 9)], 9)
    reverse_projection = verify_height_bound(
        [16,-8,1,0], [20,-12,0,1],
        [([-4,3,1], [5,-1], 36),
         ([8,28,-180], [9,-8,144], 9)], 11)
    point = Fraction(-2), Fraction(6)
    hits = []
    reverse_hits = []
    for n in range(1,33):
        z,y = point
        assert y*y == z**3-12*z+20
        w,x = 2*(z-1)/y,(z-4)/y
        assert w**3-w == 2*(x**3-x)
        if n <= 29 and is_square(4-3*x*x):
            hits.append((n,w,x))
        if n <= 29 and is_square(4-3*w*w):
            reverse_hits.append((n,w,x))
        if n == 32:
            H = max(abs(z.numerator), z.denominator)
            assert H == 63334539252839 and H > 2**45
        point = add_generator(point)
    assert hits == [(1,-1,-1),(2,-1,0),(3,1,-1),(4,0,1)]
    assert hits == reverse_hits
    assert Fraction(45-7,32**2) > Fraction(1,32)
    assert Fraction(3*30**2,4*32) > 21 > Fraction(2*20+2*11,3)
    print('Doubling growth, loss:',double)
    print('Projection growth, loss:',projection)
    print('Reverse projection growth, loss:',reverse_projection)
    print('H(Z(32G)):',H)
    print('Admissible (n,w,x) in each direction for 1≤n≤29:',hits)


if __name__ == '__main__':
    check()
