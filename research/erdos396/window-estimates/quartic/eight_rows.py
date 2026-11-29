"""Reproduce the elliptic chart, its progression and the four prime-range bounds."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial

from sympy import Poly, QQ, symbols

from seven_sites import integral


def add(P, R):
    x, y = P
    z, v = R
    slope = ((3*x*x+1224*x+99072)/(2*y) if P == R else (y-v)/(x-z))
    X = slope*slope-612-x-z
    Y = slope*(x-X)-y
    assert Y*Y == X**3+612*X*X+99072*X+129*192**2
    return X, Y


point = Q(-384), Q(576)
x, y = add(add(point, point), point)
q = 1+192/x
quartic_y = (y/192)*(q-1)**2
assert quartic_y**2 == (33-129*q*q)*(1-q*q)
w = abs(quartic_y/(q*(1-q*q)))
q = abs(q)
h, k = w.as_integer_ratio()
assert (h, k, q) == (1731828358, 275292321, Q(15577, 34346))
assert q*q*(1-q*q)*w*w == 33-129*q*q

Z0 = 8535652785248627
period = 48*h*k
assert (Z0*Z0-h*h-129*k*k-38*h*k) % period == 0
a0 = (Z0*Z0-h*h-129*k*k)//(2*h*k)
assert a0 == 76409004441691 and a0 % 24 == 19

z = symbols("z")
a = (z*z-h*h-129*k*k)/(2*h*k)
m = (a**2-77)/4
N = Poly((m**2-1)/24, z, domain=QQ)
for r, v, f in [(129, w, Q(1)), (33, q*q*w, q)]:
    assert Poly((a+v)**2-(f*z/k)**2-(a*a-r), z, domain=QQ).is_zero
assert Poly((m+2-a)*(m+2+a)-24*(N.as_expr()-3), z, domain=QQ).is_zero

D, P = N.clear_denoms(convert=True)
derivatives = [Poly(P.diff((z, j)).as_expr()/factorial(j), z, domain=QQ) for j in range(1, 8)]
rows = {}
all_factors = set()
for i in range(-19, 76):
    rows[i] = []
    for f, e in (P-D*i).factor_list()[1]:
        f = f.set_domain(QQ).monic()
        assert e == 1 and f not in all_factors and f.degree() >= 2
        all_factors.add(f)
        rs = [g.rem(f) for g in derivatives]
        assert all(not v.is_zero for v in rs)
        rows[i].append("".join("D" if v.degree() else "C" for v in rs))

for first, last, expected, lower in [
        (0,18,(21,12,2),"0.835953365"), (-3,18,(24,12,2),"0.830925620"),
        (0,56,(63,14,2),"0.745182458"), (-19,75,(102,16,2),"0.659439296")]:
    counts = Counter(mask for i in range(first,last+1) for mask in rows[i])
    keys = ("DDDDDDD", "DCDCDCD", "DCDDDDD")
    assert counts == dict(zip(keys, expected))
    loss_upper = sum(counts[m]*integral(m,None)[1] for m in keys)
    loss_lower = sum(counts[m]*integral(m,None)[0] for m in keys)
    assert Q(lower) < 1-loss_upper <= 1-loss_lower < Q(lower)+Q(1,10**9)
    print(first, last, "lower proportion exceeds", lower)

p = 14869
assert all(p % j for j in range(2, 122))
old_a = (39**2-133)//4
old_m = (old_a**2-77)//4
old_n = (old_m**2-1)//24
assert (old_n-3) % p == 0 and p*p > max(old_a**3, 2*old_n) and 2*(old_n%p) < p
print("Chart, progression, two factorizations and the failed prime on the earlier family verified.")
