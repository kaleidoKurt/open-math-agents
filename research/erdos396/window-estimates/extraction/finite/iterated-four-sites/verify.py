"""Exact identities for the elliptic centers, integral 193 pullback and residual octic."""
from fractions import Fraction as Q
from math import gcd, isqrt

alpha = Q(73, 180)
beta = Q(-7093, 180)
E_A = 517789
K = 1177191677
D = 72502724
period = 51840*D


def a(t):
    return alpha*t*t + beta


def is_square(x):
    x = Q(x)
    return x >= 0 and all(isqrt(k)**2 == k for k in (x.numerator, x.denominator))


def H(v):
    coeffs = [37249, -123592182, -249356557384, 1105557453055734, -856293297149965113]
    result = 0
    for c in coeffs:
        result = result*v+c
    return result


def reduced_curve_size(d, p):
    b = 6570**2*d
    assert (b*(E_A**2 - 4*b)) % p
    squares = [0]*p
    for y in range(p):
        squares[y*y % p] += 1
    return 1 + sum(squares[(x**3 + E_A*x*x + b*x) % p] for x in range(p))


def elliptic_data(h, d, yabs, x, torsion_places):
    assert a(h)**2 - d == yabs**2
    y = 73*x*h
    b = 6570**2*d
    assert y*y == x**3+E_A*x*x+b*x
    tangent = (3*x*x + 2*E_A*x + b)/(2*y)
    twice_x = tangent*tangent - E_A - 2*x
    assert (9*x + 3*E_A).denominator > 1 or (9*twice_x + 3*E_A).denominator > 1
    orders = [reduced_curve_size(d, p) for p in torsion_places]
    assert gcd(*orders) == 2
    print(f"d={d}, h={h}, sqrt={yabs}, torsion reduction orders={orders}")


def lift(h, d, z):
    assert z*z - 2*a(h)*z + d == 0
    return 2*h*(z*z-d), 2*z*(alpha**2*h**4-beta**2+d)/alpha


def T(v):
    return Q(193*v*v-K, D)


if __name__ == "__main__":
    h97 = Q(12331, 1106)
    elliptic_data(h97, 97, Q(24044673,4892944), Q(249817680,6241), [11,13,17])
    h193 = Q(-553, 73)
    elliptic_data(h193, 193, Q(1796,219), Q(-52110), [7,11])
    L, M = lift(h193,193,Q(-579,73))
    for v in [0,1]:
        assert (Q(386,5329)*v)**2 == L*T(v)+M
    assert period == 3758541212160
    for v,r,first in [(862402519,38629,1979807741029), (20603582551,12709,1130026086876709)]:
        assert T(v) == first and first % 51840 == r
        assert (193*v*v-K-D*r) % period == 0
    denom = 5185272382017200656275468544
    for v in range(9):  # two polynomials of degree at most eight
        assert H(v)*H(-v) == denom*((73*T(v)**2-7093)**2 - 32400*193)
    # Both signs of h97 give linear expressions with the same positive constant.
    P97, K97 = 47876804459518188, 1169565573264102229
    for z, S in [(Q(6241,392), 73), (Q(38024,6241), 73*97)]:
        L, M = lift(h97,97,z)
        assert abs(M/L) == Q(K97,P97) and M > 0
        assert is_square(abs(L)*S/P97)
        assert K97 % 73 == 59 and P97 % 73 == 0
    L, M = lift(h193,193,Q(-73,3))
    assert abs(M/L) == Q(K,D) and M > 0 and is_square(abs(L)/D)
    assert D % 73 == 0 and pow(K,36,73) == 72
    # The quartic and octic irreducibility obstructions are exact norm tests.
    assert not is_square(7093**2 - 32400*97)
    constant = a(T(0))**2 - 97
    assert constant == Q(9251438048901046321423010796004449,2074108952806880262510187417600)
    assert not is_square(constant)
    for r in [12709,13211,38629,39131]:
        assert a(r).denominator == 1 and a(r) % 32 == 23
    assert (23**2-97)%64 == 48
    print("193 integral progressions, quartic polynomial identity and 97 obstructions verified.")
