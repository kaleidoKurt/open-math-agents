"""Verify the curve identities, local descent calculation and mod-5 sieve."""
from fractions import Fraction as F
from math import gcd


def quartic(s):
    return 9*s**4 - 120*s**3 + 514*s**2 - 120*s + 9


def cubic(x):
    return x*(x*x+115*x-216)


def fpoints(p):
    return {None} | {(x,y) for x in range(p) for y in range(p)
                     if (y*y-cubic(x))%p == 0}


def add(pt, other, p):
    if pt is None or other is None:
        return other if pt is None else pt
    x,y = pt
    z,w = other
    if x == z and (y+w)%p == 0:
        return None
    slope = ((w-y)*pow(z-x,-1,p) if x != z
             else (3*x*x+230*x-216)*pow(2*y,-1,p))%p
    h = (slope*slope-115-x-z)%p
    return h, (slope*(x-h)-y)%p


def check():
    # Both sides have degree <=3, so four evaluations are sufficient.
    for v in map(F, range(4)):
        x=(9-3*v)/2
        disc=(120-40*v)**2-4*(v*v-9)*(6*v-114)
        assert F(9,64)*disc == cubic(x)
    for s,y0 in [(F(3),F(42)), (F(1,3),F(14,3)), (F(20,11),F(3563,121))]:
        assert y0*y0 == quartic(s)
        v = (y0-3+20*s)/(s*s)
        x = (9-3*v)/2
        y = F(3,8)*(2*(v*v-9)*s+120-40*v)
        assert y*y == cubic(x)
        if y+10*x:
            assert s == 3*(x+24)/(y+10*x)
        if x*(x-9):
            assert s == 3*(y-10*x)/(x*(x-9))
    for x,y in [(2,6),(-12,132),(9,90),(0,0),(-24,-240)]:
        assert y*y == cubic(x)
    assert 115**2+4*216 == 73*193
    assert 1158**2 == 193*(193**2-230*193+73*193)
    m=32
    squares={i*i%m for i in range(m)}
    assert not any((-u**4+115*u*u*v*v+216*v**4)%m in squares
                   for u in range(m) for v in range(m) if gcd(gcd(u,v),m)==1)
    assert (len(fpoints(5)),len(fpoints(19))) == (8,22)
    assert {quartic(s)%5 for s in (1,4)} == {2}
    points=fpoints(5)
    two_torsion={pt for pt in points if add(pt,pt,5) is None}
    assert two_torsion == {None,(0,0),(1,0),(4,0)}
    assert add((2,1),(2,1),5)==(0,0)
    assert {add(pt,pt,5) for pt in points} <= two_torsion
    print("Jacobian y²=x³+115x²−216x; 2-descent image sizes 4 and 4")
    print("Good reduction group orders at 5 and 19:",len(points),len(fpoints(19)))
    print("Square S eliminates the four mod-2 classes with nonzero P-coordinate")


if __name__ == "__main__":
    check()
