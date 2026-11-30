"""Verify two sextic factorial-window families and their rational density bounds."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, gcd, lcm

from sympy import Poly, symbols


x = symbols("x")
old_roots = (-8, -7, -5, -3, 0, 3, 5, 7, 8)


def factors_and_masks(P, H, shifts):
    masks = Counter()
    roots = []
    for shift in shifts:
        fs = (P + shift*H).factor_list()[1]
        for f, exponent in fs:
            assert exponent == 1
            derivatives = [P.diff((x,j)).rem(f) for j in range(1,6)]
            assert all(not v.is_zero for v in derivatives)
            if f.degree() == 1:
                root = -f.nth(0)/f.nth(1)
                assert root.is_Integer
                roots.append(int(root))
            mask = "".join("D" if v.degree() else "C" for v in derivatives)
            masks[(f.degree(), mask)] += 1
    return masks, roots


def frozen_counts(P, H, root, residue):
    terms = [sum(comb(k,j)*int(P.nth(k))*root**(k-j) for k in range(j,7))
             for j in range(7)]
    assert all(terms[1:])
    v = residue-root
    phases = [Q(v**j*sum(terms[k]*v**(k-j) for k in range(j,7)), H)
              for j in range(2,7)]
    modulus = lcm(*(g.denominator for g in phases))
    units = [i for i in range(modulus) if gcd(i,modulus) == 1]
    count = len(units)
    survival = [Q(1)]
    for j, g in enumerate(phases, 2):
        den = g.denominator
        def misses(i):
            r = g.numerator*pow(i,j,den) % den
            if r == 0:
                return terms[j-1] > 0
            if 2*r == den:
                return terms[j-1] < 0
            return 2*r < den
        units = [i for i in units if misses(i)]
        survival.append(Q(len(units),count))
    return tuple(survival)


@cache
def log_upper(r):
    z = (r-1)/(r+1)
    assert 0 < z < 1
    return 2*sum(z**k/k for k in range(1,20,2)) + 2*z**21/(21*(1-z*z))


@cache
def loss(mask, weights=(Q(1),)*6):
    value = Q(0)
    for h in range(6,52):
        left, right = Q(6,h+1), Q(6,h)
        boundaries = [Q(k,k+1) for k in range(1,6)]
        cuts = sorted({left,right} | {z for z in boundaries if left < z < right})
        for l, r in zip(cuts,cuts[1:]):
            x0 = (l+r)/2
            moving = sum(m=="D" or x0<b for m,b in zip(mask,boundaries))
            value += weights[5-moving]*log_upper(r/l) / 2**(h-6+moving)
    # From h=52 all five lower digits move; log(1+1/h) < 1/52.
    return value + Q(1,52*2**50)


def first_family():
    H = 120*24**3
    t = 13*x*x-205
    P = Poly(t**3 - 49*24**2*t,x)
    masks, roots = factors_and_masks(P,H,(-1,0,1))
    assert masks == {(2,"DCDCD"):7, (1,"CCCCC"):4}
    assert sorted(roots)==[-5,-1,1,5]
    fourth, _ = factors_and_masks(P,H,(2,))
    assert fourth == {(6,"DDDDD"):1}
    mass = 7*loss("DCDCD") + sum(loss("CCCCC",frozen_counts(P,H,r,13)) for r in roots)
    assert 1-mass > Q("0.76746859")
    assert 1-mass-loss("DDDDD") > Q("0.75888904")
    # The numerator's k=2 digit for m=r+pk depends on the unit residue of p.
    for r in old_roots:
        failures = 0
        for p in range(1,120):
            if gcd(p,120) != 1:
                continue
            k = (83-r)*pow(p,-1,120)%120
            phase = k*k*(83+2*r)%120
            sign = 3*r*r-49
            failures += (0 < 2*phase < 120 or (phase==0 and sign>0) or
                         (phase==60 and sign<0))
        assert failures == (16 if r in (-8,5) else 0)
    assert (13*13**2-205)//24 == 83 and H%(120*24)==0
    print("Full triple, plus truncated fourth:", float(1-mass),float(1-mass-loss("DDDDD")))


def second_family():
    c,d = 22752,204580
    H = 120*c**3
    M,a = 1294133760,26788814
    t = x*x-d
    P = Poly(t**3 - 49*c*c*t,x)
    U = Poly(x**3+1034*x*x+227708*x-23376680,x)
    V = Poly(x**3-1034*x*x+227708*x+23376680,x)
    assert P+2*H == U*V
    assert (a*a-d) % (120*c) == 83*c and M%(120*c)==0
    masks, roots = factors_and_masks(P,H,(-1,0,1,2))
    assert not roots and masks == {(2,"DCDCD"):9,(3,"DDDDD"):2}
    G = M//10
    assert M*M == 1185*H and 20*G*G == 237*H
    assert U.eval(a)%M==0 and V.eval(a)%G==0 and gcd(V.eval(a)//G,10)==1
    assert {237*i*i%20 for i in range(20) if gcd(i,10)==1} == {13,17}
    assert 1-9*loss("DCDCD")-2*loss("DDDDD") > Q("0.72909657")
    print("All four, low and high primes:",float(1-9*loss("DCDCD")-2*loss("DDDDD")))


def asymmetric():
    P = Poly(x**6-120*x**4+3684*x*x-6400,x)
    H = 6480
    masks,roots = factors_and_masks(P,H,(0,-1,-2,-3))
    assert masks == {(2,"DCDCD"):6,(2,"DDDDD"):4,(1,"CCCCC"):4}
    assert sorted(roots)==[-8,-2,2,8]
    for b,small,combined in [(40,"0.78400918","0.11457853"),(44,"0.77839499","0.10896434")]:
        mass = 6*loss("DCDCD")+4*loss("DDDDD")
        mass += sum(loss("CCCCC",frozen_counts(P,H,r,b)) for r in roots)
        assert 1-mass > Q(small)
        tail = 3*log_upper(Q(5,4))
        assert 1-mass-tail > Q(combined)
        print("Asymmetric progression",b,"low primes, low and high:",float(1-mass),float(1-mass-tail))


if __name__ == "__main__":
    first_family()
    second_family()
    asymmetric()
