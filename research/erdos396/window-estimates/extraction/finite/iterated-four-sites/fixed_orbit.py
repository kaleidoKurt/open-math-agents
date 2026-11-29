"""Finite certificates for the genus-three 193 orbit and complementary genus-two quotient."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

P = 1177191677
Q = 72502724


def coefficient_formula():
    A,B=Fraction(73,180),Fraction(-7093,180)
    h,y=Fraction(553,73),Fraction(1796,219)
    s=A*h*h+B
    assert s*s-193==y*y
    assert h*s/y-y/(2*A*h)==Fraction(-P,Q)
    assert h*(-s+y)/y==Fraction(40369,1796)
    assert h*(-s-y)/y==Fraction(960561,131108)==Fraction(193,Q)*1659**2
    assert (7093**2-180**2*193)%73==51
    assert pow(51,36,73)==pow(193,36,73)==72


def bounded_denominator_points():
    # For h=u/Q, both 73u²−7093Q² and its putative square-difference root are integers.
    factorization = {2:12, 3:4, 5:2, 7:4, 73:4, 79:4, 97:1, 449:4}
    target = 180**2*97*Q**4
    assert prod(p**e for p, e in factorization.items()) == target
    assert all(not any(p%d == 0 for d in range(2,isqrt(p)+1)) for p in factorization)
    divisors = [1]
    for p, e in factorization.items():
        divisors = [d*p**k for d in divisors for k in range(e+1)]
    points = set()
    for l in divisors:
        r = target//l
        if l>r or (l+r)%2:
            continue
        for sign in (-1,1):
            m = 7093*Q*Q+sign*((l+r)//2)
            if m<0 or m%73:
                continue
            u = isqrt(m//73)
            if 73*u*u==m:
                points.add(Fraction(u,Q))
                points.add(Fraction(-u,Q))
    assert points == {Fraction(12331,1106), -Fraction(12331,1106)}
    squares = [(Q*h+P)/193 for h in sorted(points)]
    assert all(r.denominator == 193 for r in squares)
    print("All h with Qh integral:", sorted(points), "v² values:", squares)


def quotient_counts(p):
    # Modulo p, the quintic for the complementary quotient can be multiplied by
    # the rational square 193² 180² to give 193(Qx+P)((73x²−7093)²−180²·97).
    assert p>2 and (73*97*193*180*Q)%p
    assert (7093**2-180**2*97)%p
    assert ((73*P**2-7093*Q**2)**2-180**2*97*Q**4)%p
    squares = {i*i % p for i in range(1,p)}
    tau = next(a for a in range(2,p) if a not in squares)

    def character(a):
        a %= p
        return 0 if not a else 1 if a in squares else -1

    def mul(x,y):
        a,b=x; c,d=y
        return (a*c+tau*b*d)%p, (a*d+b*c)%p

    def value(a,b):
        u,v=mul((a,b),(a,b))
        y=(73*u-7093,73*v)
        s,t=mul(y,y)
        return mul((193*(Q*a+P),193*Q*b),(s-180**2*97,t))

    n1=p+1+sum(character(value(x,0)[0]) for x in range(p))
    n2=p*p+1
    for a,b in product(range(p),repeat=2):
        y,z=value(a,b)
        n2+=character(y*y-tau*z*z)
    assert (n1*n1+n2)%2==0
    jac=(n1*n1+n2)//2-p
    return n1,n2,jac


def verify_descents_and_reductions():
    # Lucas's primality criterion, using complete factorizations of n-1.
    certificates = {
        661834286881: {2:5, 3:1, 5:1, 13:1, 17:1, 19:1, 41:1, 8009:1},
        423590335374787252513: {2:5, 3:1, 29:1, 152151700924851743:1},
        152151700924851743: {2:1, 76075850462425871:1},
        76075850462425871: {2:1, 5:1, 7:1, 1109:1, 979980039449:1},
        979980039449: {2:3, 1619:1, 75662449:1},
        75662449: {2:4, 3:1, 61:1, 25841:1},
    }
    for n, factors in certificates.items():
        assert prod(q**e for q,e in factors.items())==n-1
        for q in factors:
            assert q in certificates or all(q%k for k in range(2,isqrt(q)+1))
            assert any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//q,n)-1,n)==1 for a in range(2,256))
    h0=Fraction(-P,Q)
    H=(73*h0**2-7093)**2 - 180**2*97
    assert H.numerator == 3**5*11*661834286881*423590335374787252513
    assert 7093**2-180**2*97==193*244393
    assert all(244393%k for k in range(2,isqrt(244393)+1))
    disc=97**2*73**2*193*244393
    assert disc==2365022410023289 and isqrt(9*disc)//32 == 4559202
    rows={p:quotient_counts(p) for p in (13,23,41)}
    assert rows=={13:(8,194,116),23:(22,562,500),41:(42,1674,1678)}
    assert gcd(rows[13][2],rows[41][2])==2 and rows[13][2]%41 and rows[41][2]%13
    for p, trace_center, sf, other in ((13,3,5,79),(23,1,29,233)):
        n1,n2,_=rows[p]
        a=p+1-n1
        b=(n2-1-p*p+a*a)//2
        assert a==2*trace_center and b-2*p==trace_center**2-sf
        r=trace_center**2+sf-4*p
        assert r*r-4*trace_center**2*sf==16*other
        assert isqrt(other)**2!=other and isqrt(sf*other)**2!=sf*other
        assert (2*(trace_center**2+sf-2*p))%p
        print("p, characteristic coefficients, real quadratic field:",p,a,b,sf)
    print("C and J point counts",rows)


if __name__=='__main__':
    coefficient_formula()
    bounded_denominator_points()
    verify_descents_and_reductions()
