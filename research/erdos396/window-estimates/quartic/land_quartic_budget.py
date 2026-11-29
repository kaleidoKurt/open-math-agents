"""Certify the small-prime bound and the separate comparison model for ell=3."""

from fractions import Fraction as F
from math import gcd

from asymmetric_flanks import cost_bounds, log_bounds


Q = 840*36**2
A0 = 4981
ROOTS = (23,-23,31,-31)


def adverse(z, negative):
    return 0 < 2*z < Q or (z==0 and not negative) or (2*z==Q and negative)


def signed_counts():
    classes = [p for p in range(Q) if gcd(p,Q)==1]
    totals = [0,0,0]
    for r in ROOTS:
        b = A0-r
        coeff = (0, 4*r*(r*r+515), 6*r*r+1030, 4*r, 1)
        numer = [sum(coeff[k]*b**k for k in range(h,5))%Q for h in (2,3,4)]
        counts = [0,0,0]
        for u in classes:  # u represents p inverse mod Q.
            for j,h in enumerate((2,3,4)):
                if not adverse(numer[j]*pow(u,h,Q)%Q, coeff[h-1]<0):
                    break
                counts[j] += 1
        totals = [a+b for a,b in zip(totals, counts)]
        print(r, counts)
    assert len(classes)==248832 and totals==[419328,209664,62720]
    return [F(4)] + [F(a,len(classes)) for a in totals]


if __name__ == '__main__':
    f = signed_counts()
    lim = 36
    linear = F(0)
    s = F(0)
    bands = [(0,F(1,2)), (F(1,2),F(2,3)),
             (F(2,3),F(3,4)), (F(3,4),1)]
    for h in range(4,lim+1):
        s += log_bounds(F(h+1,h))[1] / 2**(h-1)
        for j,(low,high) in enumerate(bands):
            left, right = max(low,F(4,h+1)), min(high,F(4,h))
            if left < right:
                linear += f[j]*log_bounds(right/left)[1] / 2**(h-1-j)
    tail = F(1,(lim+1)*2**(lim-1))
    s += tail
    linear += 4*tail
    assert linear < F(119162,10**6)
    s4 = cost_bounds(F(1,4))[1]
    s6 = cost_bounds(F(1,6))[0]
    quadratic_small = 6*s4 + 4*(s4-s6)
    assert quadratic_small < F(444358,10**6)
    assert 1-linear-quadratic_small > F(436480,10**6)
    for beta,lower_millionths in [(F(1,4),52903),(F(279,1000),325)]:
        upper_high = F(4,3)*log_bounds(1/(1-beta))[1]
        assert 1-linear-quadratic_small-upper_high > F(lower_millionths,10**6)
    print('Proven quadratic cost through X <0.444358; joint pass fraction >0.436480.')
    # The remaining calculation models unresolved large-prime averages.
    log43 = log_bounds(F(4,3))[1]
    log32 = log_bounds(F(3,2))[1]
    log98 = log_bounds(F(9,8))[1]
    model = (6*s + linear + F(1,2)*(F(1,2)*log43 + log32)
             + F(1,2)*log43 + log98 + F(1,6)*log43)
    assert model < F(990591,10**6)
    print('Proven linear-root cost <0.119162; full comparison-model cost <0.990591.')
