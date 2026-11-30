"""Exact phase counts for four consecutive rows on the A=61 cubic.

Run with --witnesses to verify the first 80 progression parameters by
factorization, primality certification, and Legendre's formula.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd, lcm, prod
import sys
from sympy import Poly, factorint, isprime
from sextic_four import factors_and_masks, frozen_counts, log_upper, loss, x

H = 120*240**3
RESIDUE = 682707869
z = x*x-3961
P = Poly(z**3-61*240**2*z-180*240**3,x)


def misses(residue, modulus, sign):
    if residue == 0:
        return sign > 0
    if 2*residue == modulus:
        return sign < 0
    return 2*residue < modulus


def branch_phase(factor, numerator):
    _, g, h = map(int,factor.all_coeffs())
    field = prod(int(p) for p,e in factorint(g*g-4*h).items() if e%2)
    conductor = field if field%4 == 1 else 4*field
    assert H%conductor != 0
    remainders = []
    for _ in range(4):
        numerator, remainder = numerator.div(factor)
        remainders.append((int(remainder.nth(1)),int(remainder.nth(0))))
    assert remainders[0] == (0,0) and remainders[3] == (0,1) and numerator.is_zero
    (C,E),(A,B) = remainders[1:3]
    f = int(factor.eval(RESIDUE))
    phase2 = Q(f*f*(f+A*RESIDUE+B),H)%1
    phase3 = Q(f**3,H)%1
    m = lcm(phase2.denominator,phase3.denominator)
    units = [u for u in range(m) if gcd(u,m)==1]
    weights = [Q(0)]*5
    midpoints = (Q(11,10),Q(5,4),Q(7,5),Q(8,5),Q(9,5))
    for u in units:
        adverse2 = misses(phase2.numerator*u**2%phase2.denominator,phase2.denominator,C or E)
        adverse3 = misses(phase3.numerator*u**3%phase3.denominator,phase3.denominator,A or B or C or E)
        for j,t in enumerate(midpoints):
            frozen2 = C==0 or t>Q(3,2)
            frozen3 = t > (Q(5,3) if A else Q(4,3) if B else 1)
            if (frozen2 and not adverse2) or (frozen3 and not adverse3):
                continue
            moving = int(not frozen2)+int(not frozen3)+int(t<Q(3,2))+int(t<Q(6,5))
            weights[j] += Q(1,2**moving*len(units))
    return weights


def analytic():
    assert P.eval(RESIDUE)%H==0
    masks,roots=factors_and_masks(P,H,(0,1,2,3))
    assert sorted(roots)==[-61,61] and masks=={(2,'DCDCD'):7,(2,'DDDDD'):4,(1,'CCCCC'):2}
    small=1-7*loss('DCDCD')-4*loss('DDDDD')
    small-=sum(loss('CCCCC',frozen_counts(P,H,r,RESIDUE)) for r in roots)
    assert small>Q('0.75124517')
    sums=[Q(0)]*5
    for j in range(4):
        row=P+j*H
        for f,exponent in row.factor_list()[1]:
            assert exponent==1
            if f.degree()==2:
                sums=[v+w for v,w in zip(sums,branch_phase(f,row))]
    assert sums==list(map(Q,('7/16','7/8','7/8','5/4','5/4')))
    boundaries=list(map(Q,('1','6/5','4/3','3/2','5/3','2')))
    model=sum(w*log_upper(b/a) for a,b,w in zip(boundaries,boundaries[1:],sums))
    assert model<Q('0.63461889') and small-model>Q('0.11662629')
    assert small-Q(5,2)*log_upper(Q(5,4))>Q('0.19338629')
    assert small-Q(5,2)*log_upper(Q(4,3))>Q('0.03203999')
    assert small-Q(7,4)*log_upper(Q(3,2))>Q('0.041681')
    assert small-Q(7,4)*log_upper(Q(3,2))-Q(5,2)*log_upper(Q(100,99))>Q('0.016555')
    print('Low-prime lower bound, modeled large-prime mass, conditional margin:',
          float(small),float(model),float(small-model))


@cache
def certified_prime(p):
    if p<2**64:
        return isprime(p)
    factors=factorint(p-1)
    assert prod(q**e for q,e in factors.items())==p-1
    return all(certified_prime(int(q)) and any(pow(b,p-1,p)==1 and
        gcd(pow(b,(p-1)//q,p)-1,p)==1 for b in range(2,300)) for q in factors)


def factorial_order(n,p):
    total=0
    while n:
        n//=p
        total+=n
    return total


def witnesses():
    factors=[f for i in range(4) for f,_ in (P+i*H).factor_list()[1]]
    counts=Counter(); passing=[]
    for t in range(80):
        a=RESIDUE+H*t
        n=int(P.eval(a))//H-1
        relevant=set()
        for f in factors:
            v=int(f.eval(a)); fs=factorint(v)
            assert prod(p**e for p,e in fs.items())==v
            assert all(certified_prime(int(p)) for p in fs)
            relevant.update(fs)
        deficit=sum(max(0,2*factorial_order(n+4,p)-factorial_order(2*n,p)) for p in relevant)
        counts[deficit]+=1
        if deficit==0:
            passing.append((t,n))
    assert counts=={0:26,1:38,2:14,3:2}
    assert passing[0]==(2,2470869157412521041635745298517705974873730383001)
    print('Full width-four passes:',len(passing),'of 80; first:',passing[0])


if __name__=='__main__':
    analytic()
    if '--witnesses' in sys.argv:
        witnesses()
