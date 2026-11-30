"""Exact roots, factors, finite witnesses and signed Kummer checks for 3G."""
from fractions import Fraction as F
from math import gcd, lcm, isqrt
from functools import cache
import sys
import numpy as np
import sympy as sp

W=45049
L=18480*360**3
X=sp.Symbol('X')
N=(X**2-W)**3-2689*360**2*(X**2-W)
BRANCHES=[]
for offset in (-1,0,1,2):
    num=sp.Poly(N+L*offset,X)
    for factor,e in sp.factor_list(num)[1]:
        assert e==1 and factor.degree()==2
        _,g,h=map(int,factor.all_coeffs())
        quotient=num
        coeff=[]
        for _ in range(4):
            quotient,rem=quotient.div(factor)
            coeff.append((int(rem.nth(1)),int(rem.nth(0))))
        assert coeff[0]==(0,0) and coeff[3]==(0,1) and quotient.is_zero
        C,E=coeff[1]; A,B=coeff[2]
        BRANCHES.append((offset,g,h,A,B,C,E))


def phases(x):
    assert ((x*x-W)**3-2689*360**2*(x*x-W))%L==0
    for offset,g,h,A,B,C,E in BRANCHES:
        f=x*x+g*x+h
        n2=f*f*(f+A*x+B);n3=f**3
        z2,z3=gcd(L,n2),gcd(L,n3)
        yield n2//z2%(L//z2),L//z2,n3//z3%(L//z3),L//z3,(C or E),(A or B or C or E),A!=0


def bad(r,d,sign):
    return ((r>0)&(2*r<d))|((r==0)&(sign>=0))|((2*r==d)&(sign<0))


@cache
def unit_powers(d):
    units=np.array([i for i in range(1,d+1) if gcd(i,d)==1],dtype=np.int64)
    return units**2%d,((units**2%d)*units)%d


def rowstats(x):
    upper=[];middle=[]
    for a,d,b,e,s,t,odd in phases(x):
        u2,u3=unit_powers(lcm(d,e))
        bad2=bad((u2%d)*a%d,d,s)
        bad3=bad((u3%e)*b%e,e,t)
        count=int((bad2&bad3).sum());upper.append(F(count,len(u2)))
        middle.append(F(int(bad2.sum()),len(u2)) if odd else upper[-1])
    return upper,middle


def factorial_order(n,p):
    result=0
    while n:
        n//=p
        result+=n
    return result


def finite_witness(x):
    m,rem=divmod(x*x-W,360); assert rem==0
    R,rem=divmod(m**3-2689*m,18480); assert rem==0
    n=R-2
    primes={p for i in range(1,5) for p in sp.factorint(n+i)}
    assert all(factorial_order(2*n,p)>=2*factorial_order(n+4,p) for p in primes)
    return n


def points():
    gx,gy=F(15),F(48)
    x,y=gx,gy
    for i in range(2,5):
        slope=(3*x*x-99)/(2*y) if x==gx else (y-gy)/(x-gx)
        xx=slope**2-x-gx; yy=slope*(x-xx)-y; x,y=xx,yy
        assert y*y==x**3-99*x+414
        u=2+24/(x-15); root=1/u; A=(2*root**3-1)/(2*root-1); B=(1-A)/2
        disc=4*A-3*root*root; sq=F(isqrt(disc.numerator),isqrt(disc.denominator))
        assert sq*sq==disc
        roots=sorted((root,(-root+sq)/2,(-root-sq)/2))
        assert all(t**3-A*t==B for t in roots)
        print(i,x,y,A,B,roots)


def main():
    points()
    assert len(BRANCHES)==12 and (64843**2-W)%(360*18480)==0
    for offset,g,h,*_ in BRANCHES:
        disc=sp.factorint(g*g-4*h)
        assert any(v%2 and L%p for p,v in disc.items())
    examples=(2063,4363,4943,5623,13777)
    print('verified full widths',[(x,finite_witness(x)) for x in examples])
    print('exact factors',[(i,g,h) for i,g,h,*_ in BRANCHES])
    for x in map(int,sys.argv[1:] or (260363,426377)):
        u,m=rowstats(x);print(x,'mid',sum(m),*[str(a) for a in m]);print(x,'top',sum(u),*[str(a) for a in u])


if __name__=='__main__':main()
