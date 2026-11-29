"""Exact local obstruction tests for fixed centers on two elliptic quartics."""
from fractions import Fraction as F
from math import isqrt

A=F(73,180)
B=F(-7093,180)
CLASSES=(12709,13211,38629,39131)


def add(P,Q,a,b):
    if not P:return Q
    if not Q:return P
    x,y=P
    z,w=Q
    if x==z and y==-w:return None
    s=(w-y)/(z-x) if x!=z else (3*x*x+2*a*x+b)/(2*y)
    h=s*s-a-x-z
    return h,s*(x-h)-y


def val(x,p):
    if x==0:return 10**7
    n=F(x).numerator;d=F(x).denominator
    v=0
    while n%p==0:v+=1;n//=p
    while d%p==0:v-=1;d//=p
    return v


def local(p,L,M,r):
    c=L*r+M
    v=val(c,p);k=val(L*51840,p)
    if v>=k:return True
    if v%2:return False
    u=c/F(p)**v
    m=min(3,k-v) if p==2 else 1
    q=p**m
    z=u.numerator*pow(u.denominator,-1,q)%q
    return (z==1) if p==2 else pow(z,(p-1)//2,p)==1


def options(d,X,Y):
    h=Y/(73*X)
    zz=X/6570
    for z in (zz,d/zz):
        l=2*h*(z*z-d)
        m=2*z*(A*A*h**4-B*B+d)/A
        yield z,l,m


if __name__=='__main__':
    primes=[p for p in range(2,272) if all(p%k for k in range(2,isqrt(p)+1))]
    assert all(316243 % k for k in range(2,isqrt(316243)+1))
    primes.append(316243)
    x=F(35405)*F(84,79)**2
    P=x,73*x*F(12331,1106)
    Q=None
    for i in range(1,9):
        Q=add(Q,P,73*7093,6570**2*97)
        for j,(z,L,M) in enumerate(options(97,*Q)):
            choices=[(s,r) for s in (1,-1) for r in CLASSES]
            for p in primes:
                choices=[(s,r) for s,r in choices if local(p,s*L,M,r)]
                if not choices:break
            assert not choices
            print(f"97 center {i}P, choice {j}: last excluding prime {p}")
