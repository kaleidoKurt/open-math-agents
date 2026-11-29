"""Construct the progression on which only the +1 factor needs a large-prime carry."""
from fractions import Fraction as Q
from math import gcd,isqrt
from carry16 import factors,t


def evaluate(coeffs, v, modulus):
    total=0
    for c in reversed(coeffs):
        c=Q(c)
        total=(total*v+c.numerator*pow(c.denominator,-1,modulus))%modulus
    return total


def crt(a, m, b, n):
    assert gcd(m,n)==1
    return a+m*((b-a)*pow(m,-1,n)%n),m*n


def simple_root(coeffs, used):
    deriv=[i*c for i,c in enumerate(coeffs) if i]
    for p in range(5,1000):
        if used%p==0 or any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        if any(Q(c).denominator%p==0 for c in coeffs):
            continue
        for u in range(p):
            if evaluate(coeffs,u,p)==0 and evaluate(deriv,u,p)!=0:
                return p,u,pow(evaluate(deriv,u,p),-1,p)
    raise AssertionError('Simple root absent from the finite search range')


v0=862402519
stride=3758541212160
a_lead=Q(73,180)*t[-1]**2
assert (193*v0*v0-1177191677)//72502724%51840==38629
assert stride==72502724*51840
rows=[]
for f in (f for f in factors if len(f)==5):
    c=f[-1]/a_lead
    p,u,inv=simple_root(f,stride)
    power=p
    while power<=12*c:
        correction=(-evaluate(f,u,power*p)//power * inv)%p
        u+=power*correction
        power*=p
        assert evaluate(f,u,power)==0
    rows.append((p,power,u))
    v0,stride=crt(v0,stride,u,power)
    assert 0<=v0<stride
assert len(rows)==14
for f,(p,power,u) in zip((f for f in factors if len(f)==5),rows):
    assert v0%power==u and evaluate(f,v0,power)==0
    assert f[-1]/power<a_lead/12
print('Parameter congruences (prime, fixed divisor, residue):',rows)
print('Combined positive residue:',v0)
print('Combined modulus:',stride)

# For w=(m+1)/p² and 6<w<sqrt(48), writing w=l/p with integral l
# gives w≥6+1/p. Then w²−2w/p²>36 since p≥5 and w<7.
assert 12*5+1>2*7 and 36<48<49
