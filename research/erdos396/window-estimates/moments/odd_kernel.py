"""Exact symbolic verification of the Charlier lower certificate through a chosen degree."""
from fractions import Fraction as F
from math import comb,factorial
from functools import cache
import sys

@cache
def product_terms(a,b):
    return [(a+b-s,comb(a,s)*comb(b,s)*factorial(s)) for s in range(min(a,b)+1)]

def verify(m,mu):
    # P = sum (-1)^j C_j/j!, expressed in the (z)_a basis.
    P=[sum(F((-1)**j*comb(j,a)*(-mu)**(j-a),factorial(j)) for j in range(a,m+1))
       for a in range(m+1)]
    S=sum(F(mu**j,factorial(j)) for j in range(m+1))
    assert P[0]==S
    Q=[F(0)]*(2*m+1)
    for a,ca in enumerate(P):
        for b,cb in enumerate(P):
            for d,w in product_terms(a,b): Q[d]+=ca*cb*w
    # The two expectations below are polynomial identities in mu of degrees
    # at most 2m and 2m+1; (z)_d*z = (z)_(d+1)+d*(z)_d.
    assert sum(v*mu**d for d,v in enumerate(Q))==S
    assert sum(v*(mu**(d+1)+d*mu**d) for d,v in enumerate(Q))==F(mu**(m+1),factorial(m))

if __name__=='__main__':
    top=int(sys.argv[1]) if len(sys.argv)>1 else 10
    for m in range(top+1):
        for mu in range(2*m+2):verify(m,mu)
    print('Exact polynomial interpolation and integer factorial moments verify both bounds through m =',top)
