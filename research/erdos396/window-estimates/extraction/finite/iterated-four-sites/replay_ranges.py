"""Second computation of the degree-sixteen polynomial and CRT bounds."""
from fractions import Fraction as Q
from math import gcd
from sympy import Poly, factor_list, symbols

v=symbols('v')
T=(193*v*v-1177191677)/72502724
a=(73*T*T-7093)/180
m=(a*a-109)/12
N=(m*m-73)/24
S=Poly(N,v)
factors=[]
for i in range(4):
    rows=factor_list(S+i)[1]
    assert all(e==1 for f,e in rows)
    factors.extend(f.monic() for f,e in rows)
assert len(set(factors))==15
assert sorted(f.degree() for f in factors)==14*[4]+[8]
for f in factors:
    for j in range(1,16):
        assert S.diff((v,j)).rem(f).degree()>=1

# Check every fixed-divisor claim on the independently factored polynomials,
# accounting for their leading coefficients and the parameter denominator.
R=9526497030870002990572968722095254316829445410330159054222573135482442040233418216381761557040599
M=13867029656313379725822833355902115303486150037742396868789627119802184798184994862096386878353920
assert R%3758541212160==862402519 and M%3758541212160==0
rows=[(13,2197),(31,29791),(47,2209),(17,4913),(11,14641),(23,12167),
      (89,7921),(29,24389),(19,6859),(37,50653),(41,68921),(61,3721),
      (43,929293739471222707),(67,1822837804551761449)]
primes={p for p,q in rows}
# The source's first twelve factors have leading coefficient that of 180a;
# each primitive 193 factor has leading coefficient 37249.
lc=Poly(a,v).LC()
for f in [f for f in factors if f.degree()==4]:
    hits=[]
    for p,q in rows:
        if M%q or any(gcd(int(c.q),p)>1 for c in f.all_coeffs()): continue
        value=f.eval(R)
        if int(value.p)%q==0:
            hits.append((p,q))
    assert len(hits)==1
    p,q=hits[0]
    scale=37249 if p in [43,67] else 180*lc
    assert scale*12 < q*lc
    primes.remove(p)
assert not primes
# Lower bound log(1+x) uses the odd atanh expansion with a rational tail.
def log_bounds(a,b):
    z=Q(a-b,a+b)
    partial=sum((2*z**(2*k+1)/(2*k+1) for k in range(11)),Q(0))
    return partial,partial+2*z**23/(23*(1-z*z))
loss=sum((Q(15,2**(h-1))*log_bounds(h+1,h)[1] for h in range(16,95)),Q(0))
loss+=Q(15,95*2**93)
lower=1-loss
assert lower>Q(999947371023,10**12)
assert lower-28*log_bounds(1000,965)[1]>Q(2386,10**6)
print('15 distinct irreducible factors, 225 nonconstant remainders, 14 exact fixed divisors.')
print('Lower bounds:',float(lower),float(lower-28*log_bounds(1000,965)[1]))
