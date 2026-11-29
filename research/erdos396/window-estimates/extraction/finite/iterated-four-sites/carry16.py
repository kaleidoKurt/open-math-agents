"""Verify the polynomial degrees, carry levels and first moment with rational arithmetic."""
from fractions import Fraction as Q
from math import isqrt


def trim(poly):
    coeffs = list(poly)
    while coeffs and not coeffs[-1]:
        coeffs.pop()
    return coeffs


def add(p, q):
    return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                 for i in range(max(len(p),len(q)))])


def scale(p, c):
    return trim([c*x for x in p])


def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return trim(out)


def compose(p, q):
    out = []
    for a in reversed(p):
        out = add(mul(out,q),[a])
    return out


def remainder(p, q):
    r = trim(p)
    while len(r)>=len(q):
        e=len(r)-len(q)
        r=add(r,[0]*e+scale(q,-Q(r[-1],q[-1])))
    return r


def square(x):
    x=Q(x)
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator


def logarithm(ratio):
    z=(ratio-1)/(ratio+1)
    assert 0<=z<Q(1,16)
    lo=2*sum(z**i/i for i in range(1,16,2))
    return lo,lo+2*z**17/(17*(1-z**2))


# Polynomials are listed in increasing order of degree. The two last factors
# are checked by multiplication. All the others compose the previous pencil.
t=[Q(-1177191677,72502724),0,Q(193,72502724)]
b=[-7093,0,73]
linear_rows=[add(b,[-180*r]) for r in (-13,-11,-7,-5,5,7,11,13)]
outside=[[5813,-1314,73],[5813,1314,73],[-8027,-146,73],[-8027,146,73]]
q97=add(mul(b,b),[-97*180**2]);q193=add(mul(b,b),[-193*180**2])
old=linear_rows+outside+[q97]
factors=[]
for k,p in enumerate(old):
    f=compose(p,t)
    # The old factor is irreducible. A split under a quadratic substitution
    # has conjugate monic factors and therefore a square normalized constant.
    # The old degrees are even, so the substitution scale is a square here.
    assert not square(Q(f[0],f[-1])), k
    factors.append(f)
g=[-856293297149965113,1105557453055734,-249356557384,-123592182,37249]
gneg=[c*(-1)**i for i,c in enumerate(g)]
qprod=mul(g,gneg); qfull=compose(q193,t)
assert scale(qprod,Q(qfull[-1],qprod[-1]))==qfull
factors.extend([g,gneg])
assert sorted(len(f)-1 for f in factors)==[4]*14+[8]
basic=compose(add(mul(b,b),[-109*180**2]),t)
site=mul(basic,basic)
assert len(site)==17

for f in factors:
    deriv=site
    for j in range(2,17):
        deriv=trim([i*c for i,c in enumerate(deriv) if i])
        r=remainder(deriv,f)
        assert len(r)>=2, (j,f)
print('All 225 derivative remainders are nonconstant.')

left_loss=Q(0);right_loss=Q(0)
for h in range(16,70):
    weight=Q(15,2**(h-1))
    lnlo,lnhi=logarithm(Q(h+1,h))
    left_loss+=weight*lnlo
    right_loss+=weight*lnhi
right_loss+=Q(15,70*2**68)
assert 1-right_loss>Q(999947371023,10**12)
assert 1-left_loss<Q(999947371025,10**12)
print('Survivor first moment between',float(1-right_loss),'and',float(1-left_loss))
_,loss_top=logarithm(Q(1000,965))
assert 1-right_loss-28*loss_top>Q(2386,10**6)
print('At exponent 3.965 the joint lower proportion exceeds 0.002386.')
