"""Exact residues and carry-budget intervals on the six-linear Land pencil."""

from fractions import Fraction as F
from math import gcd, isqrt, lcm

from asymmetric_flanks import cost_bounds, log_bounds
from land_quartic import bad, prime, residues


S = 108
DISC = 2521
D = 2*S
Q = 840*D*D
B = -S*S-DISC
ROOTS = (89,-89,143,-143,73,-73)
A0 = 16273


def cumulative_frozen(a0, root):
    """Haar fractions missing consecutive frozen levels 2 through j."""
    delta = a0-root
    co = (0,4*root*(root*root+B),6*root*root+2*B,4*root,1)
    assert all(co[1:])
    data = []
    for j in (2,3,4):
        s = sum(co[k]*delta**k for k in range(j,5))
        g = gcd(s,Q)
        data.append((s//g % (Q//g), Q//g, j, co[j-1]<0))
    per = lcm(*(d for _,d,_,_ in data))
    counts = [0,0,0]
    units = 0
    for u in range(per):  # inverse prime; the projection of units is uniform
        if gcd(u,per)!=1:
            continue
        units += 1
        for k,(coeff,d,j,negative) in enumerate(data):
            z = (coeff*pow(u,j,d)) % d
            adverse = 0 < 2*z < d or (z==0 and not negative) or (2*z==d and negative)
            if not adverse:
                break
            counts[k] += 1
    return [F(x,units) for x in counts]


def linear_allowance(f):
    total = F(0)
    lim = 36
    bands = ((0,F(1,2)),(F(1,2),F(2,3)),(F(2,3),F(3,4)),(F(3,4),1))
    for h in range(4,lim+1):
        for j,(low,high) in enumerate(bands):
            left,right = max(low,F(4,h+1)),min(high,F(4,h))
            if left<right:
                total += f[j]*log_bounds(right/left)[1]/2**(h-1-j)
    return total + f[0]*F(1,(lim+1)*2**(lim-1))


def verify(a0,verbose=True):
    m,rem = divmod(a0*a0+B,D)
    assert rem == 0 and m*m%840==1
    for c,r in [(29,89),(-29,143),(41,73)]:
        assert S*S+DISC-D*c==r*r
        assert (a0-r)*(a0+r)==D*(m+c)
    fp,fm=m+S+a0,m+S-a0
    assert fp*fm==m*m-DISC
    assert all(isqrt(S*S+DISC-D*c)**2!=S*S+DISC-D*c for c in [1,-1,-41])
    high = [bad(m+c,c>0) for c in (1,-1,-41)] + [bad(fp,True),bad(fm,False)]
    if verbose:
        print('m modulo 840, high counts:',m%840,high)
        print('signed top residues:',[dict(sorted(residues(z).items())) for z in [m+1,m-1,m-41,fp,fm]])
    columns = [F(0)]*3
    for r in ROOTS:
        col = cumulative_frozen(a0,r)
        if verbose:
            print('linear root',r,*(str(x) for x in col))
        columns = [a+b for a,b in zip(columns,col)]
    lin = linear_allowance([F(6)]+columns)
    t4=cost_bounds(F(1,4))[1]
    t6=cost_bounds(F(1,6))[0]
    quad = 5*t4+3*(t4-t6)
    return high,lin,quad


if __name__ == '__main__':
    counts,linear,quadratic = verify(A0)
    assert counts == [0,32,0,0,32]
    assert S*S+DISC+D == 14401 and prime(14401) and prime(2521)
    assert gcd(14401*2521,840)==1
    assert linear < F(306479,10**6) and quadratic < F(357203,10**6)
    assert 1-linear-quadratic > F(336319,10**6)
    for beta,lower_millionths in [(F(3,8),22983),(F(396,1000),198)]:
        high = F(2,3)*log_bounds(1/(1-beta))[1]
        assert 1-linear-quadratic-high > F(lower_millionths,10**6)
    print('linear upper, quadratic upper, joint lower:',*(float(x) for x in [linear,quadratic,1-linear-quadratic]))
