"""Independent finite certificate for simultaneous splits of the three quartics."""
from fractions import Fraction
from math import gcd, isqrt, lcm

PRIMES = [11,17,23,53,107,179,233,271,487,647,751,787,797,1879,2309,
          2677,2791,3593,3923,5783,6269,8111]

def sign_masks(b,p,roots):
    common = {False, True}
    for i,d in [(-6,73),(0,193),(6,73)]:
        root = roots.get(((b+i)**2-d)%p)
        if root is None: return False
        signs = {((b+i+s)%p in roots) for s in {root,-root}}
        common &= signs
    return bool(common)

def check(p,previous):
    assert p > 3 and p not in (37,73,193) and all(p%i for i in range(2,isqrt(p)+1))
    roots = {i*i%p:i for i in range(p)}
    allowed_b2 = {b*b%p for b in range(p) if sign_masks(b,p,roots)}
    shift = 55*pow(3,-1,p)%p
    aa = (81-3*shift**2)%p
    bb = (2*shift**3-81*shift)%p
    # Short Weierstrass coordinates, z = x + 55/3.
    qx = (144*pow(25,-1,p)+shift)%p
    qy = 6228*pow(125,-1,p)%p
    assert (qy*qy-qx**3-aa*qx-bb)%p==0
    jj = 1
    z,y = qx,qy
    survivors=[0] # infinity
    while True:
        assert (y*y-z**3-aa*z-bb)%p==0 and jj<=2*p+2
        x=(z-shift)%p
        if x in (0,9):
            survivors.append(jj)
        else:
            b2 = (x+9)**2*(x*x+55*x+81)*pow(x*(x-9)**2,-1,p)%p
            if b2 in allowed_b2: survivors.append(jj)
        jj+=1
        if z==qx:
            if (y+qy)%p==0: break
            slope = (3*z*z+aa)*pow(2*y,-1,p)%p
        else:
            slope = (qy-y)*pow(qx-z,-1,p)%p
        zz=(slope*slope-z-qx)%p
        y=(slope*(z-zz)-y)%p
        z=zz
    period=jj
    d=gcd(previous,period)
    extra=gcd(period,*(r for r in survivors if r%d==0))
    return period,lcm(previous,extra)

if __name__=='__main__':
    divisor=1
    for p in PRIMES:
        order,larger=check(p,divisor)
        assert larger>divisor
        print(p,order,larger)
        divisor=larger
    assert divisor==2165174569958400
    x=Fraction(-3)
    for i in range(4):
        x=(x*x-81)**2/(4*x*(x*x+55*x+81))
    H=max(abs(x.numerator),x.denominator)
    assert 10**122 < H < 10**123
    print('H(x(8Q)) =',H)
    print('n^2 lower bound =', divisor**2)
