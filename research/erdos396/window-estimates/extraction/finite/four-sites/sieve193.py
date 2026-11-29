"""Test the 193 simultaneous quadratic split on the rank-one outside curve."""
from functools import reduce
from fractions import Fraction
from math import gcd, isqrt, lcm
import sys


def primes(limit):
    keep = bytearray([1]) * (limit + 1)
    keep[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if keep[q]:
            keep[q*q::q] = bytes((limit - q*q)//q + 1)
    return [p for p, allowed in enumerate(keep) if allowed and p > 3 and p not in (37,73,193)]


def add(A, B, p):
    if A is None:
        return B
    if B is None:
        return A
    x,y = A
    u,v = B
    if x == u and (y+v)%p == 0:
        return None
    if x == u:
        slope = (3*x*x + 110*x + 81) * pow(2*y,-1,p) % p
    else:
        slope = (v-y) * pow(u-x,-1,p) % p
    new = (slope*slope-55-x-u)%p
    return new,(slope*(x-new)-y)%p


def residues(p):
    # The nonzero R_i solving R_i+d_i/R_i=2(B+i) must share a squareclass.
    squares = {v*v%p for v in range(1,p)}
    bits = {73:[0]*p, 193:[0]*p}
    for v in range(1,p):
        inverse = pow(v,-1,p)
        for d,row in bits.items():
            row[(v+d*inverse)%p] |= 1 if v in squares else 2
    outer,center = bits[73],bits[193]
    allowed = {b for b in range(p) if outer[(2*b-12)%p] & center[2*b%p] & outer[(2*b+12)%p]}
    P = (-3%p,15%p)
    Q = add(P,P,p)
    n,X = 0,None
    surviving = []
    while True:
        if X is None or X[0] in (0,9%p):
            surviving.append(n)
        else:
            x,y = X
            b = (x+9)*y*pow(x*(x-9),-1,p)%p
            if b in allowed:
                surviving.append(n)
        X = add(X,Q,p)
        n += 1
        if X is None:
            return n,surviving


certificate = [11,17,23,53,107,179,233,271,487,647,751,787,797,1879,2309,2677,
               2791,3593,3923,5783,6269,8111]


def certify(prime_list):
    rows = [(p,*residues(p)) for p in prime_list]
    divisor = 1
    changed = True
    while changed:
        before = divisor
        for p,period,res in rows:
            common = gcd(divisor,period)
            extra = reduce(gcd,(n for n in res if n%common == 0),period)
            new = lcm(divisor,extra)
            if new != divisor:
                print(p, period, divisor, new, flush=True)
                divisor = new
        changed = divisor != before
    return divisor


if __name__ == '__main__':
    prime_list = primes(int(sys.argv[1])) if len(sys.argv)>1 else certificate
    assert all(p in primes(max(prime_list)) for p in prime_list)
    bound = certify(prime_list)
    if len(sys.argv) == 1:
        assert bound == 2165174569958400
        assert bound**2 - 12 > 10**30
        x = Fraction(144,25)
        for _ in range(3):
            x = (x*x-81)**2 / (4*x*(x*x+55*x+81))
        assert max(abs(x.numerator),x.denominator) > 10**122
    print("Divisor required of the coefficient of 2P:",bound)
