"""Optimize the limiting second carry over all compatible integer classes."""
from functools import cache
from math import gcd, isqrt

MOD = 840
OLD = (1, -1, 29, -29, 41, -41)
UNITS = tuple(t for t in range(MOD) if gcd(t, MOD) == 1)
INVERSES = tuple(pow(t,-1,MOD) for t in UNITS)

def fundamental_discriminant(n):
    sign = 1 if n>0 else -1
    d, part = 2, abs(n)
    while d*d<=part:
        while part%(d*d)==0:
            part //= d*d
        d += 1
    part *= sign
    return part if part%4==1 else 4*part

def jacobi(a,n):
    assert n%2 and n>=1
    a %= n
    value=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5): value=-value
        a,n=n,a
        if a%4==n%4==3: value=-value
        a %= n
    return value if n==1 else 0

@cache
def failures(f, sign, disc):
    # sign is the sign of the perturbation at the second digit.
    out=[]
    for unit, inv in zip(UNITS,INVERSES):
        r=(f*inv)**2 % MOD
        carries = (MOD//2 < r or (r==MOD//2 and sign>0) or (r==0 and sign<0))
        if not carries and (MOD % abs(disc) or jacobi(disc,unit)==1):
            out.append(unit)
    return frozenset(out)

def best(s,D):
    splits=[]
    for c in OLD:
        n=s*s+D-2*s*c
        if n>=0 and isqrt(n)**2==n: splits.append(c)
    best_score=None
    best_rows=[]
    total=0
    for a in range(2*s*MOD):
        m,r=divmod(a*a-s*s-D,2*s)
        if r or (m*m-1)%MOD: continue
        total+=1
        bad=[failures((m+c)%MOD, -1 if c>0 else 1,
                      fundamental_discriminant(s*s+D-2*s*c)) for c in OLD if c not in splits]
        bad += [failures((m+s+t*a)%MOD,-t,fundamental_discriminant(D)) for t in (1,-1)]
        score=sum(len(b) for b in bad),sum(bool(b) for b in bad)
        if best_score is None or score<best_score:
            best_score,best_rows=score,[]
        if score==best_score:
            best_rows.append((a,m%MOD,tuple(map(len,bad))))
    return splits,total,best_score,best_rows

if __name__=="__main__":
    for s,D in ((38,-839),(172,-839),(30,2521),(52,2521),(108,2521)):
        splits,total,score,rows=best(s,D)
        print(s,D,splits,total,score,len(rows),rows[:2], flush=True)
