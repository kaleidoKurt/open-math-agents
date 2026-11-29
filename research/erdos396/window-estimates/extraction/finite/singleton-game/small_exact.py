"""Independent small-budget branch, using the integer binomial itself."""
from functools import cache
from math import comb,isqrt

H=52
primes=[p for p in range(3,2*H+4,2) if all(p%k for k in range(2,isqrt(p)+1))]
patterns={}


def vp(n,p):
    a=0
    while n%p==0:
        n//=p
        a+=1
    return a


def bad(b,p):
    return vp(comb(2*b,b),p)<vp(2*b+1,p)


for p in primes:
    starts=set()
    for h in range(H+2):
        sites=[h+1+b for b in range(H+2-h) if bad(b,p)]
        mask=sum(1<<t for t in range(H) if any(t<=s<=t+2 for s in sites))
        if mask:
            starts.add(mask)
    patterns[p]=starts


@cache
def search(left,available,covered):
    first=next(t for t in range(H) if not covered>>t&1)
    if not left:
        return first
    answer=first
    for p in available:
        for mask in patterns[p]:
            if mask>>first&1:
                answer=max(answer,search(left-1,tuple(q for q in available if q!=p),covered|mask))
    return answer


if __name__=="__main__":
    result=[search(r,tuple(primes),0) for r in range(1,5)]
    assert result==[6,16,33,47]
    for p in primes:
        if p<7:
            continue
        for b in range(350):
            for i in (1,2,3):
                if b>=i and (2*(b-i)+1)%p==0:
                    e=vp(2*(b-i)+1,p)
                    assert vp(comb(2*b,b),p)==vp(comb(2*(b-i),b-i),p)+e
    print("First guaranteed starts",result)
