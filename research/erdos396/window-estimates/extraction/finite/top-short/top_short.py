"""Count finite necessary residue and Kummer conditions on arbitrary-step APs."""
from collections import Counter, defaultdict
from functools import cache
from math import isqrt
def digits_log(n,p):
    m=0
    while n>=p:
        m+=1
        n//=p
    return m


def val(n,p):
    assert n>0
    e=0
    while n%p==0:
        e+=1
        n//=p
    return e


def carries(n,p):
    c=k=0
    while n:
        c=int(2*(n%p)+c>=p)
        k+=c
        n//=p
    return k





@cache
def digit_bound(p,H,cin,need):
    """A unit-step AP of H upper words, allowing arbitrary coupled higher digits."""
    if need<=0 or H==0:
        return 0
    if H==1:
        return 1
    h,r=divmod(H,p)
    low=(p+1)//2-cin
    first=digit_bound(p,h,0,need)
    second=digit_bound(p,h,1,need-1)
    total=low*first+(p-low)*second
    gains=sorted(((digit_bound(p,h+1,0,need)-first,low),
                  (digit_bound(p,h+1,1,need-1)-second,p-low)),reverse=True)
    for add,count in gains:
        take=min(r,count)
        total+=add*take
        r-=take
    return total


def factorial_order(n,p):
    total=0
    while n:
        n//=p
        total+=n
    return total


@cache
def low_types(L,M,p,k):
    q=p**k
    assert q>2*L-3
    types=defaultdict(list)
    for j in range((p+1)//2,L):
        gain=1+factorial_order(j,p)+factorial_order(M-1-j,p)
        mod=p**min(k,gain)
        inv2=(mod+1)//2
        for s in range((p+1)//2,j+1,p):
            first=(inv2+j-s)%mod
            for r in range(first,q,mod):
                low=(r-j)%q
                if not low or low%p:
                    continue
                e=val(low,p)
                if p**e>2*j-1:
                    continue
                rem=e-carries(low,p)
                if rem>0:
                    types[r].append((int(r<j),rem))
    return {r:tuple(sorted(max(y for h,y in vals if h==which) for which in {h for h,_ in vals}))
            for r,vals in types.items()}


@cache
def profiles(L,M,p,k,v):
    grouped=defaultdict(Counter)
    for r,typ in low_types(L,M,p,k).items():
        grouped[r%p**v][typ]+=1
    return set(tuple(sorted(c.items())) for c in grouped.values())


def price(p,H,typ):
    if H<=0:
        return 0
    return min(H,sum(digit_bound(p,H,0,t) for t in typ))


def class_cost(L,M,p,k,v,H):
    period=p**(k-v)
    full,tail=divmod(H,period)
    worst=0
    for prof in profiles(L,M,p,k,v):
        score=sum(price(p,full,typ)*count for typ,count in prof)
        increments=sorted(((price(p,full+1,typ)-price(p,full,typ),count) for typ,count in prof),reverse=True)
        spare=tail
        for inc,count in increments:
            take=min(spare,count)
            score+=take*inc
            spare-=take
        worst=max(worst,score)
    return worst


def bounds(L,M,p,H,max_mod=40000):
    first=digits_log(2*L-3,p)+1
    last=max(first,digits_log(max_mod,p))
    result=[]
    for v in range(last+1):
        score=min(class_cost(L,M,p,k,min(v,k),H) for k in range(first,last+1))
        result.append(score)
    return result


def test(L,M,H,detail=False):
    rows=[]
    for p in range(3,2*L-2,2):
        if all(p%d for d in range(2,isqrt(p)+1)):
            by_v=bounds(L,M,p,H)
            rows.append((p,by_v[0],max(by_v[1:]),max(by_v)))
    if detail:
        for row in rows:
            print(*row)
    return sum(r[-1] for r in rows)



def odd_primes(L):
    return [p for p in range(3,2*L-2,2)
            if all(p%d for d in range(2,isqrt(p)+1))]


def exception_bound(L,M,H,dividing_primes=None):
    rows=[bounds(L,M,p,H) for p in odd_primes(L)]
    extra=sorted((max(row)-row[0] for row in rows),reverse=True)
    if dividing_primes is not None:
        extra=extra[:dividing_primes]
    return sum(row[0] for row in rows)+sum(extra)


def checked_lengths():
    assert 4**3*5**2*11**24 < 15**24
    for L,M,table in ((7,18,[14,31,90,225,482]),
                      (19,50,[107,224,1167,3620,214095])):
        for p in [2]+odd_primes(L):
            for j in range(L):
                assert factorial_order(2*j,p)-2*factorial_order(j,p) <= (
                    factorial_order(j,p)+factorial_order(M-1-j,p))
        for r,H in zip((0,1,2,3,None),table):
            exc=exception_bound(L,M,H,r)
            assert exc<H
            print(f"L={L}, M={M}, divisors of step={r}, H={H}, exceptions at most {exc}")
        print("p | bound when p does not divide step | bound when p divides step | unrestricted")
        test(L,M,table[-1],True)


if __name__=="__main__":
    checked_lengths()
