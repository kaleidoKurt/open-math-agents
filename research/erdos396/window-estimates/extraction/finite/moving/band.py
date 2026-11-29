"""Exact upper bound on unaligned bad sites in a translated descending window."""
from collections import defaultdict
from fractions import Fraction
from math import isqrt


def primes(n):
    if n < 3:
        return []
    s = bytearray([1])*(n+1)
    if n >= 1:
        s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]:
            s[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(3,n+1) if s[p]]


def word_count(n,p,t):
    """0<=w<=n, p∤2w+1, and v_p(C(w))<t. Leading zeros are allowed."""
    states={(0,0,0):1} # carry-in, carries so far, comparison with bound (low digits)
    units=True
    half=(p-1)//2
    while n or units:
        n,digit=divmod(n,p)
        following=defaultdict(int)
        for (cin,count,compare),ways in states.items():
            threshold=(p-cin+1)//2
            cuts=sorted({0,p,digit,digit+1,threshold,half,half+1})
            for lo,hi in zip(cuts,cuts[1:]):
                if units and lo==half:
                    continue
                outgoing=int(lo>=threshold)
                if count+outgoing>=t:
                    continue
                cmp=compare if lo==digit else (-1 if lo<digit else 1)
                following[(outgoing,count+outgoing,cmp)] += (hi-lo)*ways
        states=following
        units=False
    return sum(v for (_,_,c),v in states.items() if c<=0)


def half_defects(m,p):
    """Number of b in [0,m) with kappa_p(b)<v_p(2b+1), including powers exactly."""
    count=0
    power=p
    t=1
    while power < 2*m:
        high=(m-1-(power-1)//2)//power
        count+=word_count(high,p,t)
        power*=p
        t+=1
    return count


def forced_anchor(m,h,p):
    # p**(h//p)>2*m without manufacturing a huge power.
    k=0
    v=2*m
    while v:
        v//=p
        k+=1
    return h//p>=k


def bound(m,a):
    # All primes in (a,2m−3] are assumed aligned to the optimal width-m depth.
    rows=[]
    for p in primes(a):
        assert forced_anchor(m,m,p)
        rows.append((p,half_defects(m,p)))
    return sum(c for _,c in rows)


def allowed_density(h,m):
    """Exact CRT density of refined forced-anchor avoidance, finite at every h>=m."""
    assert h>=m>=1
    result=Fraction(1)
    for p in primes(2*m-3):
        cylinders=[]
        for u in range(m-(p+1)//2):
            j=u+(p+1)//2
            d=1+j//p+(h-1-j)//p
            cylinders.append((p**d,u))
        kept=[]
        for q,u in sorted(cylinders):
            if not any((u-v)%r==0 for r,v in kept):
                kept.append((q,u))
        result*=1-sum((Fraction(1,q) for q,_ in kept),Fraction(0))
    return result


def constants():
    # For x=1/h, the alternating degree 5/6 log(1+x) polynomials
    # enclose the exact value. The geometric tail above h=30 uses log(1+1/h)<=1/h.
    lo=Fraction(0)
    hi=Fraction(0)
    for h in range(4,31):
        upper=sum((Fraction((-1)**(k+1),k*h**k) for k in range(1,6)),Fraction(0))
        lower=upper-Fraction(1,6*h**6)
        lo+=lower/2**(h-1)
        hi+=upper/2**(h-1)
    hi+=Fraction(1,31*2**29)
    assert Fraction(479,10000)>hi and Fraction(478,10000)<lo
    # a=.2545 gives T(4)+(1/4)log(4a)<T(4)+(4a-1)/4.
    assert hi+Fraction(9,2000)<Fraction(1,19)
    print("T(4) certified",float(lo),float(hi),"; exponent a=509/2000 succeeds")


def check_small():
    for p in (3,5,7,11,13):
        total=0
        for b in range(3000):
            n=2*b+1
            t=0
            while n%p==0:
                n//=p
                t+=1
            a,d=b,2*b
            k=0
            while d:
                d//=p
                a//=p
                k+=d-2*a
            total+=int(k<t)
            if b<40 or b%71==0:
                assert half_defects(b+1,p)==total


if __name__=='__main__':
    check_small()
    constants()
    for h,m in ((19,7),(19,19),(55,19),(57,19),(100,19)):
        f=allowed_density(h,m)
        print("H,M",h,m,"CRT fraction",f,"approximately",float(f))
    for m,a in ((10**5,10),(10**6,31),(10**8,100),(10**9,100),
                (10**10,100),(10**12,1000),(10**16,10000)):
        bad=bound(m,a)
        print(m,a,bad,'guaranteed run',m//(bad+1))
