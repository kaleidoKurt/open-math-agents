"""Compare the finite certificate to direct Legendre tests and residue enumeration."""
from pathlib import Path
import runpy

f=runpy.run_path(str(Path(__file__).with_name("top_short.py")))


def fact(n,p):
    return sum(n//q for q in powers(p,n))


def powers(p,n):
    m=p
    while m<=n:
        yield m
        m*=p


def kappa(n,p):
    return fact(2*n,p)-2*fact(n,p)


def valuation(n,p):
    assert n>0
    count=0
    while n%p==0:
        n//=p
        count+=1
    return count


def brute_types(L,M,p,k):
    q=p**k
    out={}
    for r in range(q):
        branches={}
        for j in range(L):
            x=(r-j)%q
            if x==0 or x%p!=0:
                continue
            e=valuation(x,p)
            order=e-kappa(x,p)
            if p**e>2*j-1 or order<=0:
                continue
            g=1+fact(j,p)+fact(M-1-j,p)
            z=p**min(g,k)
            if all((2*(r-j+s)-1)%z for s in range(1,j+1)):
                continue
            side=r<j
            branches[side]=max(branches.get(side,0),order)
        if branches:
            out[r]=tuple(sorted(branches.values()))
    return out


if __name__=="__main__":
    cases=0
    for L,M in ((7,18),(19,50)):
        for p in f["odd_primes"](L):
            k=f["digits_log"](2*L-3,p)+1
            assert brute_types(L,M,p,k)==f["low_types"](L,M,p,k)
            candidates=f["bounds"](L,M,p,55)
            for v in range(0,k+3):
                d=p**v
                for a in (M,137,1000,(p**(k+2)+1)//2+5):
                    hits=0
                    for t in range(55):
                        n=a+t*d
                        if fact(n,p)-fact(n-M,p)>kappa(n,p):
                            continue
                        if any(kappa(n-j,p)<valuation(n-j,p) for j in range(L)):
                            hits+=1
                    assert hits<=candidates[min(v,len(candidates)-1)]
                    cases+=1
    print("All low-residue profiles matched; verified",cases,"direct local AP counts.")
