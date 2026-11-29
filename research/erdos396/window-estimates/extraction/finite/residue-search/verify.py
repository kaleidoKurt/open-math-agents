"""Independent standard-library replay, with exact primality proofs and Legendre valuations."""
from collections import Counter
from gzip import open as gzopen
from math import gcd, isqrt, prod
from pathlib import Path

from sys import argv

HERE = Path(argv[1]).resolve() if len(argv)>1 else Path(__file__).resolve().parent
LIMIT = 2**63
SMALL = 10**6


def expected_sets():
    # Rebuild the independent CRT choices by choosing which prime powers
    # divide n, then solving the two divisibility constraints in one step.
    periods = (3**4,5**3,7**2,11**2,13**2,17**2,19**2,23,29,31)
    q = prod(periods)
    p = prod((3**3,5**2,7**2,11**2,13,17,19,23,29,31))
    assert p == 347471049150225 and q == 21885464030726921625 and q > LIMIT
    midpoint = [(p*t-1)//2 for t in range(1,(2*LIMIT-1)//p+1,2)]
    six = [p*t+6 for t in range(1,(LIMIT-7)//p+1)]
    residues=set()
    for mask in range(1<<len(periods)):
        u=prod(c for i,c in enumerate(periods) if mask & (1<<i))
        v=q//u
        n=u*((-pow(u,-1,v))%v)
        assert 0<=n<q and n*(n+1)%q==0
        residues.add(n)
    assert len(residues)==2**len(periods)
    mixed=sorted(n for n in residues if 19<=n<LIMIT)
    assert list(map(len,(midpoint,six,mixed))) == [26544,26544,428]
    assert len(set(midpoint+six+mixed)) == 53516
    return (("midpoint",midpoint),("six",six),("mixed",mixed))


def read_proofs():
    sieve=bytearray([1])*(SMALL+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(SMALL)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((SMALL-p*p)//p+1)
    proven=set()
    factorizations={}
    def certified(n):
        return 2<=n<=SMALL and bool(sieve[n]) or n in proven
    with gzopen(HERE/"proofs.txt.gz","rt") as f:
        for line in f:
            typ,*values=line.split()
            n,*rest=map(int,values)
            if typ=='p':
                a,*factors=rest
                assert n>SMALL and n not in proven
                assert prod(factors)==n-1 and all(certified(q) for q in factors)
                assert pow(a,n-1,n)==1
                assert all(gcd(pow(a,(n-1)//q,n)-1,n)==1 for q in set(factors))
                proven.add(n)
            else:
                assert typ=='f' and n not in factorizations
                assert prod(rest)==n and all(certified(q) for q in rest)
                factorizations[n]=tuple(rest)
    return certified,len(proven),factorizations


def legendre(n,p):
    total=0
    while n:
        n//=p
        total+=n
    return total


def kappa(n,p):
    return legendre(2*n,p)-2*legendre(n,p)


def replay():
    certified,cert_count,factors=read_proofs()
    distinct_bad=set()
    pos=0
    with gzopen(HERE/"obstructions.txt.gz","rt") as f:
        for name,group in expected_sets():
            histogram=Counter()
            best=-1
            for n in group:
                row,w,p=map(int,next(f).split())
                assert row==n and 0<=w<=19
                if w<19:
                    assert p>1 and certified(p) and (n-w)%p==0
                    demand=legendre(n,p)-legendre(n-w-1,p)
                    assert demand>kappa(n,p)
                    distinct_bad.add(p)
                else:
                    assert p==0
                needed=Counter(q for j in range(w) for q in factors[n-j])
                assert all(e<=kappa(n,q) for q,e in needed.items())
                pos+=w
                histogram[w]+=1
                if w>best: best=w; first=(n,p)
            print(name,sorted(histogram.items()),"first maximum",first)
        assert f.read()=='' 
    print("distinct deficient primes",len(distinct_bad),"Lucas proofs",cert_count,
          "successful factors",pos,"unique factored sites",len(factors))


if __name__=="__main__":
    replay()
