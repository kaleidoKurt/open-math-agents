"""Independent standard-library replay of the CRT classes, prime proofs and carry tests."""
import csv
import json
from math import gcd, isqrt, prod
from pathlib import Path
from sample193 import PERIOD, CLASSES, roots, sample, make, H

HERE = Path(__file__).resolve().parent


def point_sum(P, Q, a, n):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u:
        if (y+v)%n==0: return None
        assert y==v
        s=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        s=(v-y)*pow(u-x,-1,n)%n
    z=(s*s-x-u)%n
    return z,(s*(x-z)-y)%n


def multiply(k,P,a,n):
    ret=None
    for bit in bin(k)[2:]:
        ret=point_sum(ret,ret,a,n)
        if bit=='1': ret=point_sum(ret,P,a,n)
    return ret


def prove(n,cert,seen):
    if n in seen: return
    assert n>=2
    if n<10**6:
        assert all(n%i for i in range(2,isqrt(n)+1))
    else:
        tag,*params=cert[str(n)]
        if tag=='P':
            rows=params[0]
            assert len(rows)==len({q for q,_,_ in rows})
            known=1
            for q,e,b in rows:
                assert 1<q<n and type(e) is int and e>0
                prove(q,cert,seen)
                assert pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
                known*=q**e
            assert (n-1)%known==0 and known*known>n
        else:
            assert tag=='E'
            a,b,x,y,m,q=params
            assert gcd(n,6*(4*a**3+27*b*b))==1 and (y*y-x**3-a*x-b)%n==0
            assert 1<q<n and m>0 and m%q==0 and q>(isqrt(isqrt(n))+2)**2
            prove(q,cert,seen)
            P=multiply(m//q,(x,y),a,n)
            assert P is not None and multiply(q,P,a,n) is None
    seen.add(n)


def fact_val(n,p):
    e=0
    while n:
        n//=p
        e+=n
    return e


def central(n,p):
    return fact_val(2*n,p)-2*fact_val(n,p)


def certified_sample():
    rows=[set(roots(r)) for r in CLASSES]
    union=set.union(*rows)
    assert [len(s) for s in rows]==[256,0,256,0] and len(union)==512
    for s,period in [(rows[0],PERIOD//2),(rows[2],PERIOD//2),(union,PERIOD//4)]:
        assert {(v+period)%PERIOD for v in s}==s
        for p in (2,3,5,7,73,79,449):
            assert {(v+period//p)%PERIOD for v in s}!=s
    vs=sample()
    assert len(vs)==256 and len({min(v%(PERIOD//4),(-v)%(PERIOD//4)) for v in vs})==64
    table=list(csv.DictReader((HERE/'representatives193.csv').read_text().splitlines()))
    assert [(int(t['rank']),int(t['v']),int(t['reflected_v']),int(t['T_mod_51840']))
            for t in table]==[(k,v,PERIOD-v,make(v)[0]%51840) for k,v in enumerate(vs,1)]
    return vs


def four_sites(v,data):
    _,_,_,n=make(v)
    rows=[{int(p):e for p,e in row.items()} for row in data['rows'][str(v)]]
    ps=set.union(*(set(r) for r in rows))
    seen=set()
    for p in ps:
        prove(p,data['proofs'],seen)
    for j,row in enumerate(rows):
        assert all(type(e) is int and e>0 for e in row.values())
        assert prod(p**e for p,e in row.items())==n+j
    self_bad=[sorted(p for p,e in r.items() if central(n+j,p)<e) for j,r in enumerate(rows)]
    bad=[]
    for target,exponent in ((n+3,1),(n-1,2)):
        bad.append(sorted(p for p in ps if central(target,p)<exponent*sum(r.get(p,0) for r in rows)))
    return self_bad,bad,len(ps)


if __name__=='__main__':
    vs=certified_sample()
    data=json.loads((HERE/'sample193-cert.json').read_text())
    bad1=643170232470286579
    bad2=1846793556196595089
    assert four_sites(vs[0],data)==([[],[],[bad2],[bad1]],[[bad1,bad2],[bad1,bad2]],47)
    assert four_sites(vs[1],data)==([[],[],[],[]],[[],[]],53)
    data=json.loads((HERE/'residual193-cert.json').read_text())
    assert data['v']==vs[44]
    _,a,m,n=make(vs[44])
    p=data['p']
    prove(p,data['proofs'],set())
    assert (m+1)%p==0 and (n+3)%p==0 and (n+3)%(p*p)!=0
    assert p**4<=2*(n+3)<p**5 and central(n+3,p)==0 and vs[44]<p<a//1000
    v=data['split_defect']['v']
    p=data['split_defect']['p']
    assert v==vs[3]
    _,_,m,n=make(v)
    prove(p,data['proofs'],set())
    assert (n+1)%p==0 and (n+1)%(p*p)!=0 and (m-7)%p==0 and H(v)%p==0
    assert p**4<=2*(n+1)<p**5 and central(n+1,p)==0
    data=json.loads((HERE/'border193-cert.json').read_text())
    assert data['v']==vs[1]
    _,_,_,n=make(vs[1])
    for j in [-1,4]:
        p=data['primes'][str(j)]
        prove(p,data['proofs'],set())
        assert (n+j)%p==0 and p*p>2*(n+4)
        assert central(n+j,p)==0
        desc,sq=(n+3,n-2) if j==-1 else (n+4,n-1)
        assert central(desc,p)==0 and central(sq,p)==1
    print("512 CRT roots, 256 sign pairs, 64 pairs modulo the minimal union period.")
    print("First representative: two exact deficits. Second: four self checks, descending and squared pass; both borders fail.")
    print("Representative 45: certified deficient prime in m+1, with four zero carry marks.")
    print("Representative 4: certified deficient prime in the new factor H(v) of m-7, with four zero carry marks.")
