"""Replay the selected exclusions and primality certificates with Python stdlib."""
from math import gcd, isqrt
from pathlib import Path
import json
import sys


def add(p, q, a, n):
    if p is None: return q
    if q is None: return p
    x,y=p
    z,w=q
    if x==z:
        if (y+w)%n==0: return None
        assert y==w
        num,den=3*x*x+a,2*y
    else:
        num,den=w-y,z-x
    slope=num*pow(den,-1,n)%n  # Inversion certifies a unit at every divisor of n.
    u=(slope*slope-x-z)%n
    return u,(slope*(x-u)-y)%n


def multiply(point, k, a, n):
    result=None
    # Left-to-right double and add is independent of the search's multiplication.
    for bit in bin(k)[2:]:
        result=add(result,result,a,n)
        if bit=='1':result=add(result,point,a,n)
    return result


def prove(n, proofs, visited):
    if n in visited:return
    assert n>=2
    if n<10**6:
        assert all(n%i for i in range(2,isqrt(n)+1))
    else:
        tag,*entries=proofs[str(n)]
        if tag=='P':
            known=1
            seen=set()
            for q,e,b in entries[0]:
                assert 1<q<n and isinstance(e,int) and e>0 and q not in seen
                prove(q,proofs,visited);seen.add(q)
                assert pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
                known*=q**e
            assert (n-1)%known==0 and known**2>n
        else:
            assert tag=='E'
            a,b,x,y,m,q=entries
            assert 1<q<n and 0<m and m%q==0 and q>(isqrt(isqrt(n))+2)**2
            assert (y*y-x**3-a*x-b)%n==0 and gcd(n,6*(4*a**3+27*b*b))==1
            prove(q,proofs,visited)
            point=multiply((x,y),m//q,a,n)
            assert point is not None and multiply(point,q,a,n) is None
    visited.add(n)


def demands(n,p):
    rows=[]
    for j in range(19):
        m=n-j;e=0
        while m%p==0:
            e+=1;m//=p
        if e:rows.append((j,e))
    carry=0;supply=0;m=n
    while m:
        m,digit=divmod(m,p)
        carry=(2*digit+carry)//p
        supply+=carry
    return rows,sum(e for j,e in rows),supply


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('certificate.json').read_text())
    obstructions={int(r):p for r,p in data['obstructions'].items()}
    assert set(obstructions)==set(range(1,51)), 'certificate must cover every r from 1 through 50'
    w=[0,1]
    for _ in range(2,101):w.append(10*w[-1]-w[-2])
    proven=set()
    for r,p in sorted(obstructions.items()):
        # W_{2r}=2U_rW_r, hence the square row gives n=49W_{2r}²+2.
        n=49*w[2*r]**2+2
        prove(p,data['proofs'],proven)
        rows,demand,supply=demands(n,p)
        assert demand>supply,(r,p,demand,supply)
        if '--rows' in sys.argv:print(r,n,p,rows,demand,supply)
    missing=sorted(set(range(1,51))-set(obstructions))
    print('certified exclusions',len(obstructions),'of 50; open indices',missing)
    print('largest tested endpoint',49*w[100]**2+2)
    print('largest certified blocker',max(obstructions.values()))
