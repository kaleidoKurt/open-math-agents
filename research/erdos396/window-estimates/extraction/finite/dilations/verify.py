"""Exact arithmetic for the 19-term dilation counterexample."""
from math import comb, factorial, isqrt, prod


def factor(n):
    factors={}
    d=2
    while d*d<=n:
        while n%d==0:
            factors[d]=factors.get(d,0)+1
            n//=d
        d+=1
    if n>1:factors[n]=1
    return factors


def carry(n,p):
    q=p
    k=0
    while q<=2*n:
        k+=(2*(n%q)>=q)
        q*=p
    return k


if __name__=='__main__':
    c,p,q=111,1000003,1099051
    for v in (p,q):
        assert all(v%b for b in range(2,isqrt(v)+1))
    d=c*p*q
    assert d==121995026983983
    for s in range(46,65):
        n=s*d
        f=factor(s*c)
        assert p not in f and q not in f and p!=q
        f[p]=f[q]=1
        assert prod(z**e for z,e in f.items())==n
        assert all(carry(n,z)>=e for z,e in f.items())
        assert 2*(s*c*q%p)>=p and 2*(s*c*p%q)>=q
        assert comb(2*s,s)%s!=0
    print('all 19 source sites pass; all 19 normalized sites fail')
    assert all(comb(2*s,s)%s for s in (3,4,5))
    assert all(comb(2*s,s)%s==0 for s in (66,88,110))
    assert factor(factorial(19))[2]==16
    assert all((2**16+j).bit_count()<16 for j in range(2**15-1))
    print('32767 normalized endpoints all fail ordinary width 19 at prime 2')
