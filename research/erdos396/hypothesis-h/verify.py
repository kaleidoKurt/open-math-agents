"""Verify the prime and semiprime carry examples using only Python integers."""
from pathlib import Path
from math import gcd, isqrt, prod
import json

PROOFS=json.loads(Path(__file__).with_name('primes.json').read_text())
DONE=set()


def add(P,Q,a,n):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    u,v=Q
    if x==u:
        if (y+v)%n==0:return None
        assert v==y
        s=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        s=(v-y)*pow(u-x,-1,n)%n
    z=(s*s-x-u)%n
    return z,(s*(x-z)-y)%n


def mul(k,P,a,n):
    result=None
    for bit in bin(k)[2:]:
        result=add(result,result,a,n)
        if bit=='1': result=add(result,P,a,n)
    return result


def prove(n):
    if n in DONE:return
    assert n>=2
    if n<10**6:
        assert all(n%i for i in range(2,isqrt(n)+1))
    else:
        tag,*args=PROOFS[str(n)]
        if tag=='P':
            rows=args[0]
            assert len(rows)==len({q for q,e,b in rows})
            known=1
            for q,e,b in rows:
                assert 1<q<n and type(e) is int and e>0
                prove(q)
                assert pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
                known*=q**e
            assert (n-1)%known==0 and known**2>n
        else:
            assert tag=='E'
            a,b,x,y,m,q=args
            assert 1<q<n and m>0 and m%q==0 and q>(isqrt(isqrt(n))+2)**2
            assert gcd(n,6*(4*a**3+27*b*b))==1 and (y*y-x**3-a*x-b)%n==0
            prove(q)
            P=mul(m//q,(x,y),a,n)
            assert P is not None and mul(q,P,a,n) is None
    DONE.add(n)


def divmonic(f,g):
    r=list(f); q=[0]*max(0,len(f)-len(g)+1)
    assert g[-1]==1
    for j in range(len(q)-1,-1,-1):
        q[j]=r[j+len(g)-1]
        for i,c in enumerate(g):
            r[j+i]-=q[j]*c
    return q,r[:len(g)-1]


def cyclotomics(limit):
    polys={}
    for n in range(1,limit+1):
        phi=[-1]+[0]*(n-1)+[1]
        for d in range(1,n):
            if n%d==0:
                phi,r=divmonic(phi,polys[d]);assert not any(r)
        polys[n]=phi
    return polys


def marks(n,p):
    power=p;flags=[]
    while power<=2*n:
        flags.append(int(2*(n%power)>=power))
        power*=p
    return flags


if __name__=='__main__':
    phis=cyclotomics(210)
    H=phis[210]
    H2=[0]*(2*len(H)-1)
    for i,v in enumerate(H):
        for j,w in enumerate(H):
            H2[i+j]+=v*w
    Q,R=divmonic([1]+[0]*104+[1],H2)
    assert Q==[2,3,2,-1,-4,-4,-2,1,2,1]
    def ev(f,t):return sum(v*t**i for i,v in enumerate(f))
    p=12137099588195811990457939447127785109605610509438872341015390625601
    primes={1:[2,13],3:[601],5:[41,9161],7:[234750601],15:[2281,69566521],
            21:[2521,24587411156281],35:[281,13148832195720299503896018648521],105:[p]}
    t=25;ell=234750601
    s,rem=divmod(t**105+1,ell)
    assert rem==0 and ell%420==1 and ev(Q,t)%ell==175330579
    for h,ps in primes.items():
        assert prod(ps)==ev(phis[2*h],t)
        for q in ps:prove(q)
    all_primes=[q for ps in primes.values() for q in ps if q!=ell]
    assert len(all_primes)==len(set(all_primes)) and prod(all_primes)==s
    assert all(sum(marks(s,q))>=1 and sum(marks(s-1,q))>=2 for q in all_primes)
    assert marks(s,p)==[0,1] and marks(s-1,p)==[1,1]
    assert 2*((t**105+1)%(p*p))<p*p
    t=18;ell=4179001;q=47251;p=35913922125899877885047899653036238637165472882833270401
    for n in [ell,p,q]:prove(n)
    s,rem=divmod(t**105+1,ell)
    assert rem==0 and ell%420==1 and ev(phis[70],t)%ell==0
    assert p*q==ev(H,t) and gcd(ell,p*q)==1
    assert ev(Q,t)%ell==4177933 and 2*(ev(Q,t)%ell)>ell
    assert s%p==0 and marks(s,p)==[0,0] and marks(s-1,p)==[1,0]
    print("t=25: prime Φ210 factor; every prime of s passes both the self and square conditions.")
    print("t=18: semiprime Φ210 factor; the larger prime fails despite the quotient phase 4177933/4179001.")
