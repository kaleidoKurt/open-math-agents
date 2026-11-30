"""Exhaust all integral classes of the 3G sextic. See RankOneSextics.md."""
from math import gcd, prod, lcm
from itertools import product
from functools import cache
from fractions import Fraction as F
from rank_one_sextics import L,W,BRANCHES,unit_powers,bad

H=147840
LOCAL=[(2,13,256),(3,7,27),(5,4,25),(7,1,7),(11,1,11)]
MOD=prod(t for p,e,t in LOCAL)


def pp_component(p):
    q=1
    while H%(q*p)==0:q*=p
    return q


def signature(x,mod):
    v=x*x-W
    if (v**3-2689*360**2*v)%mod:return None
    out=[]
    for i,g,h,A,B,C,E in BRANCHES:
        f=x*x+g*x+h
        out.append((f*f*(f+A*x+B)%mod,f**3%mod))
    return tuple(out)


@cache
def normalize(a,b,q):
    return min((a*t*t%q,b*t*t*t%q) for t in range(1,q+1) if gcd(t,q)==1)


def local_signatures(p,e,period):
    mod=p**e;q=pp_component(p)
    table=[signature(x,mod) for x in range(mod)]
    assert all(sig==table[r%period] for r,sig in enumerate(table))
    assert any(sig!=table[r%(period//p)] for r,sig in enumerate(table))
    # Replace raw local residues by residues of S/(L/H). Twisting by a
    # unit separately at each prime preserves the paired joint distribution.
    local_div=mod//q;unit=(L//H)//local_div;inv=pow(unit,-1,q)
    basis=(H//q)*pow(H//q,-1,q)%H
    residues=[]
    for r,sig in enumerate(table[:period]):
        if sig is None:continue
        phases=[]
        for a,b in sig:
            assert a%local_div==b%local_div==0
            u,v=normalize(a//local_div*inv%q,b//local_div*inv%q,q)
            phases.append((basis*u%H,basis*v%H))
        crt_r=r*(MOD//period)*pow(MOD//period,-1,period)%MOD
        residues.append((crt_r,phases))
    return residues


# Use integer proportions with common denominator phi(H) for exact ordering.
DEN=len(unit_powers(H)[0])
@cache
def frequencies(a,b,s,t,odd):
    factor=gcd(gcd(a,b),H);n=H//factor; a//=factor;b//=factor
    u2,u3=unit_powers(n);weight=DEN//len(u2)
    b2=bad(a*u2%n,n,s); b3=bad(b*u3%n,n,t)
    up=int((b2&b3).sum())*weight
    return (int(b2.sum())*weight if odd else up),up


def main():
    locals_=[local_signatures(*triple) for triple in LOCAL]
    best=[None]*4
    for point in product(*locals_):
        x=sum(entry[0] for entry in point)%MOD
        mid=[];up=[]
        for k,(_,g,h,A,B,C,E) in enumerate(BRANCHES):
            a=sum(entry[1][k][0] for entry in point)%H
            b=sum(entry[1][k][1] for entry in point)%H
            sign2=1 if (C or E)>0 else -1
            sign3=1 if (A or B or C or E)>0 else -1
            m,u=frequencies(a,b,sign2,sign3,A!=0)
            mid.append(m);up.append(u)
        keys=[(sum(mid),x),(sum(up),x),(sum(m!=0 for m in mid),sum(mid),x),(sum(u!=0 for u in up),sum(up),x)]
        for j,key in enumerate(keys):
            if best[j] is None or key<best[j][0]:best[j]=(key,mid,up)
    print('period',MOD,'admissible',prod(map(len,locals_)),'classes',list(map(len,locals_)))
    for key,m,u in best:
        print(key,'mid',F(sum(m),DEN),'upper',F(sum(u),DEN))
        print('m',*[str(F(z,DEN)) for z in m]);print('u',*[str(F(z,DEN)) for z in u])
    print('exact unit-orbits',frequencies.cache_info().currsize)

if __name__=='__main__':main()
