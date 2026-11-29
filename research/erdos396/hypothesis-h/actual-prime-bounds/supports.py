"""Compute finite level menus by Taylor expansion about X^d=-1, keeping d small."""
from functools import cache
from math import comb
from pathlib import Path
import runpy

lib = runpy.run_path(str(Path(__file__).resolve().with_name("signs.py")))


@cache
def leading_data(d, k):
    H = lib["cyclo"](2*d)
    Hk = [1]
    for _ in range(k):
        Hk = lib["multiply"](Hk,H)
    reduced = []
    deg = -1
    for j in range(1,k):
        yj = [0]*(d*j+1)
        for l in range(j+1):
            yj[d*l] = comb(j,l)
        _,r = lib["divide"](yj,Hk)
        reduced.append(r)
        deg = max(deg, len(r)-1)
    lc = [0]+[(-1)**(j+1)*(r[deg] if deg<len(r) else 0)
              for j,r in enumerate(reduced,1)]
    parity = [0]+[sum(r)%2 for r in reduced]
    return deg,lc,parity


def evaluate(c,m):
    return sum(a*comb(m,j) for j,a in enumerate(c) if a and m>=j)


def sign_from(c,start):
    # f(start+x) in the integer-valued basis binom(x,j), by Vandermonde.
    b = [sum(c[i]*comb(start,i-j) for i in range(j,len(c)) if i-j<=start)
         for j in range(len(c))]
    if b[0]>0 and all(y>=0 for y in b):
        return 1
    if b[0]<0 and all(y<=0 for y in b):
        return -1
    return 0


if __name__ == "__main__":
    for d, ks, expected in [
        (3,[5],[9]), (5,[9],[35]), (11,[13],[129]), (15,[17],[135]),
        (33,[5],[99]), (55,[5,6],[199,239]), (165,[2],[159])
    ]:
        m0 = (165//d)**2
        levels = {}
        for k, e in zip(ks,expected,strict=True):
            deg, lc, par = leading_data(d,k)
            assert deg == e and e % 2
            assert k*(len(lib["cyclo"](2*d))-1)<=d*m0
            sg=sign_from(lc,m0)
            assert sg == (1 if (d,k)==(55,6) else -1)
            levels[k]=(sg,par)
            active = [j for j, value in enumerate(par) if value]
            if d == 55:
                assert active == [k-1]
                assert [(j, value) for j, value in enumerate(lc) if value] == [
                    (k-1, -1905 if k == 5 else 21470)]
            else:
                assert not active
            print(d,k,m0,e,sg,"parity indices",[j for j,x in enumerate(par) if x])
        for m in range(1,32,2):
            k=6 if d==55 and m%8>=5 else ks[0]
            sg,par=levels[k]
            assert bool(evaluate(par,m)%2)==(sg>0)
    # Exhaust the fatal t=1 minus row separately by ordinary monic division.
    H = lib["cyclo"](110)
    Hk=H
    for k,e,lead,qminus in [(2,55,3,0),(3,110,3,0),(4,159,68,122)]:
        Hk=lib["multiply"](Hk,H)
        q,r=lib["divide"]([1]+[0]*164+[1],Hk)
        assert len(r)-1==e and (-1)**(e+1)*r[-1]==lead
        assert -sum(a*(-1)**i for i,a in enumerate(q))==qminus
    assert 5*(len(H)-1)>165
