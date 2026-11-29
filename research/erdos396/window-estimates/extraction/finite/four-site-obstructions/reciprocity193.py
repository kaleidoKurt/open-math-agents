"""Check a direct Hilbert-reciprocity obstruction on three quartic covers.

Every local projective point is covered by the first unit-coordinate chart.
Enumerate all solutions in those charts modulo the indicated power of 2.
"""
from collections import Counter,defaultdict
from itertools import product


def add(z,w): return (z[0]+w[0],z[1]+w[1])
def neg(z): return (-z[0],-z[1])
def mul(z,w): return (z[0]*w[0]-6*z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def scale(z,n): return (n*z[0],n*z[1])
def norm(z): return z[0]*z[0]+6*z[1]*z[1]


def symbol(z,d):
    n=norm(z)
    assert n
    u=n//(n&-n)%8
    return 1 if u in ((1,3) if d==-2 else (1,7)) else -1


ZERO=(0,0)
ONE=(1,0)
E=((36,0),(-37,0),(78,-12))
CASES=[
    ("A",(2,1,2),-2,((0,((3,0),(1,3),ONE)),(1,(ONE,ONE,ZERO)))),
    ("B",(-2,-2,1),2,((0,((2,3),(3,-2),ONE)),(2,(ONE,ONE,ZERO)))),
    ("AB",(-1,-2,2),-2,((0,((1,6),(3,2),(2,0))),(1,((2,-1),(2,2),ONE)))),
]


def tangents(d,hilbert,rec):
    omit,Q=rec
    i,j=[i for i in range(3) if i!=omit]
    co=((d[i],0),(-d[j],0),add(E[i],neg(E[j])))
    assert sum(mul(co[k],mul(Q[k],Q[k]))[0] for k in range(3))==0
    assert sum(mul(co[k],mul(Q[k],Q[k]))[1] for k in range(3))==0
    L=tuple(mul(c,q) for c,q in zip(co,Q))
    choices=[(L,1)]
    for k in range(3):
        if Q[k]!=ZERO:
            switch=tuple(neg(v) if t==k else v for t,v in enumerate(L))
            correction=neg(mul(co[(k+1)%3],co[(k+2)%3]))
            choices.append((switch,symbol(correction,hilbert)))
    return (i+1,j+1,0),choices


def resolve(P,tangent,hilbert,q):
    inds,choices=tangent
    coords=[P[k] for k in inds]
    for cs,s in choices:
        v=ZERO
        for a,b in zip(cs,coords):
            v=add(v,mul(a,b))
        # Coordinates of primitive v/2^h modulo 8 determine its norm
        # modulo 16. Its norm is odd, or has valuation exactly one.
        if q>=8 and any(z%(q//4) for z in v):
            return symbol(v,hilbert)*s
    return 0


def run(name,d,b,spec):
    forms=[tangents(d,b,t) for t in spec]
    q=16 if name=="B" else 32
    elements=list(product(range(q),repeat=2))
    def red(z): return z[0]%q,z[1]%q
    roots={}
    for a in set(d):
        roots[a]=defaultdict(list)
        for z in elements:
            roots[a][red(scale(mul(z,z),a))].append(z)
    signs=Counter()
    for chart in range(4):
        for free in elements:
            u=ONE if chart==0 else free
            index=max(0,chart-1)
            fixed=free if chart==0 else ONE
            u2=mul(u,u)
            x=add(scale(mul(fixed,fixed),d[index]),mul(E[index],u2))
            choices=[]
            for i in range(3):
                value=red(add(x,neg(mul(E[i],u2))))
                choices.append([fixed] if i==index else roots[d[i]][value])
            for zs in product(*choices):
                P=(u,*zs)
                if any(P[i][0]%2 for i in range(chart)):
                    continue
                signs[resolve(P,forms[0],b,q)*resolve(P,forms[1],b,q)]+=1
    assert signs=={-1:(16384 if name=="B" else 65536)},(name,signs)
    print(name,"modulus",q,"negative",signs[-1],"positive or unresolved",0)


if __name__=="__main__":
    for case in CASES: run(*case)
