"""Necessary local tests for isogeny descent over Q(sqrt(-6))."""
from functools import cache
from itertools import combinations, product

O = (1,0)
W = (0,1)
TWO = (2,0)
PI73 = (7,-2)
PI193 = (13,-2)


def add(z,w):
    return z[0]+w[0], z[1]+w[1]


def neg(z):
    return -z[0], -z[1]


def mul(z,w):
    return z[0]*w[0]-6*z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def div(z,w):
    n = w[0]**2+6*w[1]**2
    a,b = mul(z,(w[0],-w[1]))
    assert a%n==b%n==0, (z,w)
    return a//n,b//n


def mod(z,q):
    return z[0]%q,z[1]%q


def scalar(z,a):
    return z[0]*a,z[1]*a


@cache
def local_data(p,k):
    q=p**k
    allv=[(x,y) for x in range(q) for y in range(q)]
    square=lambda v:mod(mul(v,v),q)
    squares={square(v) for v in allv}
    nonunits={square(v) for v in allv if v[0]%p==0}
    return q,squares,nonunits,[(v,square(v)) for v in squares],[(v,square(v)) for v in nonunits]


def ramified(A,B,d,p,k):
    q,squares,_,allv,nonunits=local_data(p,k)
    for (co1,co2,vals) in ((B,d,allv),(d,B,nonunits)):
        for t,tt in vals:
            if mod(add(co1,add(mul(A,t),mul(co2,tt))),q) in squares:
                return True
    return False


@cache
def split_data(p,k):
    q=p**k
    roots=[j for j in range(q) if (j*j+6)%q==0]
    assert len(roots)==2
    sq={j*j%q for j in range(q)}
    return q,roots,sq,[(t,t*t%q) for t in sq],[(t,t*t%q) for t in sq if t%p==0]


def split(A,B,d,p,k):
    q,roots,sq,allv,nonunits=split_data(p,k)
    for root in roots:
        a,b,D = ((v[0]+v[1]*root)%q for v in (A,B,d))
        if not any((b+a*t+D*tt)%q in sq for t,tt in allv) and not any(
                (D+a*t+b*tt)%q in sq for t,tt in nonunits):
            return False
    return True


def classes(A,B,gens):
    found=[]
    for choice in product((False,True),repeat=len(gens)):
        d=O
        for take,g in zip(choice,gens):
            if take:
                d=mul(d,g)
        b=div(B,d)
        if (all(ramified(A,b,d,p,k) for p,k in ((2,2),(3,1),(2,4),(3,2),(2,6),(3,4)))
                and all(split(A,b,d,p,k) for p in (73,193) for k in (1,2))):
            found.append(d)
    return found


def generators(B):
    gens=[(-1,0),TWO,W]
    for g in (PI73, (7,2), PI193, (13,2), (37,0)):
        n=g[0]**2+6*g[1]**2
        a,b=mul(B,(g[0],-g[1]))
        if a%n==b%n==0:
            gens.append(g)
    return gens


def test(root1,root2):
    A=neg(add(root1,root2))
    B=mul(root1,root2)
    dualA=scalar(A,-2)
    dualB=add(mul(A,A),scalar(B,-4))
    i,j=classes(A,B,generators(B)),classes(dualA,dualB,generators(dualB))
    print("A,B",A,B,"images at most",i,j,"product",len(i)*len(j),flush=True)
    return len(i)*len(j)


if __name__ == "__main__":
    for pair in combinations(((0,0),(36,0),(-37,0)),2):
        roots=(*pair,(78,-12))
        for i,r in enumerate(roots):
            print("Case",roots,"origin",r,flush=True)
            diffs=[add(s,neg(r)) for j,s in enumerate(roots) if j!=i]
            test(*(scalar(z,36) for z in diffs))
