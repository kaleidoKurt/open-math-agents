"""Kummer images for full 2-descent on triple-branch elliptic curves over Q(sqrt(-6))."""
from functools import cache
from itertools import combinations
from fractions import Fraction as F
from field_rank import O,W,TWO,PI73,PI193,add,neg,mul,mod,generators


def ordp(a,p):
    if not a:
        raise ValueError("valuation of zero")
    a=F(a)
    n,d=a.numerator,a.denominator
    v=0
    while n%p==0:
        n//=p;v+=1
    while d%p==0:
        d//=p;v-=1
    return v


def reduce(a,m):
    a=F(a)
    return a.numerator*pow(a.denominator,-1,m)%m


@cache
def unit2():
    units={(a,b) for a in range(1,8,2) for b in range(8)}
    sq={mod(mul(z,z),8) for z in units}
    return {z:min(mod(mul(z,v),8) for v in sq) for z in units}


@cache
def sqrt_embed(p,r,k):
    if k==1:
        return r
    q=p**(k-1)
    u=sqrt_embed(p,r,k-1)
    return u+q*((-(u*u+6)//q*pow(2*u,-1,p))%p)


@cache
def signature(place,z):
    p,r=place
    a,b=map(F,z)
    # Clear rational denominators by a rational square.
    if a.denominator*b.denominator!=1:
        d=(a.denominator*b.denominator)**2
        return signature(place,(int(a*d),int(b*d)))
    a,b=int(a),int(b)
    if r is not None: # split, hence Q_p
        k=1
        while True:
            u=(a+b*sqrt_embed(p,r,k))%p**k
            if u:
                return ((k-1)%2, pow(u//p**(k-1), (p-1)//2,p))
            k+=1
    if p==37: # inert, square units detected by the residue norm
        v=min(ordp(a,p) if a else 10**9,ordp(b,p) if b else 10**9)
        return (v%2,pow((a*a+6*b*b)//p**(2*v),(p-1)//2,p))
    v=ordp(a*a+6*b*b,p)
    q=8 if p==2 else 3
    for _ in range(v):
        a,b=b,-F(a,6)
    if p==3:
        return (v%2,reduce(a,3))
    return (v%2,unit2()[(reduce(a,8),reduce(b,8))])


def local(roots,place):
    p,r=place
    one=signature(place,O)
    out={(one,one)}
    for i,e in enumerate(roots):
        ds=[add(e,neg(z)) for z in roots]
        ds[i]=mul(ds[(i+1)%3],ds[(i+2)%3])
        out.add(tuple(signature(place,v) for v in ds[:2]))
    target=16 if p==2 else 4
    def add_x(x):
        ds=tuple(add(x,neg(e)) for e in roots)
        if (0,0) in ds:
            return
        if signature(place,mul(mul(ds[0],ds[1]),ds[2]))==one:
            out.add(tuple(signature(place,v) for v in ds[:2]))
    # Finite local samples are used only after their size reaches the known
    # order of E(K_v)/2E(K_v). Missing samples never exclude a global point.
    if len(out)<target:
        for j in range(-3,6):
            scale=F(p)**j
            for a in range(-9,10):
                for b in range(-6,7) if r is None else (0,):
                    for e in roots:
                        add_x(add(e,(scale*a,scale*b)))
                    if len(out)>=target:break
                if len(out)>=target:break
            if len(out)>=target:break
    assert len(out)<=target,(roots,place,len(out),target)
    return out if len(out)==target else None


GEN=[(-1,0),TWO,W,PI73,(7,2),PI193,(13,2),(37,0)]


@cache
def representative(mask):
    z=O
    for i,g in enumerate(GEN):
        if mask>>i&1:
            z=mul(z,g)
    return z


def analyze(roots):
    candidates=[]
    for i,e in enumerate(roots):
        B=mul(add(e,neg(roots[(i+1)%3])),add(e,neg(roots[(i+2)%3])))
        allow=generators(B)
        bits=sum(1<<GEN.index(g) for g in allow)
        candidates.append({m for m in range(1<<len(GEN)) if not (m&~bits)})
    pairs={(a,b) for a in candidates[0] for b in candidates[1] if a^b in candidates[2]}
    places=[(2,None),(3,None),(37,None)]
    for p in [73,193]:
        places.extend((p,r) for r in range(p) if (r*r+6)%p==0)
    trace=[]
    for pl in places:
        ok=local(roots,pl)
        if ok is not None:
            pairs={(a,b) for a,b in pairs if (signature(pl,representative(a)),signature(pl,representative(b))) in ok}
        trace.append((pl,0 if ok is None else len(ok),len(pairs)))
    print(roots,trace,"upper rank",len(pairs).bit_length()-3,flush=True)
    return pairs


if __name__=='__main__':
    for rr in combinations(((0,0),(36,0),(-37,0)),2):
        analyze((*rr,(78,-12)))
