"""Exact Mordell-Weil height and line checks for two split fibers in ratio five."""

from fractions import Fraction as Q
from itertools import combinations

from centered_cubic_certificate import verify_height_bound, poly_mul


def add(p,q):
    if p is None:
        return q
    if q is None:
        return p
    x,y=p
    z,w=q
    if x==z and y==-w:
        return None
    slope=Q(3*x*x,2*y) if x==z else Q(w-y,z-x)
    xx=slope*slope-x-z
    return xx,slope*(x-xx)-y


def neg(p):
    return (p[0],-p[1]) if p else None


def check():
    f=[13,15,0,-20]
    uv=poly_mul([5,2],[1,10])
    maps=[
        ([0,-800,0,0,1],[400,0,0,4,0],
         [([0,0,4],[900,0,0,-1],360000),([9,0,0,800],[0,0,1600],9)],27),
        (f,[18,0,0,0],
         [([0],[1],18),([-72,0,-54],[52,45,39],1440)],9),
        ([125*x for x in poly_mul(uv,poly_mul(uv,uv))],
         [144*x for x in poly_mul(f,f)],
         [([-8480592,-17952480,8895600,23811840,10814400,-18720000],
           [457759725,-874958500,3595735000,5444400000,2347250000,325000000],11007531417600),
          ([90604664640,-76833432000,23963135760,6897076992,304321680,-24755796000],
           [22888183278000,-10935467920000,11240634925000,4257196125000,459034296875,15894531250],
           1408964021452800000)],51),
    ]
    print("Height growth and loss:",[verify_height_bound(*args) for args in maps])
    G,T=(-4,6),(0,10)
    p=None
    points=[]
    for n in range(12):
        if n==8:
            assert max(abs(p[0].numerator),p[0].denominator)==32098147450225824>2**54
        for b in ([p,neg(p)] if n else [p]):
            for tor in (None,T,neg(T)):
                q=add(b,tor)
                if q:
                    assert q[1]**2==q[0]**3+100
                    points.append(q)
        p=add(p,G)
    assert len(set(points))==68
    slopes=set()
    for (x,y),(z,w) in combinations(points,2):
        if x!=z:
            r=Q(y-w,x-z)
            if y-r*x==Q(64,75)*r**3-Q(65,6):
                slopes.add(r)
    assert slopes=={Q(5,2)}
    print("Allowed slopes:",slopes)


if __name__=="__main__":
    check()
