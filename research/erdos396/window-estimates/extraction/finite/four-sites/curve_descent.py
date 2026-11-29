"""Local squares for the two isogeny descent, and good reductions."""
from math import gcd

def obstructs(a,b,d,m):
    assert b%d==0
    squares={x*x%m for x in range(m)}
    for u in range(m):
        for v in range(m):
            if gcd(gcd(u,v),m)==1:
                value=d*u**4+a*u*u*v*v+(b//d)*v**4
                if value%m in squares:return False
    return True

for a,b,obstructions in [(30,-648,{-1:64,2:32,3:81,-3:64,6:32,-6:81}),
                         (-60,3492,{2:16,3:16,6:9,194:16,291:16,582:9})]:
    for d,m in obstructions.items():
        assert obstructs(a,b,d,m)
    print(a,b,obstructions)
for p,n in [(5,2),(7,6)]:
    assert (16*648**2*3492)%p
    pts=[(x,y) for x in range(p) for y in range(p)
         if (y*y-x**3-30*x*x+648*x)%p==0]
    assert len(pts)+1==n
    print(p,n,pts)
