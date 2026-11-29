"""Finite checks for the rank-zero mixed-factor curve and its Cassels pairing."""
from full_descent import add,neg,mul,mod,analyze,representative
from field_rank import scalar

E=((36,0),(-37,0),(78,-12))
def norm(z):
    return z[0]**2+6*z[1]**2


def main():
    for p in (5,11):
        squares={x*x%p for x in range(p)}
        assert not any((t-4)%p in squares and (9*t+37)%p in squares and
                       (9*t*t-156*t+772)%p in squares for t in squares)
    assert [d for d in (-2,-1,1,2) if all(pow(d%p,(p-1)//2,p)==1 for p in (5,11))]==[1]
    pairs=analyze(E)
    assert len(pairs)==16 and (2,0) in pairs and (3,3) in pairs
    assert [representative(x) for x in [2,0,2]]==[(2,0),(1,0),(2,0)]
    assert [representative(x) for x in [3,3,0]]==[(-2,0),(-2,0),(1,0)]
    # All three conics of A, omitting respectively z1, z2, z3.
    c1,c2=(115,-12),(21,-6)
    assert add((9,0),neg(scalar(mul((1,3),(1,3)),2)))==c1
    assert 1**2-1**2==0 # tangent point (z1,z3,U)=(1,1,0)
    assert 9**2-2*2**2==73
    assert norm(c1)==73*193 and norm(c2)==9*73
    a,b=(29,0),(15,13)
    assert mod(add(mul(a,a),(-73,0)),128)==(0,0)
    assert mod(add(mul(b,b),(21,-6)),128)==(0,0)
    L1=add(add(scalar(a,3),neg(mul((2,6),b))),neg(c1))
    L2=neg(b)
    assert L1==(410,-104) and L2==(-15,-13)
    assert norm(mul(L1,L2))%32==28
    for p in (3,73,193):
        assert pow(-2%p,(p-1)//2,p)==1
    for p,r in ((5,2),(7,6)):
        assert (r*r+6)%p==0
        roots=[(a+b*r)%p for a,b in E]
        assert len(set(roots))==3
        order=1+sum((y*y-(x-roots[0])*(x-roots[1])*(x-roots[2]))%p==0
                    for x in range(p) for y in range(p))
        assert order==4
    print("Selmer dimension 4; nontrivial Cassels pairing; rank 0 and rational torsion (2,2)")


if __name__=="__main__":
    main()
