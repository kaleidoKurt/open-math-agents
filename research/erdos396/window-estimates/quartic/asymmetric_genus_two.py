"""Exact certificates for the three pairwise genus-two quotients (SymPy)."""
from itertools import combinations, permutations
from math import isqrt
import sympy as s


PAIRS = {
    (-3,0): (13,163,[(19,11,12),(43,3,29),(47,4,16)]),
    (-3,5): (13,433,[(13,4,9),(31,17,19),(31,17,24)]),
    (0,5): (7,103,[(13,6,9),(17,3,13),(31,17,19)]),
}
x,t=s.symbols('x t')


def poly(h,z):
    return 4*z**3+8*z*z+h*z-8


def frobenius(i,j,p):
    squares={a*a%p for a in range(1,p)}
    d=next(z for z in range(2,p) if z not in squares)
    def char(a):
        return 0 if not a%p else (1 if a%p in squares else -1)
    def mul(z,w):
        a,b=z;c,e=w
        return (a*c+d*b*e)%p,(a*e+b*c)%p
    def evaluate(h,z):
        a,b=z
        v=(4,0)
        for c in (8,h,-8):
            r,k=mul(v,z)
            v=(r+c,k)
        return v
    n1=p+2+sum(char(poly(i,a)*poly(j,a)) for a in range(p))
    n2=p*p+2
    for a in range(p):
        for b in range(p):
            u,v=mul(evaluate(i,(a,b)),evaluate(j,(a,b)))
            n2+=char(u*u-d*v*v)
    A=p+1-n1
    B=(n2-p*p-1+A*A)//2
    P=x**4-A*x**3+B*x*x-p*A*x+p*p
    if not s.Poly(P,x).is_irreducible: return None
    R=s.Poly(s.resultant(P,P.subs(x,t*x),x),t).exquo(s.Poly((t-1)**4,t))
    primitive=[s.Poly(a,t).primitive()[1] for a,e in s.factor_list(R.as_expr())[1]]
    if not all(abs(a.LC())>1 for a in primitive):return None
    disc=int(s.discriminant(P,x))
    if disc>=0 and isqrt(disc)**2==disc:return None
    rs=s.factorint(A*A-4*(B-2*p))
    real_disc=s.prod(a for a,e in rs.items() if e%2)
    return n1,n2,P,real_disc


def check():
    for (i,j),(p,split,chars) in PAIRS.items():
        f=poly(i,x)*poly(j,x)
        assert all(s.Poly(poly(k,x),x).is_irreducible for k in (i,j))
        small_disc=s.factorint(abs(256*int(s.discriminant(f,x))))
        disc_limit=s.prod(prime**(v%10) for prime,v in small_disc.items())
        assert disc_limit>1000000
        F=frobenius(i,j,p)
        assert F
        for q in s.primerange(7,100):
            if int(s.discriminant(f,x))%q:
                other=frobenius(i,j,q)
                if other and other[-1]!=F[-1]:
                    break
        assert other and other[-1]!=F[-1]
        roots=tuple(k for k in range(split) if f.subs(x,k)%split==0)
        assert len(roots)==6
        def cross(z,a,b,c):
            return split if z==c else (z-a)*(b-c)*pow((z-c)*(b-a),-1,split)%split
        def configuration(triple):
            return sorted(cross(z,*triple) for z in roots)
        assert sum(configuration(tr)==configuration(roots[:3])
                   for tr in permutations(roots,3))==1
        matrix=[]
        for r,a,b in chars:
            assert f.subs(x,a)%r==f.subs(x,b)%r==0
            values=[pow((z-a)*(z-b)%r,(r-1)//2,r) for z in (-2,-1,0,1)]
            assert 0 not in values
            matrix.append(sum((v==r-1)<<n for n,v in enumerate(values)))
        u,v,w=matrix
        assert len({0,u,v,w,u^v,u^w,v^w,u^v^w})==8
        print('pair',i,j,'Frobenius witnesses',p,F,q,other,
              'rank character masks',matrix,'discriminant lower bound',disc_limit)


if __name__=='__main__':
    check()
