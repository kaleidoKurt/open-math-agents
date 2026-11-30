"""Exact rational-parameter test for Choudhry--Wróblewski (2017), family (3.24)."""
from itertools import combinations
from sympy import QQ, Poly, symbols
r=symbols("r")
n=Poly(r,r,domain=QQ)
A=n**4-4*n**3+5*n**2-2*n+1
B=n**4-3*n**2+2*n-1
C=n**4-2*n**3+n**2+1
D=3*n**4-6*n**3+3*n**2-2*n+1
E=n**4-4*n**3+5*n**2-2*n+3
F=n**4-4*n**3+3*n**2+1
G=n**4-2*n**3+n**2-2*n-1
families=((A*B*C,C*D*E,F*C*G),(C**3,F*B*E,A*D*G),(F*D*C,A*C*E,C*B*G))
def audit(name,triples):
    squares=[sum(x*x for x in row) for row in triples]
    products=[x*y*z for x,y,z in triples]
    assert len(set(squares))==len(set(products))==1
    ws=[sum((x*y)**2 for x,y in combinations(row,2)) for row in triples]
    top=4*max(x.degree() for row in triples for x in row)
    at_infinity=[w.nth(top) for w in ws]
    for i in range(3):
        arr=sum(ws)-3*ws[i]
        assert not arr.is_zero
        roots=arr.ground_roots()
        print(name,"middle",i+1,"rational roots",list(roots))
        assert all(len({w.eval(t) for w in ws})==1 for t in roots)
        assert sum(at_infinity)!=3*at_infinity[i] or len(set(at_infinity))==1
audit("3.24",families)

p=n
A,B=p**2+2*p+5,p**2-2*p+5
C,D=p**4+6*p**2+4*p+5,p**4+6*p**2-4*p+5
E,F=p**4+2*p**2+5,p**2+1
U,V=p+1,p-1
X1,X2,X3=-2*A*B*F**3,-V**2*F*B*E,-U**2*F*A*E
audit("3.13 xyz",((X1,-U*V*C*D,2*p*V**2*U**2*E),
                   (X2,2*p*U**2*V*F*C,-2*U*F*A*D),
                   (X3,2*p*V**2*U*F*D,-2*V*F*B*C)))
J,K,J1=p**3+3*p**2+3*p+5,p**3-3*p**2+3*p-5,3*p**2+5
audit("3.13 xst",((X1,U**2*V**2*J*K,2*p*U*V*J1*E),
                   (X2,-2*U*V*J1*F*J,-2*p*U**2*F*A*K),
                   (X3,2*U*V*J1*F*K,2*p*F*V**2*B*J)))

A=428*p**5-2920*p**4+8400*p**3-13000*p**2+10625*p-3750
B=12*p**4-64*p**3+168*p**2-216*p+125
C=48*p**5-340*p**4+1040*p**3-1680*p**2+1460*p-535
D=100*p**4-432*p**3+840*p**2-800*p+375
E=2*p**2-8*p+5
F=36*p**4-248*p**3+572*p**2-620*p+225
G=2*p**2-5
H=2*p**2-5*p+5
audit("3.38",((2*p*A*B,5*C*D,8*E*F*G*H),
              (40*p*C*G*H,D*E*F,2*A*B),
              (-8*A*G*H,-5*B*E*F,2*p*C*D)))
