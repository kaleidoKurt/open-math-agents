"""Exact small checks for the cyclotomic moving-root and large-prime arguments."""

from math import comb
from sympy import Poly, cyclotomic_poly, isprime, symbols

t, z = symbols("t z")

# k=2, γ=(3,5): CRT gives C=64, B=(4,2), D=15.
for i, gamma, b in ((1, 3, 4), (2, 5, 2)):
    M = 15 // gamma
    row = Poly(64*t**15-i,t)
    branches = []
    for m in (1, gamma):
        branch = Poly(cyclotomic_poly(m,b*t**M),t)
        branches.append(branch)
        assert branch.is_irreducible and branch.degree() == M*(1 if m == 1 else m-1)
        constant = [s for s in range(1,15) if row.diff((t,s)).rem(branch).degree() <= 0]
        assert constant == list(range(M*m,15,M*m))
        print(i,m,branch.as_expr(),constant)
    assert i*branches[0]*branches[1] == row

# k=2, γ=(15,7): z=2t^7 and the minus Φ₃ branch.
H = Poly(z*z+z+1,z)
row = Poly(z**15-1,z)
assert not (row-5*(z-1)*H+30*z*H**2).rem(H**3)

# Check a concrete prime in the unconditional high range.
t0 = 3
z0 = 2*t0**7
p = z0*z0+z0+1
assert isprime(p) and p**3 > 9**3*z0**5
digit = ((z0**15-1)//p**2)%p
assert digit == p-30*z0 and 2*digit >= p
print("t, z, p, digit at p²:",t0,z0,p,digit)

# The first negative digit for a general prime branch r|γ, h=γ/r≥r−1.
for r,h in ((3,5),(5,7),(7,11)):
    H = Poly(cyclotomic_poly(r,z),z)
    d = r-1
    digits = [comb(h,j)*(z-1)**j for j in range(1,d)]
    last = Poly(comb(h,d)*((z-1)**d-H.as_expr()),z)
    assert last.degree()==d-1 and last.LC()==-r*comb(h,d)
    approx = sum((Poly(coeff,z)*H**j for j,coeff in enumerate(digits,1)),last*H**d)
    assert not (Poly(z**(r*h)-1,z)-approx).rem(H**(d+1))
