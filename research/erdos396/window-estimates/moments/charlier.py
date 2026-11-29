"""Integer verification of Charlier Gram polynomials, then rational density bounds."""
from fractions import Fraction as F
from functools import cache
from math import comb,factorial
from collections import defaultdict

def gram(i,j):
    # Coefficient of λ^d. (x)_a (x)_b = Σ_s binom(a,s)binom(b,s)s!(x)_(a+b-s).
    # This linearization follows by counting a pair of injections by its overlap.
    coeff=defaultdict(int)
    for a in range(i+1):
        for b in range(j+1):
            ca=comb(i,a)*comb(j,b)*(-1)**(i+j-a-b)
            for s in range(min(a,b)+1):
                coeff[i+j-s] += ca*comb(a,s)*comb(b,s)*factorial(s)
    return {d:v for d,v in coeff.items() if v}

def log_lower(h):
    # log(1+1/h) = 2*atanh(1/(2h+1)).
    z=F(1,2*h+1)
    return 2*(z+z**3/3)

def kernel(L):
    # The final group combines heights 13..40 using the most expensive index.
    groups=[[h] for h in range(2,13)]+[list(range(13,41))]
    masses=[sum(L*log_lower(h)/2**(h-1) for h in g) for g in groups]
    @cache
    def rec(i,budget):
        if i==len(groups):return F(1)
        h=groups[i][0]; mass=masses[i]
        return sum(mass**j/factorial(j)*rec(i+1,budget-F(j,h)) for j in range(int(budget*h)+1))
    return rec(0,F(1,2))

if __name__=='__main__':
    for i in range(17):
        for j in range(17):
            assert gram(i,j)==({i:factorial(i)} if i==j else {})
    for L in (18,19,50,100,1000):
        K=kernel(L)
        # Round the certified upper density UP to nine decimal places using integers.
        den=10**9
        n=(K.denominator*den+K.numerator-1)//K.numerator
        print(f'L={L}: D ≤ {n}/{den}')
