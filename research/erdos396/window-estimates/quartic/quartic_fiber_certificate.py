"""Independent, exact certificate for the size of four equally spaced fully split fibers.

Normalize the rational a,b,c of all fibers jointly to integers. If H is the
largest absolute coordinate and d>0 is the step between consecutive W values,
the common sum and product give H**4 >= 12*d, as proved below.

Scale the squared coordinates by H**2. A row attaining the bound becomes
(u,v,1), and another is (x,y,z), sorted increasingly in [0,1]. Their common
sum gives z>=1/3. Their common product gives u+v>=2 sqrt(xyz)>=x, since
4yz>=x. Thus y+z>=1. Evaluating the two root cubics at 1 yields the normalized
difference W-W0=(1-x)(1-y)(1-z)<=1/4. The three spacings have total 3d.
"""
from itertools import combinations_with_replacement
from math import prod, isqrt, gcd
from collections import defaultdict
from quartic_fibers_mod import witness
from quartic_triad_local import local

unconditional = (5,7,11,13,17,19,23,29,31,37,43,53,59,61)
conditional = (41,47,71,73,79,89,103,127)

def triad_ap_mod_prime(p,nonzero_product):
    # Independently exhaust squared triads. In F_p (p odd) equal squared
    # products allow matching actual products by an individual sign change.
    squares = {n*n%p for n in range(p)}
    by_invariants=defaultdict(set)
    for x,y,z in combinations_with_replacement(sorted(squares),3):
        v2=x*y*z%p
        if nonzero_product and not v2:continue
        by_invariants[( (x+y+z)%p, v2)].add((x*y+y*z+z*x)%p)
    return any((2*b-a)%p in W and (3*b-2*a)%p in W
               for W in by_invariants.values() for a in W for b in W if a!=b)

for pp,nonzero in [(unconditional,False),(conditional,True)]:
    for p in pp:
        assert witness(p,4,nonzero) is None
        assert not triad_ap_mod_prime(p,nonzero)
assert local(2,7,4)==5 and local(3,5,4)==3
mandatory=2**5*3**3*prod(unconditional)
assert mandatory==8764674061107734209440
minimum=isqrt(isqrt(12*mandatory))+1
assert (minimum-1)**4 < 12*mandatory < minimum**4
print("step multiple",mandatory,"minimum primitive height",minimum)
print("step*V also divisible by",prod(conditional))
print("minimum height if V is coprime to the extra primes",isqrt(isqrt(12*mandatory*prod(conditional)))+1)
