"""Four split fibers of X^3-A X, by the exact integer root parametrization."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt, prod
import sys


def fibers(low, high):
    by_norm = defaultdict(dict)
    for x in range(isqrt(high // 3) + 1):
        # y^2+x y+x^2<=A iff (2y+x)^2<=4A-3x^2, with y>=x.
        ymax = (isqrt(4*high - 3*x*x) - x) // 2
        ymin = max(x, (isqrt(max(0, 4*(low-1)-3*x*x)) - x) // 2)
        for y in range(ymin, ymax+1):
            norm = x*x + x*y + y*y
            if norm < low:
                continue
            product = x*y*(x+y)
            by_norm[norm][product] = (-x, -y, x+y)
            by_norm[norm][-product] = (x, y, -x-y)
    return by_norm


def progressions(row):
    values = sorted(row)
    for i, a in enumerate(values):
        for b in values[i+1:]:
            c = 2*b-a
            e = 3*b-2*a
            if c in row and e in row and a+e >= 0:
                roots = tuple(row[v] for v in (a,b,c,e))
                if gcd(*(abs(r) for triple in roots for r in triple)) == 1:
                    yield (a,b,c,e),roots


def forced_step():
    required = []
    for q in (16,9,5,7,11,13,17,19,23):
        rows = defaultdict(set)
        for x in range(q):
            for y in range(x,q):
                rows[(x*x+x*y+y*y)%q].add(x*y*(x+y)%q)
        common = q
        for row in rows.values():
            for a in row:
                for b in row:
                    step = (b-a)%q
                    if step%common and (a+2*step)%q in row and (a+3*step)%q in row:
                        common = gcd(common,step)
        required.append(common)
    assert required == [8,3,5,7,11,13,17,19,23]
    return prod(required)


def eisenstein_product(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c-b*d


def rich_norms(prime_count):
    primes = [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163]
    assert 1 <= prime_count <= len(primes)
    primes = primes[:prime_count]
    factors = {}
    for p in primes:
        a,b = next((a,b) for a in range(1,2*isqrt(p)+2) for b in range(1,a+1)
                   if a*a-a*b+b*b == p)
        factors[p] = ((a,b),(a-b,-b))
    step = forced_step()
    hits = roots_checked = nontrivial_buckets = 0
    for k in range(prime_count+1):
        for subset in combinations(primes,k):
            points = [(1,0)]
            for p in subset:
                points = [eisenstein_product(z,factor) for z in points for factor in factors[p]]
            for ramified in (False,True):
                norm = prod(subset)*(3 if ramified else 1)
                buckets = defaultdict(dict)
                for z in points:
                    a,b = eisenstein_product(z,(1,-1)) if ramified else z
                    assert a*a-a*b+b*b == norm
                    v = a*b*(a-b)
                    roots_checked += 1
                    for sign in (1,-1):
                        buckets[(sign*v)%step][sign*v] = tuple(sign*u for u in (a,-b,b-a))
                for row in buckets.values():
                    if len(row)<4:
                        continue
                    nontrivial_buckets += 1
                    for vals,roots in progressions(row):
                        assert all(x**3-norm*x == v for v,triple in zip(vals,roots) for x in triple)
                        print(norm,vals,roots,flush=True)
                        hits += 1
    print("Squarefree norms:",2**(prime_count+1),"maximum:",3*prod(primes),"representations:",
          roots_checked,"buckets of at least four:", nontrivial_buckets,"primitive hits:",hits)


if __name__ == "__main__":
    if sys.argv[1:2] == ["rich"]:
        rich_norms(int(sys.argv[2]))
        sys.exit()
    top = int(sys.argv[1]) if len(sys.argv)>1 else 1000000
    hits = 0
    for low in range(1, top+1, 50000):
        for norm,row in fibers(low,min(low+49999,top)).items():
            if len(row) < 4:
                continue
            for vals,roots in progressions(row):
                for v,triple in zip(vals,roots):
                    assert all(x**3-norm*x == v for x in triple)
                print(norm,vals,roots,flush=True)
                hits += 1
    print("Primitive four-fiber progressions:",hits,"through A =",top)
