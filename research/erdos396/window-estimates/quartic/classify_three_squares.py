"""Exact classification of primitive, positive, nonconstant three-square charts.

All inequalities use integers or Fraction. For p >= 5000 the standard quadratic
Gauss sum bound and the finite Fourier series of an interval give
|sum_I Legendre| <= sqrt(p)*(1+log p) < p/7. (The quotient decreases for p>e.)
Hence an interval of floor(p/2) points contains a proportion at least
((p-3)/2-p/7)/(p-1) > 13/50 of either unit square coset. For p||M this
also bounds the conditional proportion for every fixed residue modulo M/p:
the lifted points are consecutive parameters and the allowed parameter coset
is a translate of a nonzero multiple of the square coset modulo p.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod


def divisors(exponents):
    return [prod(p**v for p, v in zip(exponents, powers))
            for powers in product(*(range(a+1) for a in exponents.values()))]


SMALL_PRIMES = (3, 5, 7, 11, 13, 17)
SQUARES = {p: {a*a % p for a in range(1, p)} for p in SMALL_PRIMES}
C = 8 * prod(SMALL_PRIMES)


def low_classes():
    """Report (M, square-class representative, exact bad fraction) for M>2."""
    result = []
    for m in sorted(divisors({2: 3, **dict.fromkeys(SMALL_PRIMES, 1)})):
        if m <= 2:
            continue
        twopart = m & -m
        odd_primes = [p for p in SMALL_PRIMES if m % p == 0]
        # Unit square classes at 2 are exactly the residues modulo 2, 4 or 8.
        def coset(t):
            label = t % twopart
            for p in odd_primes:
                label = 2*label + (t % p not in SQUARES[p])
            return label
        size, lower, first = Counter(), Counter(), {}
        for t in range(1, m):
            if gcd(t, m) != 1:
                continue
            key = coset(t)
            first.setdefault(key, t)
            size[key] += 1
            if 2*t < m:
                lower[key] += 1
        for key, n in size.items():
            if 50*lower[key] < 13*n:
                result.append((m, first[key], Fraction(lower[key], n)))
    return result


@lru_cache(None)
def smooth_divisors(n):
    fac = {}
    for p in (2, *SMALL_PRIMES):
        while n % p == 0:
            n //= p
            fac[p] = fac.get(p, 0)+1
    assert n == 1
    return divisors(fac)


def candidates(moduli):
    multiples = {lcm(a, b) for a in moduli for b in moduli}
    lst = set()
    def put(x, y, z):
        x, y, z = abs(x), abs(y), abs(z)
        x, z = sorted((x, z))
        if 0 < x < y < z and gcd(x, y) == gcd(x, z) == gcd(y, z) == 1:
            assert x*x+z*z == 2*y*y
            lst.add((x, y, z))
    # Opposite signs of a single root, d | 4 lcm(M,M'). The three primitive
    # squares are all 1 mod 8 and 1 mod 3 by the square tables, so 24 | d.
    steps = {d for m in multiples for d in smooth_divisors(4*m) if d % 24 == 0}
    for d in steps:
        for a in smooth_divisors(d):
            b = d//a
            if a >= b or (a-b) % 2:
                continue
            x, y = (b-a)//2, (b+a)//2
            z = isqrt(y*y+d)
            if z*z == y*y+d:
                put(x, y, z)
    # Signed adjacent roots, h | 2 lcm(M,M') and Y+h is signed.
    hs = {h for m in multiples for h in smooth_divisors(2*m) if h % 2 == 0}
    for h in hs:
        for a in smooth_divisors(2*h*h):
            b = 2*h*h//a
            if a > b or (a-b) % 2:
                continue
            for sign in (-1, 1):
                y = sign*(a+b)//2-h
                put(h-y, y, (b-a)//2)
    # Signed endpoints, h | 4 lcm(M,M') and (Y-w)(Y+w)=(h/2)^2.
    hs = {h for m in multiples for h in smooth_divisors(4*m) if h % 2 == 0}
    for h in hs:
        v = h//2
        for a in smooth_divisors(v*v):
            b = v*v//a
            if a > b or (a-b) % 2:
                continue
            w = (b-a)//2
            put(v-w, (a+b)//2, v+w)
    return sorted(lst)


def coset_key(a, m):
    if m <= 2:
        return 0
    twopart = m & -m
    key = a % twopart
    for p in SMALL_PRIMES:
        if m % p == 0:
            key = 2*key + (a % p not in SQUARES[p])
    return key


def branch(d, b, c):
    v = gcd(b+c, d)
    g = gcd(v*v, d)
    return d//g, v*v//g


def low_progressions(triples, low):
    allowed = {(m, coset_key(a, m)) for m, a, _ in low}
    moduli = {1, 2, *(m for m, _, _ in low)}
    for roots in triples:
        x, y, _ = roots
        d = y*y-x*x
        v = d & -d
        odd = d//v
        twos = {1, v-1, 1+v//2, v//2-1}
        residues = defaultdict(set)
        for m in moduli:
            if d % m:
                continue
            om = m // (m & -m)
            co = odd//om
            if gcd(om, co) != 1:
                continue
            # b ≡ c mod om and b ≡ -c mod co; multiply a root of 1 by c.
            u = -1+co*(2*pow(co, -1, om) % om)
            for t in twos:
                z = u+odd*((t-u)*pow(odd, -1, v) % v)
                for c in (*roots, *(-c for c in roots)):
                    b = c*z % d
                    real_m, a = branch(d, b, c)
                    if real_m != m:
                        continue
                    keep = c > 0 if m == 1 else c < 0 if m == 2 else (m,coset_key(a,m)) in allowed
                    if keep:
                        residues[b].add(c)
        for b, signs in residues.items():
            if len(signs) >= 2:
                assert (b*b-y*y) % d == 0
                yield roots, d, b


@lru_cache(None)
def primes(n):
    fac = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            fac[p] = fac.get(p, 0)+1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        fac[n] = 1
    return fac


@lru_cache(None)
def qrs(m):
    return frozenset(u*u % m for u in range(1, m) if gcd(u,m) == 1)


@lru_cache(None)
def small_fraction(m,a):
    qs = qrs(m)
    return Fraction(sum(2*(a*u % m) < m for u in qs), len(qs))


@lru_cache(None)
def cyclic_lower(m,a):
    """Minimum coset mass in any floor(m/2) consecutive residues mod m."""
    qs = qrs(m)
    indic = bytearray(m)
    for z in qs:
        indic[a*z % m] = 1
    width = m//2
    cnt = best = sum(indic[:width])
    twice = indic+indic
    for i in range(m):
        cnt += twice[i+width]-twice[i]
        best = min(best,cnt)
    return Fraction(best,len(qs))


@lru_cache(None)
def worst_prime(p):
    nonsquare = next(a for a in range(1,p) if a not in qrs(p))
    return min(cyclic_lower(p,1),cyclic_lower(p,nonsquare))


@lru_cache(None)
def bound(m,a):
    if m % 16 == 0:
        return Fraction(1,2)  # translation by m/2 preserves the square coset
    if m <= 12000:
        return small_fraction(m,a)
    # Every f<13/50 modulus is in the enumerated list and is at most 840.
    best = Fraction(13,50)
    for p,e in primes(m).items():
        if p == 2:
            continue
        if e == 1:
            best = max(best,worst_prime(p))
        else:
            # The unit squares above a fixed square mod p are all of its
            # p^(e-1) lifts. Fix all other components and take their lower half.
            lifts = p**(e-1)
            best = max(best,Fraction(lifts//2,lifts))
    return best


def fast_budget(roots,d,b):
    total=Fraction(0)
    for c in (*roots, *(-t for t in roots)):
        m,a=branch(d,b,c)
        total+= (c<0) if m==1 else (c>0) if m==2 else bound(m,a%m)
    return total


if __name__ == '__main__':
    assert tuple(p for p in range(3,5000,2) if primes(p)=={p:1}
                 and worst_prime(p)<Fraction(13,50)) == SMALL_PRIMES
    rows = low_classes()
    print('C', C, 'divisors', len(divisors({2: 3, **dict.fromkeys(SMALL_PRIMES, 1)})))
    print('low classes', len(rows), rows)
    moduli = sorted({1, 2, *(m for m, _, _ in rows)})
    assert (C,len(rows),max(moduli)) == (2042040,47,840)
    ts = candidates(moduli)
    print('candidate triples', len(ts), 'max step', max(y*y-x*x for x,y,z in ts),flush=True)
    survivors = list(low_progressions(ts, rows))
    assert (len(ts),len(survivors),len({d for _,d,_ in survivors})) == (2894,1766,221)
    print('>=2 low', len(survivors), 'unique steps',len({d for _,d,_ in survivors}), 'largest step', max(d for _,d,_ in survivors),flush=True)
    near = []
    for roots,d,b in survivors:
        score=fast_budget(roots,d,b)
        if score < Fraction(13,10):
            near.append((roots,d,b,score))
    assert sorted(near) == [((1,29,41),840,b,Fraction(5,6)) for b in (391,811)]
    print('remaining', len(near),sorted(near),flush=True)
