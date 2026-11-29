"""Replay the finite six-linear experiment using only Python's standard library."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random
import gzip
import json

MODULUS = 39191040
RESIDUE = 16273
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
DISCRIMINANTS = (14401, 2521, 2521)
ROWS = ('m-1', 'F+', 'F-')
# Points checked, small-prime survivors, complete witnesses, raw residual failures.
EXPECTED = {
    32: (110, 42, 30, 23), 34: (438, 143, 101, 127),
    36: (1753, 607, 441, 513), 38: (7014, 2505, 1786, 2106),
    42: (1024, 394, 275, 312),
}


def parameters(k):
    X = 1 << k
    lo = (X - RESIDUE) // MODULUS + 1
    hi = (2*X - RESIDUE) // MODULUS
    if k != 42:
        return dict.fromkeys(range(lo, hi + 1), 1)
    size, population = 1024, hi - lo + 1
    rng = Random(396727)
    weights = {}
    for i in range(size):
        low, high = lo + i*population//size, lo + (i+1)*population//size
        weights[rng.randrange(low, high)] = high - low
    return weights


def constituent_values(j):
    a = MODULUS*j + RESIDUE
    m = (a*a - 14185) // 216
    N = (m*m - 2521) // 840
    assert 216*m == a*a - 14185 and 840*N == m*m - 2521
    F = (m-1, m+108+a, m+108-a, m+1, m-41,
         a-89, a+89, a-143, a+143, a-73, a+73)
    assert F[1]*F[2] == 840*N
    assert F[4]*F[9]*F[10] == 840*216*(N+1)
    assert prod(F[5:9]) == 840*216**2*(N+2)
    assert F[0]*F[3] == 840*(N+3)
    return a, N, F


@lru_cache(None)
def proven_prime(p):
    # Published strict cutoff for the first twelve strong Miller–Rabin bases.
    assert 2 <= p < 318665857834031151167461
    if p in BASES:
        return
    assert all(p % a for a in BASES)
    d, s = p-1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in BASES:
        value = pow(a, d, p)
        if value == 1:
            continue
        for _ in range(s):
            if value == p-1:
                break
            value = value*value % p
        else:
            raise AssertionError(f'Composite prime label {p}')


def valuation(n, p):
    total = 0
    while n % p == 0:
        n //= p
        total += 1
    return total


def factorial_valuation(n, p):
    total = 0
    while n >= p:
        n //= p
        total += n
    return total


def signs(q, u):
    power = u
    bits = []
    while power <= 2*q:
        bits.append(2*(q % power) >= power)
        power *= u
    return bits


@lru_cache(None)
def normalizer(disc):
    # Rigorous L(1,chi) interval by a complete-period sum and summation by parts.
    scale, cutoff = 1 << 80, 100000
    squares = {j*j % disc for j in range(1, disc)}
    chi = [0] + [1 if j in squares else -1 for j in range(1, disc)]
    bound = prefix = 0
    for value in chi:
        prefix += value
        bound = max(bound, abs(prefix))
    assert prefix == 0
    K = 1200000//disc*disc
    estimate = sum(chi[j % disc]*(scale//j) for j in range(1, K+1))
    Llow = Fraction(estimate-K, scale) - Fraction(bound, K)
    Lhigh = Fraction(estimate+K, scale) + Fraction(bound, K)
    # Multiply the finite Euler corrections with outward integer rounding.
    sieve = bytearray([1])*(cutoff+1)
    for p in range(2, isqrt(cutoff)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((cutoff-p*p)//p+1)
    low = high = scale
    for p in range(2, cutoff+1):
        if not sieve[p]:
            continue
        c = chi[p % disc]
        nu = 0 if p in (2,3,5,7,disc) else 1+c
        num, den = (p-1)*(p-c), p*(p-nu)
        low = low*num//den
        high = (high*num+den-1)//den
    # For good p the factor is either 1+1/(p(p-2)) or 1-1/p².
    return (Llow*Fraction(low, scale)*Fraction(cutoff-1, cutoff),
            Lhigh*Fraction(high, scale)*Fraction(cutoff-1, cutoff-2))


@lru_cache(maxsize=65536)
def reciprocal_log_bounds(u):
    # Decimal.ln is correctly rounded. The 36-digit working precision and
    # magnitude bounds give total absolute error below one scaled unit.
    scale = 1 << 64
    with localcontext() as ctx:
        ctx.prec = 36
        estimate = Decimal(scale) / Decimal(u).ln()
        assert 2 <= u < 10**25 and estimate < Decimal(10)**20
        floor = int(estimate)
    return floor-1, floor+2


def examine_divisors(q, support, disc, X):
    good = [(p,e) for p,e in support if p not in (2,3,5,7,disc)]
    assert all(pow(p % disc, (disc-1)//2, disc) == 1 for p,e in good)
    count = marked = low = high = 0
    prime_mass = Fraction()
    for exponents in product(*(range(e+1) for p,e in good)):
        u = prod(p**s for (p,e),s in zip(good,exponents))
        if u <= X:
            continue
        count += 1
        if any(signs(q, u)):
            continue
        marked += 1
        active = [s for s in exponents if s]
        if len(active) == 1:
            prime_mass += Fraction(1, active[0])
        # b=f/u. A(b) has one factor for each prime still present in b.
        primes = [p for (p,e),s in zip(good,exponents) if s < e]
        num = prod(p-1 for p in primes)
        den = prod(p-2 for p in primes)
        l, h = reciprocal_log_bounds(u)
        low += num*l//den
        high += (num*h+den-1)//den
    return count, marked, prime_mass, low, high


def check_window(k, samples):
    X = 1 << k
    weights = parameters(k)
    assert [j for j, fs in samples] == list(weights)
    stats, terms, incidences = Counter(), Counter(), Counter()
    signed_prediction = Fraction()
    maybe_third_prediction = Fraction()
    for j, fs in samples:
        w = weights[j]
        a, N, F = constituent_values(j)
        n = N-1
        assert len(fs) == len(F)
        for raw, support in zip(F, fs):
            assert len(dict(support)) == len(support) and all(e >= 1 for p,e in support)
            assert prod(p**e for p,e in support) == raw
            for p,e in support:
                proven_prime(p)
        failures = set()
        for p in {p for support in fs for p,e in support}:
            demand = 2*sum(valuation(N+i,p) for i in range(4))
            if demand > factorial_valuation(2*n,p)-2*factorial_valuation(n,p):
                failures.add(p)
        small = not any(p <= X for p in failures)
        high = {p for p in failures if p > X}
        stats['raw_small'] += small
        stats['raw_full'] += not failures
        stats['raw_high_fails'] += len(high)
        stats['small'] += w*small
        stats['conditional'] += w*small*len(high)
        stats['high_fails'] += w*len(high)
        incident, detected = set(), set()
        for row, disc in enumerate(DISCRIMINANTS):
            q = N + (3 if row == 0 else 0)
            for p,e in fs[row]:
                if p <= X:
                    continue
                assert p not in incident and e == 1
                incident.add(p)
                bits = signs(q, p)
                assert bits and not bits[0] and len(bits) <= 3
                assert sum(bits) == factorial_valuation(2*q,p)-2*factorial_valuation(q,p)
                if not any(bits):
                    detected.add(p)
                band = 0 if p**3 <= X**4 else (1 if p**2 <= X**3 else 2)
                incidences[row,band,'seen'] += w
                incidences[row,band,'failed'] += w*(not any(bits))
                b = F[row]//p
                r = b*b % 840
                second = 2*(q % p**2) >= p**2
                distance = 280 if row == 1 else (420-r if r < 420 else 840-r)
                anchored = row == 0 or 2*a*b < distance*p
                if anchored:
                    assert second == (r >= 420)
                third = Fraction(1,2) if p**3 <= q else int(p**3 > 2*q)
                signed_prediction += w*third*((r<420) if anchored else Fraction(1,2))
                maybe_third_prediction += w*third*(not second)
            counts = examine_divisors(q, fs[row], disc, X)
            for label, value in zip(('quotients','marked','lambda','low','high'), counts):
                terms[row,label] += w*value
        assert high == detected
    assert (len(samples),stats['raw_small'],stats['raw_full'],stats['raw_high_fails']) == EXPECTED[k]
    pop = sum(weights.values())
    lo = hi = Fraction()
    for row, disc in enumerate(DISCRIMINANTS):
        Cmin,Cmax = normalizer(disc)
        mass = terms[row,'lambda']/pop
        lo += mass - Fraction(terms[row,'high'], pop*(1<<64))/Cmin
        hi += mass - Fraction(terms[row,'low'], pop*(1<<64))/Cmax
    assert hi < Fraction(53061,10**6)
    print(f"X=2^{k}: {len(samples)} points, {stats['raw_full']} complete, "
          f"E={stats['high_fails']/pop:.6f}, E conditional={stats['conditional']/stats['small']:.6f}, "
          f"signed discrepancy [{float(lo):.10f}, {float(hi):.10f}].")
    if k == 38:
        assert [terms[i,'quotients'] for i in range(3)] == [28315,24588,24508]
        assert [terms[i,'marked'] for i in range(3)] == [2559,4129,5303]
        assert incidences[0,2,'failed'] == 13 and incidences[1,2,'failed'] == incidences[2,2,'failed'] == 0
        print('Signed and actual-second digit models:', float(signed_prediction/pop), float(maybe_third_prediction/pop))
        for i, name in enumerate(ROWS):
            print(name, 'failures/incidences by band', [(incidences[i,b,'failed'], incidences[i,b,'seen']) for b in range(3)])


def check_witness(receipt):
    @lru_cache(None)
    def lucas(p):
        if p < 1000:
            assert p >= 2 and all(p % i for i in range(2,isqrt(p)+1))
            return
        factors = receipt['lucas'][str(p)]
        assert len({q for q,e,a in factors}) == len(factors)
        assert prod(q**e for q,e,a in factors) == p-1
        for q,e,a in factors:
            assert 1 < q < p and e >= 1
            lucas(q)
            assert pow(a,p-1,p) == 1 and gcd(pow(a,(p-1)//q,p)-1,p) == 1
    n, a = receipt['n'],receipt['a']
    j, rem = divmod(a-RESIDUE, MODULUS)
    assert rem == 0 and constituent_values(j)[1] == n+1
    demand = Counter()
    assert len(receipt['sites']) == 4
    for i, support in enumerate(receipt['sites'],1):
        assert len(dict(support)) == len(support) and prod(p**e for p,e in support) == n+i
        for p,e in support:
            assert e >= 1
            lucas(p)
            demand[p] += 2*e
    assert len(demand) == 35
    assert all(v <= factorial_valuation(2*n,p)-2*factorial_valuation(n,p) for p,v in demand.items())
    print('Independent Lucas witness verified at',n)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions for replay.')
    with gzip.open(Path(__file__).with_name('certificate.json.gz'),'rt') as stream:
        certificate = json.load(stream)
    for k in EXPECTED:
        check_window(k, certificate['windows'][str(k)])
    check_witness(certificate['witness'])
