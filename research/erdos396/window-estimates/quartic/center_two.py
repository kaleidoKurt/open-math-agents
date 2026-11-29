"""Exact arithmetic for the four-site family with center 2. Standard library only."""
from functools import cache
from itertools import product
from math import gcd, isqrt, prod


def prime_powers(n):
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        factors.append((n, 1))
    return factors


def squareclass(n):
    return (1 if n > 0 else -1)*prod(p for p, e in prime_powers(abs(n)) if e % 2)


def candidate_classes(b):
    factors = prime_powers(abs(b))
    return {sign * prod(p**i for (p, _), i in zip(factors, exponents))
            for exponents in product((0, 1), repeat=len(factors)) for sign in (-1, 1)}


@cache
def squares(q):
    return {i*i % q for i in range(q)}


def impossible_modulo(a, b, d, q):
    # At least one of a primitive pair M,e is a unit at a prime power q.
    # Divide by its fourth power; both charts have been tested if neither hits.
    return all((d*i**4 + a*i*i + b//d) % q not in squares(q) and
               (d + a*i*i + (b//d)*i**4) % q not in squares(q) for i in range(q))


def descent(a, b, bound=50):
    candidates = candidate_classes(b)
    image = {1, squareclass(b)}
    witnesses = {}
    excluded = {}
    for d in sorted(candidates - image):
        if d < 0 and b > 0 and (a <= 0 or a*a < 4*b):
            excluded[d] = "real"
            continue
        for q in (8, 16, 32, 64, 128, 256, 512, 1024, 2048, 9, 27, 81,
                  25, 49, 19, 23, 73, 97):
            if impossible_modulo(a, b, d, q):
                excluded[d] = q
                break
    unresolved = candidates - image - excluded.keys()
    for d in sorted(unresolved):
        if d in image:
            continue
        for m, e in product(range(1, bound+1), repeat=2):
            if gcd(m, e) != 1:
                continue
            n2 = d*m**4 + a*m*m*e*e + (b//d)*e**4
            if n2 >= 0 and isqrt(n2)**2 == n2:
                witnesses[d] = (m, e, isqrt(n2))
                image |= {squareclass(d*u) for u in image}
                break
    assert not (image & excluded.keys())
    assert image | excluded.keys() == candidates, (a, b, unresolved - image)
    return sorted(image), excluded, witnesses


def good_reduction_order(p, a, b):
    assert gcd(p, 16*b*b*(a*a-4*b)) == 1
    return 1 + sum((y*y-x*(x*x+a*x+b)) % p == 0 for x,y in product(range(p), repeat=2))


def residual(t):
    return (73*t*t+292*t+67, 73*t*t-292*t+67,
            73*t*t+438*t+557, 73*t*t-438*t+557)


def families():
    period = 23040
    classes = [t for t in range(period) if (73*t*t-637-60*19) % period == 0]
    assert len(classes) == 16
    for t in classes:
        a = (73*t*t-637)//60
        r = residual(t)
        assert r[0]*r[1] == 3600*((a+2)**2-73)
        assert r[2]*r[3] == 3600*((a-2)**2-73)
    contents = {t: tuple(gcd(*column) for column in zip(*(residual(t+i*period) for i in range(3))))
                for t in classes}
    print("Residues giving an integral center-two family:", classes)
    print("Largest common content across the four factors:", max(min(v) for v in contents.values()))
    t, step = 25837, 10068480
    assert t % period == 2797 and step % period == 0
    fixed = [gcd(*col) for col in zip(*(residual(t+j*step) for j in range(3)))]
    assert fixed == [1368, 800, 900, 2208]
    print("Subprogression with four fixed divisors:", t, step, fixed)


def valuation_factorial(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def verify_example():
    t = 493
    a = (73*t*t-637)//60
    m = (a*a-77)//4
    n = (m*m-73)//24
    assert (a,m,n) == (295699,21859474631,19909859630972191087)
    rows = ({19:1,67:1,109:1,149:1,523:1,659:1,757:1,3691:1},
            {2:4,13:1,41:1,601:1,147853:1,26273407:1},
            {3:1,11:1,12653:1,431903:1,110401387:1},
            {2:1,5:1,7:1,59:1,179:1,9817:1,29569:1,92779:1})
    primes = set().union(*rows)
    assert all(prime_powers(p) == [(p,1)] for p in primes)
    def supply(x, p):
        return valuation_factorial(2*x,p)-2*valuation_factorial(x,p)
    for i, factors in enumerate(rows):
        assert prod(p**v for p,v in factors.items()) == n+i
        assert all(supply(n+i,p) >= v for p,v in factors.items())
    for p in primes:
        demand = sum(row.get(p,0) for row in rows)
        assert supply(n+3,p) >= demand and supply(n-1,p) >= 2*demand
    print("Four ordinary divisibilities, descending product and squared rising product verified at", n)


def main():
    families()
    verify_example()
    models = (("73 adjacent", -142,5329,0), ("105 cross pair", -174,7665,1),
              ("105 even quotient", 14,-24,2), ("105 odd quotient", 1662,-114264,2))
    for name, a, b, expected in models:
        u, excluded_u, witness_u = descent(a,b)
        v, excluded_v, witness_v = descent(-2*a,a*a-4*b)
        size = len(u)*len(v)
        assert size == 2**(expected+2)
        print(name, "rank", size.bit_length()-3, "images", u,v, "generators", witness_u,witness_v)
        if name == "73 adjacent":
            counts = [(p,good_reduction_order(p,a,b)) for p in (5,7,11,13)
                      if gcd(p,16*b*b*(a*a-4*b)) == 1]
            print("  obstructions:", excluded_u, excluded_v, "good reductions:", counts)
            assert counts[:2] == [(5,4),(7,12)]
    assert all(any(z % 31 not in squares(31) for z in (t,t-4,t+69,t*t-36*t+420))
               for t in range(31))


if __name__ == "__main__":
    main()
