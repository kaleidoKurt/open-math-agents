"""Exact checks for the universal odd multiplier and the collision-depth bound."""

from collections import Counter
from functools import cache
from math import factorial, isqrt, lcm, prod


def order(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def fact_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def carry(n, p):
    return fact_order(2*n, p) - 2*fact_order(n, p)


def odd(n):
    return n // (n & -n)


@cache
def entries(k):
    return tuple(odd((factorial(2*a)//(2**a*factorial(a)))**2 * factorial(2*(k-a)))
                 for a in range(1, k+1))


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def prime_local():
    checked = 0
    for k in range(1, 33):
        vals = entries(k)
        bound = lcm(*vals)
        assert bound % odd(factorial(2*k)) == 0
        assert odd(factorial(2*k)*lcm(*range(1, 2*k+1))) % bound == 0
        w = 4*k + 3
        for p in filter(is_prime, range(3, 2*k)):
            for j in range(k):
                exponent = 2*w + 2
                n = (p**exponent + 2*j + 1)//2
                assert sum(order(n-i, p) for i in range(w)) <= carry(n, p)
                dp = max(0, 2*sum(order(n-i,p) for i in range(k))-carry(n-k,p))
                assert dp == order(vals[j], p)
                assert carry(n-k,p) == carry(k-1-j,p)
                if dp:
                    base = fact_order(w-k,p)-fact_order(k-1,p)
                    assert (2*n-2*j-1) % p**(base+dp) == 0
                checked += 1
    return checked


def genuine_endpoints():
    # The small exhaustive sample uses a smallest-prime-factor table and no floats.
    size = 180_000
    spf = list(range(size+1))
    for p in range(2, size+1):
        if spf[p] != p:
            continue
        for a in range(p*p, size+1, p):
            if spf[a] == a:
                spf[a] = p

    def factors(n):
        result = Counter()
        while n > 1:
            p = spf[n]
            result[p] += 1
            n //= p
        return result

    def summed(rows):
        result = Counter()
        for row in rows:
            result.update(row)
        return result

    def verify(n, w, k, factors_in_window):
        rows = summed(factors_in_window)
        if any(v > carry(n,p) for p,v in rows.items()):
            return 0, 0
        short = summed(factors_in_window[:k])
        d = {p:max(0,2*e-carry(n-k,p)) for p,e in short.items()}
        den = prod(p**e for p,e in d.items())
        if (n,w,k) == (127132092690,6,2):
            assert den == 9 and den == lcm(*entries(k))
        assert lcm(*entries(k)) % den == 0
        for p,dp in d.items():
            if dp:
                b = fact_order(w-k,p)-fact_order(k-1,p)
                js = [j for j in range(k) if (2*n-2*j-1) % p**(b+dp) == 0]
                assert len(js) == 1 and p != 2
                assert all(order(n-i,p)==order(abs(2*js[0]+1-2*i),p) for i in range(k))
        return 1, int(den != 1)

    counts = Counter()
    recent = []
    for n in range(1, size+1):
        recent.insert(0, factors(n))
        if len(recent)>9:
            recent.pop()
        for k in (1,2,3):
            if 3*k<=n:
                a,b = verify(n,3*k,k,recent[:3*k])
                counts['ordinary'] += a
                counts['nontrivial'] += b
    # Earlier witnesses include Salofe's width eighteen. The last width-six
    # endpoint was found by requiring a carry-free ternary expansion at n-2.
    from sympy import factorint
    for n,w in ((138064100,6),(48499531254,6),(1235485629,6),
                (7939455977474,6),(250355979549,6),(70020105129170771310930252,18),
                (127132092690,6)):
        rows = [factorint(n-i) for i in range(w)]
        for k in range(1, w//3+1):
            a,b = verify(n,w,k,rows)
            assert a
            counts['supplied'] += a
            counts['nontrivial'] += b
    return dict(counts)


if __name__ == '__main__':
    print('Single-prime sharpness checks', prime_local())
    print('Simultaneous ordinary checks', genuine_endpoints())
