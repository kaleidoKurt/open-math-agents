"""Replay the 16,384 cubic parameters using integer valuations."""
from collections import Counter
from functools import lru_cache
from itertools import count
from math import gcd, prod

BASES = (2,3,5,7,11,13,17,19,23,29,31,37)


def prime(n):
    assert 1 < n < 2**64
    for p in BASES:
        if n % p == 0:
            return n == p
    d = n-1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in BASES:
        v = pow(a, d, n)
        if v in (1, n-1):
            continue
        for _ in range(s-1):
            v = v*v % n
            if v == n-1:
                break
        else:
            return False
    return True


def split(n):
    for c in count(1):
        x = y = 2
        divisor = 1
        while divisor == 1:
            x = (x*x+c) % n
            y = (y*y+c) % n
            y = (y*y+c) % n
            divisor = gcd(x-y, n)
        if divisor != n:
            return divisor


@lru_cache(maxsize=32768)
def factors(n):
    if n == 1:
        return ()
    for p in BASES:
        if n % p == 0:
            return (p,) + factors(n//p)
    if prime(n):
        return (n,)
    p = split(n)
    return factors(p) + factors(n//p)


def factorial_valuation(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def passes(n, demand, exponent):
    return all(factorial_valuation(2*n,p)-2*factorial_valuation(n,p) >= exponent*v
               for p,v in demand.items())


def sample(start, stop):
    counts = [0,0,0]
    endpoints = []
    for t in range(start,stop):
        m = 83 + 120*t
        q, rem = divmod(m**3-49*m, 120)
        assert rem == 0
        n = q-2
        rows = [(m+3,m+5,m-8),(m,m-7,m+7),(m-3,m-5,m+8)]
        whole = Counter()
        for i,row in enumerate(rows,1):
            assert prod(row) == 120*(n+i)
            fs = Counter(p for v in row for p in factors(v))
            fs.subtract(factors(120))
            assert all(v >= 0 for v in fs.values())
            whole.update(+fs)
        triple = passes(n,whole,2)
        additional = Counter(factors(n+4))
        assert prod(p**v for p,v in additional.items()) == n+4
        fourth_alone = passes(n+4,additional,1)
        full = triple and passes(n,whole+additional,2)
        for i,indicator in enumerate((triple,fourth_alone,full)):
            counts[i] += indicator
        if full:
            endpoints.append(n)
    return counts, endpoints[0], endpoints[-1]


if __name__ == "__main__":
    first = sample(0,8192)
    second = sample(8192,16384)
    assert first == ([5543,717,488],9454793,7731506964776935)
    assert second == ([5730,781,533],7932995914154595,63293512709999569)
    print(first,second)
