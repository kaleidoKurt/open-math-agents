"""Independent Legendre check of the reported runs and the initial segmented sieve."""
from math import comb


def factors(n):
    p = 3
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 2
    if n > 1:
        yield n, 1


def factorial_valuation(n, p):
    out = 0
    while n:
        n //= p
        out += n
    return out


def ledger(b):
    return [(p, e, factorial_valuation(2*b, p) - 2*factorial_valuation(b, p))
            for p, e in factors(2*b+1)]


def good(b):
    return all(k >= e for _, e, k in ledger(b))


for b in range(1, 2001):
    assert good(b) == (comb(2*b, b) % (2*b+1) == 0)
starts = (97, 1291, 20168, 200570, 479394, 22893174, 39740274, 261871113, 722507631)
for length, start in enumerate(starts, 1):
    assert all(good(b) for b in range(start, start+length))
    assert not good(start-1) and not good(start+length)
    print(length, start, [ledger(b) for b in range(start, start+length)])
