"""Exact prime certificates and Kummer counts for the Pell examples."""

from functools import cache
from math import gcd, isqrt, prod


def pell(index):
    u, w = 1, 0
    for _ in range(index):
        u, w = 5 * u + 24 * w, u + 5 * w
    assert u * u - 24 * w * w == 1
    return u, w


def valuation(value, prime):
    assert value > 0
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    return exponent


def carry_bits(value, prime):
    bits = []
    carry = 0
    while value:
        value, digit = divmod(value, prime)
        carry = (2 * digit + carry) // prime
        bits.append(carry)
    return bits


p39 = 1887075938450029700369661779912868473503
p43 = 2611713098814841105311611903399409967328153
p49 = 1243906714703532521637814517351070979239052710841
pocklington = {
    p39: [15534291788467, 720212356079],
    p43: [p39],
    p49: [p43],
}


@cache
def prove_prime(prime):
    if prime in pocklington:
        factors = pocklington[prime]
        assert len(factors) == len(set(factors))
        known = prod(factors)
        assert (prime - 1) % known == 0 and known * known > prime
        for factor in factors:
            prove_prime(factor)
            assert pow(2, prime - 1, prime) == 1
            assert gcd(pow(2, (prime - 1) // factor, prime) - 1, prime) == 1
    else:
        assert 2 <= prime <= 15534291788467
        assert all(prime % d for d in range(2, isqrt(prime) + 1))


def finite_examples():
    base = {
        3: [2, 3**2, 5, 7, 11, 97],
        9: [2, 3**3, 5, 7, 11, 17, 19, 73, 97, 971, 12889],
        27: [2, 3**4, 5, 7, 11, 17, 19, 73, 97, 107, 163, 433, 971,
             2593, 7883, 12889, 17443, 115777, 741886080913],
    }
    for index, powers in base.items():
        square_root = 7 * pell(2 * index)[1]
        assert prod(powers) == square_root
        endpoint = 2 + square_root**2
        for power in powers:
            prime = 3 if power % 3 == 0 else power
            prove_prime(prime)
            assert prime**valuation(power, prime) == power
            assert sum(carry_bits(endpoint, prime)) >= 2 * valuation(square_root, prime)
        print(f"r = {index}, entire square passes, {len(powers)} distinct primes")

    w14 = pell(14)[1]
    for prime, expected in [(29, 7), (32117, 0)]:
        prove_prime(prime)
        assert prime % 24 == 5 and valuation(w14, prime) == 1
        assert all(pell(d)[1] % prime for d in (1, 2, 7))
        bits = carry_bits(49 * (w14 // prime) ** 2, prime)
        assert bits[:5] == [0] * 5
        assert sum(bits) == expected
        assert sum(carry_bits(2 + 49 * w14**2, prime)) == expected
        print(f"r = 7, primitive p = {prime}, carries = {expected}")

    prove_prime(p49)
    w162 = pell(162)[1]
    assert valuation(w162, p49) == 1
    assert sum(carry_bits(2 + 49 * w162**2, p49)) == 1
    print(f"r = 81, p = {p49}, square demand 2, carry supply 1")


if __name__ == "__main__":
    assert valuation(pell(2)[1], 2) == 1
    assert valuation(pell(3)[1], 3) == 2
    finite_examples()
