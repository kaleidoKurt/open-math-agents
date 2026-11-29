"""Integer checks for the width-18 seed and its least aligned dilations."""

from math import factorial, gcd, isqrt, prod


SEED = 70020105129170771310930252
WIDTH = 19
FATAL_PRIME = 86489619520057841429643942288017

# Lucas witnesses, with complete factorizations of each candidate minus one.
LUCAS = {
    86489619520057841429643942288017: (3, {2: 4, 5405601220003615089352746393001: 1}),
    5405601220003615089352746393001: (11, {2: 3, 3: 7, 5: 3, 2333: 1, 34963: 1, 30302034750240541: 1}),
    30302034750240541: (6, {2: 2, 3: 1, 5: 1, 7: 1, 72147701786287: 1}),
    72147701786287: (3, {2: 1, 3: 1, 7: 1, 29: 1, 59234566327: 1}),
    59234566327: (3, {2: 1, 3: 1, 13: 1, 19: 1, 113: 1, 353711: 1}),
    353711: (13, {2: 1, 5: 1, 7: 1, 31: 1, 163: 1}),
    34963: (2, {2: 1, 3: 1, 5827: 1}),
    5827: (2, {2: 1, 3: 1, 971: 1}),
    2333: (2, {2: 2, 11: 1, 53: 1}),
}


def certify_prime(p):
    if p < 1000:
        assert p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        return
    generator, factors = LUCAS[p]
    assert prod(q**e for q, e in factors.items()) == p - 1
    assert pow(generator, p - 1, p) == 1
    for q in factors:
        certify_prime(q)
        assert gcd(pow(generator, (p - 1) // q, p) - 1, p) == 1


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def binomial_valuation(n, p):
    total = 0
    power = p
    while power <= 2 * n:
        total += (2 * n) // power - 2 * (n // power)
        power *= p
    return total


small_primes = [2, 3, 5, 7, 11, 13, 17, 19]
modulus = factorial(WIDTH) * prod(p for p in small_primes if p > WIDTH // 2)
reduced_modulus = modulus // gcd(modulus, SEED + 1)
naive = (SEED + 1) * reduced_modulus - 1
assert modulus == 5618665542783541248000
assert gcd(modulus, SEED + 1) == 17
assert naive == 23142326587726641903311038109090059557445631999
assert (naive + 1) % modulus == 0
assert (SEED - 16) % 23 == 0 and (naive - 16) % 23 != 0
certify_prime(FATAL_PRIME)
assert naive - 3 == 267573458134588 * FATAL_PRIME
assert FATAL_PRIME**2 > 2 * naive
assert valuation(naive - 3, FATAL_PRIME) == 1
assert binomial_valuation(naive, FATAL_PRIME) == 0

old_window = prod(SEED - i for i in range(WIDTH - 1))
small_part = prod(p**valuation(old_window, p) for p in small_primes)
retained = old_window // small_part
assert small_part == 28100018194440192000000
assert len(str(retained)) == 443
assert gcd(retained, modulus * (SEED + 1)) == 1
assert retained > WIDTH + 4 * WIDTH * (WIDTH * SEED) ** 2

translate_index = (-(SEED + 1) * pow(retained, -1, modulus)) % modulus
translated = SEED + retained * translate_index
assert translate_index == 2261835039141508333859
assert (translated + 1) % modulus == 0
assert len(str(translated)) == 465

dilation_index = -pow(retained, -1, reduced_modulus) % reduced_modulus
first_dilation = 1 + retained * dilation_index
dilated = (SEED + 1) * first_dilation - 1
assert dilation_index == 144408689208894790703
assert (first_dilation - 1) % retained == 0
assert (dilated + 1) % modulus == 0
assert len(str(dilated)) == 489

print("The least alignment multiplier fails at offset 3 by a certified prime.")
print("Preserving all old prime powers gives a 465-digit first translate and a 489-digit first dilation.")
