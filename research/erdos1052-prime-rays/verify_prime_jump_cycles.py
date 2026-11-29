"""Recompute the five cycles for the prime-chain sieve with multipliers 8 and 128."""
from math import gcd, prod


def recurrent_residues(primes, jumps):
    modulus = prod(primes)
    multipliers = [2**jump for jump in jumps]
    inverses = [pow(multiplier, -1, modulus) for multiplier in multipliers]
    live = {value for value in range(modulus) if gcd(value, modulus) == 1}
    rounds = 0
    while True:
        following = set()
        for value in live:
            has_successor = any((m * value - 1) % modulus in live for m in multipliers)
            has_predecessor = any((m * (value + 1)) % modulus in live for m in inverses)
            if has_successor and has_predecessor:
                following.add(value)
        if following == live:
            return modulus, live, rounds
        rounds += 1
        live = following


def cycles(modulus, live, jumps):
    next_step = {}
    for value in live:
        choices = [(jump, (2**jump * value - 1) % modulus) for jump in jumps]
        permitted = [(jump, dest) for jump, dest in choices if dest in live]
        assert len(permitted) == 1, (value, permitted)
        next_step[value] = permitted[0]
    assert {dest for _, dest in next_step.values()} == live
    remaining = set(live)
    result = {}
    while remaining:
        start = min(remaining)
        value = start
        word = []
        while value in remaining:
            remaining.remove(value)
            jump, value = next_step[value]
            word.append(jump)
        assert value == start
        result[start] = word
    return result


if __name__ == "__main__":
    jumps = (3, 7)
    modulus, live, rounds = recurrent_residues((7, 11, 13, 17, 19), jumps)
    expected = {6140: [7]*8, 17008: [7]*24, 87650: [7]*3,
                155642: [3, 7, 3], 272406: [7]}
    actual = cycles(modulus, live, jumps)
    assert (modulus, len(live), rounds) == (323323, 39, 116)
    assert actual == expected
    assert (2**7) % 127 == 1
    assert 8 * (128 * (8 * 0 - 1) - 1) - 1 == -1033
    assert (2**13) % 8191 == 1 and gcd(1033, 8191) == 1
    assert 2*rounds + 3*8191 + 2 < 25000
    print(f"{modulus} residues, {rounds} deletion rounds, {len(live)} survivors")
    for start, word in actual.items():
        print(start, word)
