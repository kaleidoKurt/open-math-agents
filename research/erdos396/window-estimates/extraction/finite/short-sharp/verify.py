"""Check exact local progressions and a deterministic two-digit cover."""

from math import isqrt
from random import Random


def primes_through(bound):
    return [
        p for p in range(2, bound + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def factorial_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def central_order(n, p):
    return factorial_order(2 * n, p) - 2 * factorial_order(n, p)


def digit_length(n, p):
    digits = 0
    while n:
        n //= p
        digits += 1
    return digits


def binary_digit_representative(residue, p, modulus):
    """Find a nonnegative base-p 0/1-digit representative modulo modulus."""
    residue %= modulus
    mask = (1 << modulus) - 1
    reachable = [1]
    powers = []
    step = 1
    while not ((reachable[-1] >> residue) & 1):
        old = reachable[-1]
        translated = ((old << step) & mask) | (old >> (modulus - step))
        reachable.append(old | translated)
        powers.append(step)
        step = step * p % modulus
    value = 0
    for i in reversed(range(len(powers))):
        if not ((reachable[i] >> residue) & 1):
            value += p**i
            residue = (residue - powers[i]) % modulus
    assert residue == 0
    return value


def actual_example(L, p, cutoff):
    M = 3 * L - 2
    j = (p + 1) // 2
    h = (p * p + 1) // 2
    assert j < L and j + p < M <= j + 2 * p and p >= 5

    ancillary = [q for q in primes_through(cutoff) if q != p]
    Q = 1
    for q in ancillary:
        exponent = max(factorial_order(M, q), digit_length(M, q))
        Q *= q**exponent

    target = (-1 - h) * pow(p * p, -1, Q) % Q
    B = binary_digit_representative(target, p, Q)
    # A block beginning with 1 which vanishes modulo Q.
    high = 1 + p * binary_digit_representative(-pow(p, -1, Q), p, Q)
    D = p**digit_length(B, p) * high
    start, step = h + p * p * B, p * p * D

    for i in range(j):
        n = start + i * step
        assert n >= M
        for q in [p] + ancillary:
            need = factorial_order(n, q) - factorial_order(n - M, q)
            assert central_order(n, q) >= need
        assert (n - j) % p == 0 and (n - j) % (p * p) != 0
        assert central_order(n - j, p) == 0
    print(f"L={L}, M={M}, p={p}, cutoff={cutoff}, length={j}")
    print(f"  start={start}, step={step}")


def verify_cover(L):
    H = L * L
    rng = Random(396)
    primes = [p for p in primes_through(7 * L // 4) if 3 * L < 2 * p]
    records = [(p, rng.randrange(p * p)) for p in primes]
    intervals = []
    for p, b in records:
        m = (p - 1) // 2
        assert (p + 1) // 2 < L
        # In every block i+b=vp,...,vp+p-1, the quotient and
        # remainder must both have digit at most m modulo p.
        for v in range(b // p, (b + H - 1) // p + 1):
            if v % p > m:
                continue
            lo = max(0, v * p - b)
            hi = min(H, v * p + m + 1 - b)
            if lo < hi:
                for i in (lo, hi - 1):
                    x = (i + b) % (p * p)
                    assert x % p <= m and x // p <= m
                intervals.append((lo, hi))
    reached = 0
    for lo, hi in sorted(intervals):
        if lo > reached:
            break
        reached = max(reached, hi)
    assert reached == H
    print(f"L={L}, {len(records)} primes cover all {H} "
          f"indices with two prescribed digits.")


if __name__ == "__main__":
    actual_example(4, 5, 7)
    actual_example(8, 13, 2)
    verify_cover(4096)
