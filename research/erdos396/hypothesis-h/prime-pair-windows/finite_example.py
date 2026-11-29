"""Exact Kummer lower bounds on a t=2 middle site and its two linear factors."""

from math import prod


G = 165**2
P, Q = 55_843, 57_397
Z = 1 + 2 * P * Q
CENTER = (3, 23, 47, 67, 163, 181)
RIGHT = 50_081_573


def prime(n):
    d = 2
    while d * d <= n and n % d:
        d += 1
    return d * d > n


def digit_sum(n, r):
    if r == 2:
        return n.bit_count()
    blocks = [r**128]
    while blocks[-1] <= n:
        blocks.append(blocks[-1] ** 2)

    def below(value, depth):
        if depth == 0:
            total = 0
            while value:
                value, digit = divmod(value, r)
                total += digit
            return total
        high, low = divmod(value, blocks[depth - 1])
        return below(high, depth - 1) + below(low, depth - 1)

    return below(n, len(blocks) - 1)


def binomial_valuation(n, r):
    if r == 2:
        return n.bit_count()
    return (2 * digit_sum(n, r) - digit_sum(2 * n, r)) // (r - 1)


def low_carries(r, shift, levels=12):
    modulus = r**levels
    value = (pow(Z, G, modulus) + shift) % modulus
    result = []
    power = 1
    for level in range(1, levels + 1):
        power *= r
        if 2 * (value % power) >= power:
            result.append(level)
    return result


def main():
    assert all(prime(n) for n in (*CENTER, P, Q, RIGHT))
    assert prod(CENTER) == Z and 2**7 * RIGHT == Z + 1
    x = Z**G
    print(f'G={G} p={P} q={Q} z={Z} X.bit_length()={x.bit_length()}')
    print('r, valuation at X+1, valuation at X-2, required exponents')
    for r in CENTER:
        vplus = binomial_valuation(x + 1, r)
        vminus = binomial_valuation(x - 2, r)
        assert vplus >= G and vminus >= 2 * G
        print(r, vplus, vminus, (G, 2 * G), flush=True)
    # G is odd, hence v2(W)=v2(z-1)+v2(z+1)=1+7.
    assert min((x + 1).bit_count() - 8, (x - 2).bit_count() - 16) >= 0
    print(2, (x + 1).bit_count(), (x - 2).bit_count(), (8, 16))
    # Each of these primes exceeds G and divides one signed site exactly once.
    for r in (P, Q, RIGHT):
        a, b = low_carries(r, 1), low_carries(r, -2)
        assert len(a) >= 1 and len(b) >= 2
        print(r, a, b, (1, 2))


if __name__ == '__main__':
    main()
