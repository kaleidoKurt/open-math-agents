"""Check the binary margins, prime transport, and exact no-carry counts."""
from math import isqrt


def primes_through(bound):
    return [p for p in range(2, bound + 1)
            if all(p % j for j in range(2, isqrt(p) + 1))]


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def coefficient_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def factorial_margins(n, width, p):
    demand = factorial_valuation(n, p) - factorial_valuation(n - width, p)
    return (coefficient_valuation(n, p) - demand,
            factorial_valuation(2 * (n - width), p) - 2 * factorial_valuation(n, p))


def no_carry_prefix(n, p):
    """Count q in [0,n] for which adding q to itself causes no base-p carry."""
    if n < 0:
        return 0
    digits = []
    while n:
        n, digit = divmod(n, p)
        digits.append(digit)
    choices = (p + 1) // 2
    count = 0
    for position, digit in reversed(list(enumerate(digits))):
        count += min(choices, digit) * choices ** position
        if digit >= choices:
            return count
    return count + 1


def check_binary():
    for n in (*range(512, 4097), *range(65536, 131073, 127)):
        maxima = [0, 0]
        for d in range(2 * n.bit_length() + 1):
            digits, shifted = n.bit_count(), (n - d).bit_count()
            expected = (2 * digits - shifted - d, 2 * digits - shifted - 2 * d)
            margins = factorial_margins(n, d, 2)
            assert margins == expected
            for j, margin in enumerate(margins):
                if margin >= 0:
                    assert d == 0 or maxima[j] == d - 1
                    maxima[j] = d
        assert max(maxima) < 2 * n.bit_length()


def check_moving(x, width, prime_bound):
    prime_list = [p for p in primes_through(prime_bound) if p > 2 * width]
    actual_total = no_carry_total = repeat_adjustment = 0
    for p in prime_list:
        independent_count = 0
        repeated_extra = 0
        direct_count = 0
        for i in range(width):
            independent_count += (no_carry_prefix((2*x - i) // p, p)
                                  - no_carry_prefix((x - i) // p, p))
            for q in range((x - i) // p + 1, (2*x - i) // p + 1):
                site = q * p
                n = site + i
                ordinary, squared = factorial_margins(n, width, p)
                assert ordinary == squared
                valuation = factorial_valuation(site, p) - factorial_valuation(site - 1, p)
                assert ordinary == coefficient_valuation(site, p) - valuation
                direct_count += ordinary < 0
                if q % p == 0 and 0 < coefficient_valuation(site, p) < valuation:
                    repeated_extra += 1
        assert independent_count + repeated_extra == direct_count
        actual_total += direct_count
        no_carry_total += independent_count
        repeat_adjustment += repeated_extra
    print(f"({x}, {2*x}], width {width}, {prime_list[0]} <= p <= {prime_list[-1]}: "
          f"{actual_total} failing (endpoint, prime) pairs, "
          f"{no_carry_total} zero-carry pairs, {repeat_adjustment} additional repeated factors")


if __name__ == "__main__":
    check_binary()
    check_moving(4096, 6, 251)
    check_moving(65536, 11, 317)

