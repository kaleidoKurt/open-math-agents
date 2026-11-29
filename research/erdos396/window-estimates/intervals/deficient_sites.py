"""Independently check exact prime-deficiency counts with integer arithmetic."""
def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def deficient(n, p):
    assert n > 0
    exponent = 0
    unit = n
    while unit % p == 0:
        unit //= p
        exponent += 1
    return exponent > factorial_valuation(2*n, p) - 2*factorial_valuation(n, p)


def expand_fraction(numerator, denominator, order):
    assert denominator[0] == 1
    result = []
    for d in range(order + 1):
        coefficient = numerator[d] if d < len(numerator) else 0
        for j in range(1, min(d + 1, len(denominator))):
            coefficient -= denominator[j]*result[d-j]
        result.append(coefficient)
    return result


def theoretical_counts(p, order):
    if p == 2:
        # z^3 / [(1-z)(1-z-z^2)].
        return expand_fraction([0, 0, 0, 1], [1, -2, 0, 1], order)
    b = (p-1)//2
    # b z^2(1+2z) / [(1-z)(1-bz-pz^2)].
    return expand_fraction([0, 0, b, 2*b], [1, -b-1, b-p, p], order)


def arithmetic_counts(p, order):
    count = 0
    result = [0]
    for d in range(1, order + 1):
        for n in range(p**(d-1), p**d):
            if n % p == 0:
                count += deficient(n, p)
        result.append(count)
    return result


if __name__ == "__main__":
    cases = [(2, 18), (3, 11), (5, 8), (7, 6), (11, 5), (13, 5), (17, 4), (19, 4)]
    for p, order in cases:
        observed = arithmetic_counts(p, order)
        assert observed == theoretical_counts(p, order), (p, observed)
        print(f"p={p:2d} through {p}^{order:2d}: {observed[-1]:7d} deficient sites")
    fib = [0, 1]
    for _ in range(98):
        fib.append(fib[-2]+fib[-1])
    assert theoretical_counts(2, 99)[1:] == [f-1 for f in fib[1:]]
    sites = sum(p**order - 1 for p, order in cases)
    print(f"Verified {sites:,} positive integer/prime pairs and the first 99 Fibonacci formulas.")
