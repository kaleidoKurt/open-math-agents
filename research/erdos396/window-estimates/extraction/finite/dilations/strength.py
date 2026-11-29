"""Check the exact power examples and the circle intervals for distinct slopes."""
from fractions import Fraction
from math import comb


def factors(n):
    divisor = 2
    while divisor * divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if exponent:
            yield divisor, exponent
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        yield n, 1


def exponent(n):
    def carries(p):
        q, count = p, 0
        while q <= 2*n:
            count += 2*(n % q) >= q
            q *= p
        return count
    return min(carries(p)//e for p, e in factors(n))


def high_low(a, b):
    if a < b:
        return 1 - high_low(b, a)
    assert a > b > 0
    lower = Fraction(1, 2*a)
    upper = min(Fraction(1, a), Fraction(1, 2*b))
    assert lower < upper
    return (lower + upper)/2


def main():
    half = Fraction(1, 2)
    for a in range(1, 65):
        for b in range(1, 65):
            if a == b:
                continue
            u = high_low(a, b)
            assert (a*u) % 1 > half and (b*u) % 1 < half
    for n, target in [(2, (1, 0, 1)), (715, (0, 0, 2)), (924, (2, 0, 1)),
                      (1683, (1, 2, 0)), (3795, (0, 1, 2))]:
        assert tuple(exponent(a*n) for a in (1, 2, 3)) == target
        for a, e in enumerate(target, 1):
            m = a*n
            value = comb(2*m, m)
            assert value % m**e == 0 and value % m**(e+1) != 0
        print(n, target)


if __name__ == "__main__":
    main()
