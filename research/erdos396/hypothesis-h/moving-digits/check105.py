"""Verify the eight exact monic divisions for the denominator-seven seed."""
from functools import cache


def trimmed(coefficients):
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients or [0]


def add(left, right):
    output = [0] * max(len(left), len(right))
    for index, value in enumerate(left):
        output[index] += value
    for index, value in enumerate(right):
        output[index] += value
    return trimmed(output)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trimmed(result)


def divide(dividend, divisor):
    assert divisor[-1] == 1
    remainder = list(dividend)
    quotient = [0] * max(0, len(dividend) - len(divisor) + 1)
    for index in reversed(range(len(quotient))):
        quotient[index] = remainder[index + len(divisor) - 1]
        for j, value in enumerate(divisor):
            remainder[index + j] -= quotient[index] * value
    quotient, remainder = trimmed(quotient), trimmed(remainder)
    assert add(multiply(quotient, divisor), remainder) == dividend
    assert remainder == [0] or len(remainder) < len(divisor)
    return quotient, remainder


@cache
def row(h):
    result = [1] + [0] * (h - 1) + [1]
    for divisor in range(1, h):
        if h % divisor == 0:
            result, remainder = divide(result, row(divisor))
            assert remainder == [0]
    return result


def evaluate(poly, x):
    result = 0
    for coefficient in reversed(poly):
        result = result * x + coefficient
    return result


def main():
    data = (
        (1, 3, 0, 2, -5460),
        (3, 3, 0, 5, -1785),
        (5, 3, 0, 10, -210),
        (7, 2, 5, 7, 15),
        (15, 3, 0, 23, -378),
        (21, 3, 0, 35, -30),
        (35, 2, 5, 35, 3),
        (105, 2, 6, 95, 3),
    )
    numerator = [1] + [0] * 104 + [1]
    assert (3 ** 105 + 1) % 7 == 0
    for h, k, phase, degree, lead in data:
        divisor = [1]
        for _ in range(k):
            divisor = multiply(divisor, row(h))
        quotient, remainder = divide(numerator, divisor)
        assert (len(remainder) - 1, remainder[-1]) == (degree, lead)
        assert -4 * evaluate(remainder, 3) % 7 == phase
        classes = (1,) if h % 7 == 0 else range(1, 7)
        for prime_class in classes:
            cofactor = evaluate(row(h), 3) * pow(prime_class, -1, 7) % 7
            assert 4 * cofactor**k * evaluate(quotient, 3) % 7 == phase
    assert evaluate(row(105), 3) % 7 == 1
    print('Verified 8 monic divisions, signs and all admissible prime classes.')


if __name__ == '__main__':
    main()
