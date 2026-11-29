"""Verify the local descent obstructions and the two good reductions."""
from math import gcd, isqrt


def squarefree(n):
    return all(n % (p * p) for p in range(2, isqrt(n) + 1))


def check_descent(a, b, positive, allowed, obstacles):
    candidates = {d for d in range(1, abs(b) + 1) if b % d == 0 and squarefree(d)}
    if not positive:
        candidates |= {-d for d in candidates}
    assert candidates == allowed | set(obstacles)
    for d, modulus in obstacles.items():
        values = {z * z % modulus for z in range(modulus)}
        for z in range(modulus):
            assert (d * z**4 + a * z*z + b//d) % modulus not in values
            assert (d + a * z*z + (b//d)*z**4) % modulus not in values


def point_count(p, a=30, b=-648):
    assert gcd(p, 16*b*b*(a*a - 4*b)) == 1
    return 1 + sum((y*y - x*(x*x + a*x + b)) % p == 0
                   for x in range(p) for y in range(p))


if __name__ == "__main__":
    check_descent(30, -648, False, {1, -2}, {-6:81, -3:64, -1:64, 2:32, 3:81, 6:32})
    check_descent(-60, 3492, True, {1, 97}, {2:16, 3:16, 6:9, 194:16, 291:16, 582:9})
    assert point_count(5) == 2 and point_count(7) == 6
    check_descent(55, 81, False, {1, -3}, {-1:8, 3:8})
    assert 55**2-4*81 == 37*73
    assert point_count(5,55,81) == 4 and point_count(7,55,81) == 12
    assert (-3)*((-3)**2 + 55*(-3) + 81) == 15**2
    for x in (9,-9):
        y2=x*(x*x+55*x+81)
        assert y2 >= 0 and isqrt(y2)**2 != y2
    print("The obstruction has rank zero and two rational points. The splitting curve has rank one.")
