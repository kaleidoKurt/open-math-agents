"""Finite-field Mordell-Weil sieve for a square of F97 on the fixed 193 orbit."""
from fractions import Fraction
from math import gcd, isqrt

A = 517789
B = 6570**2 * 97
DEN = 72502724
CON = 1177191677
X = Fraction(35405) * Fraction(84, 79)**2
Y = 73 * X * Fraction(12331, 1106)


def reduce_fraction(q, p):
    return q.numerator * pow(q.denominator, -1, p) % p


def add_mod(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    z, w = Q
    if x == z and (y + w) % p == 0:
        return None
    if x == z:
        slope = (3*x*x + 2*A*x + B) * pow(2*y, -1, p) % p
    else:
        slope = (w-y) * pow(z-x, -1, p) % p
    t = (slope*slope - A - x - z) % p
    return t, (slope * (x-t) - y) % p


def allowed(p):
    point = reduce_fraction(X, p), reduce_fraction(Y, p)
    q = None
    accepted = []
    while True:
        if q is None or q[0] == 0:
            good = True  # h has a pole, so no obstruction is asserted
        else:
            h = q[1] * pow(73*q[0], -1, p) % p
            target = (CON + DEN*h) * pow(193, -1, p) % p
            good = target == 0 or pow(target, (p-1)//2, p) == 1
        accepted.append(good)
        q = add_mod(q, point, p)
        if q is None:
            return accepted


def curve_order(p):
    return 1 + sum(1 + (0 if y == 0 else 1 if pow(y, (p-1)//2, p) == 1 else -1)
                   for x in range(p) for y in [(x**3 + A*x*x + B*x) % p])


if __name__ == "__main__":
    bound = 1_000_000
    candidates = range(-bound, bound+1)
    torsion_multiple = 0
    for p in range(3, 3000):
        if any(p % k == 0 for k in range(2, isqrt(p)+1)):
            continue
        if A*A*B == 0 or (B*(A*A-4*B)*73*193*DEN*X.denominator*Y.denominator) % p == 0:
            continue
        if torsion_multiple != 2:
            order = curve_order(p)
            torsion_multiple = gcd(torsion_multiple, order)
            print("good reduction", p, "order", order, "gcd", torsion_multiple)
        residues = allowed(p)
        candidates = [n for n in candidates if residues[n % len(residues)]]
        if len(candidates) < 10 or p == 101:
            print("sieved through", p, "surviving indices", candidates if len(candidates) < 10 else len(candidates))
        if len(candidates) == 1 and torsion_multiple == 2:
            break
    assert candidates == [0]
    assert torsion_multiple == 2
