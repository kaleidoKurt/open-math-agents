"""Exact root-field tests for the two square conditions over the pentagonal pencil."""

from math import gcd, isqrt


def square(z):
    return z >= 0 and isqrt(z) ** 2 == z


def square_class(n):
    assert n > 0
    result = 1
    p = 2
    while p * p <= n:
        odd = False
        while n % p == 0:
            n //= p
            odd = not odd
        if odd:
            result *= p
        p += 1
    return result * n


def candidate_rows(shift, j0, coeff):
    out = set()
    for i in range(19):
        d = 1 + 24 * (i - shift)
        m = i - j0
        if any(map(square, (d, coeff * m, coeff * m * d, -24 * m))):
            out.add(i)
    return out


def exact_rows(shift, s, a, b):
    out = set()
    for i in range(19):
        d = 1 + 24 * (i - shift)
        if square(d) or square(a * b * (d - s*s)) or square(a * b * (d - s*s) * d):
            out.add(i)
            continue
        if square(s*s - d):
            root = isqrt(s*s-d)
            if any(square(2 * scale * (offset + sign * root))
                   for scale, offset in ((a, s), (b, -s)) for sign in (-1, 1)):
                out.add(i)
    return out


def split_half_fibers(shift, s, a, b):
    roots = []
    for i in range(19):
        d = 1 + 24 * (i - shift)
        if not square(d):
            continue
        for r in (-isqrt(d), isqrt(d)):
            if any(map(square, (a * (r+s), b * (r-s), a*b*(r*r-s*s)))):
                roots.append(r)
    return roots


def local_seed(s, a, b):
    for u in range(1, 201):
        nv = a * u*u - 2*s
        if nv >= 0 and nv % b == 0 and square(nv//b) and gcd(a*u*u-s, 6) == 1:
            return u, isqrt(nv//b)
    return None


def obstructing_modulus(s, a, b):
    for modulus in (8, 9, 16, 27, 25, 49, 121, 169, 289, 361):
        us = {a * u*u % modulus for u in range(modulus) if gcd(a*u*u-s, gcd(6, modulus)) == 1}
        vs = {(2*s + b*v*v) % modulus for v in range(modulus)}
        if us.isdisjoint(vs):
            return modulus
    return None


def main():
    for shift in range(4):
        max_bound, max_relaxed, max_actual = 0, 0, 0
        best = []
        for j0 in range(19):
            d0 = 1 + 24 * (j0 - shift)
            if not square(d0):
                continue
            s = isqrt(d0)
            max_bound = max(max_bound, len(candidate_rows(shift, j0, 1)))
            coeffs = {1}
            for i in range(19):
                d = 1 + 24*(i-shift)
                for t in (i-j0, (i-j0)*d):
                    if t > 0:
                        coeffs.add(square_class(t))
            max_relaxed = max(max_relaxed, max(len(candidate_rows(shift, j0, q)) for q in coeffs if q != 6))
            for g in range(1,s+1):
                if s%g or square_class(g) != g:
                    continue
                for h in (1,2,3,6):
                    a,b = g*h,g*(6//h)
                    seed = local_seed(s,a,b)
                    if seed is None:
                        assert obstructing_modulus(s,a,b), (s,a,b)
                        continue
                    rows = exact_rows(shift,s,a,b)
                    if len(rows) > max_actual:
                        max_actual = len(rows)
                        best = []
                    if len(rows) == max_actual:
                        roots = split_half_fibers(shift,s,a,b)
                        best.append((s,a,b,seed,len(roots)))
        print('translate, square upper bound, all squareclass upper bound, realizable maximum:',
              shift,max_bound,max_relaxed,max_actual)
        print('maximizing (s,a,b,seed,quarter-size halves):',best)
    assert exact_rows(0,7,14,21) == {0,1,2,3,5,6,7,11,12,15,18}
    assert split_half_fibers(0,7,14,21) == [-7,7]
    assert exact_rows(1,1,2,3) == {1,2,3,5,6,8,10,13,16,17}
    assert split_half_fibers(1,1,2,3) == [-1,1,-5,5,7,13,17]


if __name__ == '__main__':
    main()
