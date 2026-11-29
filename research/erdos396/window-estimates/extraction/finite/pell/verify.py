"""Exact finite checks for the Pell coordinate proof, using the standard library."""
from math import gcd, isqrt, prod


def square(a):
    return a >= 0 and isqrt(a)**2 == a


def square_in_k(a):
    return square(a) or square(2*a)


def squareclass_rank(a, b):
    if square_in_k(a) and square_in_k(b):
        return 0
    if any(square_in_k(t) for t in (a, b, a*b)):
        return 1
    return 2


def fiber_degrees(j):
    d = 24*j-23
    if square(d):
        degrees = []
        for x in (isqrt(d), -isqrt(d)):
            degree = 2**squareclass_rank(257+8*x, 77+4*x)
            degrees.extend([degree]*(4//degree))
        return sorted(degrees)

    assert not square_in_k(d)
    a, b = 257**2-64*d, 77**2-16*d
    assert prod((2, d, a, b)) % 103
    if j in (4, 11):
        if j == 4:
            assert d+4 == 77 and 2*2 == 4
            norm = a
        else:
            assert d+16 == 257 and 2*4 == 8
            norm = b
        assert not square_in_k(norm) and not square(d*norm)
        return [4, 4]

    assert all(not square_in_k(t) and not square(d*t) for t in (a, b, a*b))
    return [8]


def exact_carries(n, p):
    k = 0
    q = p
    while q <= 2*n:
        k += 2*(n % q) >= q
        q *= p
    return k


def check_prime(q):
    lucas = {
        2137960114086314803331: (2, {2: 1, 5: 1, 66410651: 1, 3219303051383: 1}),
        66410651: (2, {2: 1, 5: 2, 1328213: 1}),
        1328213: (2, {2: 2, 332053: 1}),
        332053: (2, {2: 2, 3: 1, 7: 1, 59: 1, 67: 1}),
        3219303051383: (5, {2: 1, 11: 2, 59: 1, 225472969: 1}),
        225472969: (13, {2: 3, 3: 2, 7: 1, 37: 1, 107: 1, 113: 1}),
    }
    if q <= 113:
        assert q >= 2 and all(q % s for s in range(2, isqrt(q)+1))
        return
    base, factors = lucas[q]
    assert prod(r**e for r, e in factors.items()) == q-1
    assert pow(base, q-1, q) == 1
    for r in factors:
        check_prime(r)
        assert gcd(pow(base, (q-1)//r, q)-1, q) == 1


def check_orbit():
    y, z = 21, 13
    orbit_mod_96 = set()
    while (y, z) not in orbit_mod_96:
        orbit_mod_96.add((y, z))
        assert (z*z-77) % 4 == 0
        x = (z*z-77)//4
        for c, w, wanted in [(2, z, (4, 0)), (4, y, (0, 12))]:
            assert tuple((x+c+s*w)**2 % 24 for s in (1, -1)) == wanted
        y, z = (577*y+816*z) % 96, (408*y+577*z) % 96
    assert (y, z) == (21, 13)
    y, z = 21, 13
    for _ in range(2):
        y, z = 577*y+816*z, 408*y+577*z
    x = (z*z-77)//4
    n = (x*x+23)//24
    assert n == 307925883428033326598047373
    examples = [(4, 1, 42983207158519, 0), (4, -1, 28541293901, 0),
                (11, -1, 14327728258133, 1)]
    for j, s, p, carries in examples:
        assert all(p % q for q in range(2, isqrt(p)+1))
        c, w = (2, z) if j == 4 else (4, y)
        g = c+s*w
        assert (x+g) % p == 0 and (n-j) % p**2 != 0 and p**3 > 2*n
        h = (x+g)//p
        e = 23-2*x*g-g*g
        assert 24*n == h*h*p*p+e
        assert 2*(n % (p*p))//(p*p) == carries == exact_carries(n, p)
        print('iteration 2, offset', j, 'sign', s, 'prime', p, 'carries', carries)

    for _ in range(3):
        y, z = 577*y+816*z, 408*y+577*z
    x = (z*z-77)//4
    n = (x*x+23)//24
    p = 2137960114086314803331
    check_prime(p)
    assert x+4+y == 94964659716*p
    assert (n-11) % p == 0 and (n-11) % (p*p) != 0
    assert p**3 > 2*n and p**8 < 864*n**3
    assert exact_carries(n, p) == 0
    print('iteration 5, offset 11, prime', p, 'demand 1, carries 0')


if __name__ == '__main__':
    from sys import argv
    if '--symbolic' in argv:
        import sympy as sp
        u = sp.symbols('u')
        f = u**4-822*u**2+103**2
    for j in range(19):
        degrees = fiber_degrees(j)
        if '--symbolic' in argv:
            polynomial = f*f-1024*(24*j-23)*u**4
            _, factors = sp.factor_list(polynomial, extension=sp.sqrt(2))
            assert sorted(sp.degree(g, u) for g, e in factors for _ in range(e)) == degrees
        print(j, degrees)
    assert 2**4*864 == 24**3
    assert 4**8 > (5**4*24**3)//4**4
    check_orbit()
