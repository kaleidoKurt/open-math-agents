"""Check short trace certificates, the dependent shifts, and ternary carry triples."""
from functools import cache
from itertools import product
from math import gcd, isqrt


def primes(n):
    sieve = bytearray([1]) * (n+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (n-p*p)//p)
    return [p for p in range(2, n+1) if sieve[p]]


def pell(m, modulus):
    a, b = 1, 0
    c, d = 5, 1
    while m:
        if m & 1:
            a, b = (a*c+24*b*d) % modulus, (a*d+b*c) % modulus
        c, d = (c*c+24*d*d) % modulus, (2*c*d) % modulus
        m //= 2
    return a, b


def factors(n):
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n != 1:
        yield n


def rank(p):
    chi = 1 if pow(24, (p-1)//2, p) == 1 else -1
    z = (p-chi)//2
    for q in factors(z):
        while z % q == 0 and pell(z//q, p)[1] == 0:
            z //= q
    u, v = pell(z, p)
    assert v == 0 and u in (1, p-1)
    return z, z if u == 1 else 2*z


def ceil_sqrt(n):
    return isqrt(n-1)+1


def relation(r, z, height):
    seen = {}
    # Ceil the short side as well so that the box contains more than 2z pairs.
    x_max = ceil_sqrt(2*z*height)
    y_max = ceil_sqrt((2*z+height-1)//height)
    for x in range(x_max+1):
        for y in range(y_max+1):
            key = (x+4*r*y) % (2*z)
            if key in seen:
                xx, yy = seen[key]
                return x-xx, y-yy
            seen[key] = (x, y)
    raise AssertionError("pigeonhole box failed")


@cache
def trace(m, num, den):
    # den^m S_m(num/den).
    a, b = 2, num
    for _ in range(m):
        a, b = b, num*b-den*den*a
    return a


def order(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def check():
    uv = [(1,0)]
    for _ in range(240):
        u, v = uv[-1]
        uv.append((5*u+24*v, u+5*v))
    endpoints = [2+49*uv[2*r][1]**2 for r in range(121)]
    for l in range(6):
        j = 2+49*uv[l][1]**2
        for r in range(max(1,l), 100):
            assert endpoints[r]-j == 49*uv[2*r-l][1]*uv[2*r+l][1]
    assert [2+49*v*v for _,v in uv[:3]] == [2,51,4902]

    counts = [0,0]
    high_demand = 0
    for p in primes(8000):
        if p <= 24*19+7:
            continue
        z, _ = rank(p)
        b = 1
        while pell(z, p**(b+1))[1] == 0:
            b += 1
        for r, n in enumerate(endpoints[1:], 1):
            j = n % p
            if j >= 19 or j == 2:
                continue
            e = order(n-j, p)
            u, v = relation(r, z, (19+2).bit_length())
            assert (u+4*r*v) % (2*z) == 0
            integer = 49**abs(v)*trace(abs(u),10,1) - trace(abs(v),96*j-94,49)
            assert integer and order(integer,p) >= min(e,b)
            high_demand += int(e >= 2)
            counts[pow(24,(p-1)//2,p) != 1] += 1
    assert all(counts) and high_demand
    print("Trace certificates in split and nonsplit quadratic algebras:", *counts)
    print("Occupied tests of demand at least two:", high_demand)

    # A genuine double initial prime power. The integer in (2) is divisible
    # by exactly 523², so this checks more than reduction modulo a prime.
    p, r, j = 523, 39, 5720
    assert rank(p) == (87,174) and pell(87,p*p)[1] == 0 and pell(87,p**3)[1] != 0
    assert (endpoints[r]-j) % (p*p) == 0 and (18+4*r) % 174 == 0
    assert order(49*trace(18,10,1)-(96*j-94),p) == 2
    for r in range(87):
        u, v = pell(2*r,p*p)
        assert (2+49*v*v) % (p*p) not in set(range(19))-{2}
    print("The exceptional initial power at 523 is paid exactly twice by the trace certificate.")

    total = 0
    for digits in product(range(3),repeat=3):
        forced = digits.count(2) + sum(a == 2 and b == 1 for a,b in zip(digits,digits[1:]))
        actual = carry = 0
        for digit in digits:
            carry = (2*digit+carry)//3
            actual += carry
        assert forced <= actual
        total += forced
    assert total == 33 and 3**27 < 2**44 and 5**5 < 2**16

    for length in range(1,9):
        r0, w = length//2+1, 4*length+12
        q_mod = 1
        for p in primes(w):
            power = p
            while power <= w:
                power *= p
            q_mod *= power
        shifted = [2*r0+i for i in range(-length,length+1)]
        for h in shifted:
            assert 1 <= h <= 2*length+2 and q_mod % h == 0
            assert all(2*q_mod//h % p == 0 for p in primes(w))
        for p in primes(200):
            if p > w:
                roots = {(-pow(2*q_mod//h, -1, p)) % p for h in shifted}
                assert len(roots) == len(shifted) and gcd(2*q_mod,p) == 1
    print("Dependent-row identities, ternary triple means, and all finite sieve roots checked.")


if __name__ == "__main__":
    check()
