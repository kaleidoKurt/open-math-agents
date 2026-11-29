"""Exact checks for the Pell prime-power argument and its simultaneous CRT lift."""
from math import lcm


def pell(index, modulus=None):
    def multiply(a, b):
        x = a[0] * b[0] + 24 * a[1] * b[1]
        y = a[1] * b[0] + a[0] * b[1]
        return (x, y) if modulus is None else (x % modulus, y % modulus)

    ans, step = (1, 0), (5, 1)
    while index:
        if index % 2:
            ans = multiply(ans, step)
        step = multiply(step, step)
        index //= 2
    return ans


def endpoint(r, modulus=None):
    w = pell(2*r, modulus)[1]
    value = 2 + 49*w*w
    return value if modulus is None else value % modulus


def valuation(x, p):
    assert x > 0
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def order_of_w(index, p):
    e = 1
    while pell(index, p**e)[1] == 0:
        e += 1
    return e-1


def demand(n, p):
    return sum(valuation(n-j, p) for j in range(19))


def finite_prime_class():
    N = 30
    primes = (2, 3, 5, 7, 11)
    base = endpoint(N)
    D = N
    for p in primes:
        K = max(1, demand(base, p)+1, order_of_w(4*N, p)+1)
        # The size of GL_2 over Z/p^K is an explicit permitted period.
        D = lcm(D, (p*p-1)*(p*p-p)*p**(4*(K-1)))
    residue, modulus = 0, 1
    rows = []
    for p in primes:
        v = demand(base, p)
        c = valuation(49, p) + order_of_w(4*N, p) + order_of_w(2*D, p)
        h = max(1, v)
        assert c > v
        low = base % (p**c)
        t = 0
        for j in range(h):
            target_mod = p**(c+j+1)
            target = low + p**c*(p**(j+1)-1)
            hits = [t+a*p**j for a in range(p)
                    if endpoint(N+D*(t+a*p**j), target_mod) == target]
            assert len(hits) == 1
            t = hits[0]
        m = p**h
        residue += modulus * (((t-residue)*pow(modulus, -1, m)) % m)
        modulus *= m
        rows.append((p, v, c, h, low))
    for t in (residue, residue+modulus):
        for p, v, c, h, low in rows:
            q = p**(c+h)
            r = endpoint(N+D*t, q)
            assert r == low + p**c*(p**h-1)
            assert sum(2*(r % p**j) >= p**j for j in range(1, c+h+1)) >= v
            assert sum(valuation((r-i) % q, p) for i in range(19)) == v
    print('N =', N, '  primes, demands, first forced digit:', [(p,v,c) for p,v,c,_,_ in rows])
    print('r =', N+D*residue, 'mod', D*modulus)


def finite_identities():
    for r in range(1, 31):
        for h in range(1, 9):
            assert endpoint(r+h)-endpoint(r) == 49 * pell(4*r+2*h)[1] * pell(2*h)[1]
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43):
        z = next(k for k in range(1,p*p+1) if pell(k,p)[1] == 0)
        for k in range(1,96):
            if k % z == 0:
                assert order_of_w(k,p) == order_of_w(z,p)+valuation(k//z,p)
            else:
                assert order_of_w(k,p) == 0
    assert [j for j in range(19) if (96*j-94)%49==0] == [2]
    print('Pell differences, first-index lifting and cyclotomic row classification passed.')


if __name__ == '__main__':
    finite_identities()
    finite_prime_class()
