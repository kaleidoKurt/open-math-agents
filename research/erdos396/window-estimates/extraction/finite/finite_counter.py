"""Construct and replay the width-49 and width-19 local counterexamples."""
from math import gcd, isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    assert n > 0
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def legendre(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def central(n, p):
    return legendre(2*n, p)-2*legendre(n, p)


def safe_offset(M, j):
    for p in range(2,2*j+1):
        if is_prime(p) and central(j,p)>legendre(j,p)+legendre(M-1-j,p):
            return False
    return True


def length_digits(n,p):
    count = 0
    while n:
        n //= p
        count += 1
    return count


def build(M, j, p, P, H):
    assert 0 <= j < M and is_prime(p) and H >= 1
    assert central(j,p)>legendre(j,p)+legendre(M-1-j,p)
    primes = tuple(q for q in range(2,P+1) if q != p and is_prime(q))
    data = []
    for q in primes:
        a = valuation(p-1,q)
        r = j % (q**a) - q**a
        f0 = length_digits(M-r,q)
        demand = sum(valuation(i-r,q) for i in range(M))
        f = f0 + demand
        assert f>=a and q**f0 > M-r
        data.append((q,a,r,f))
    step = p*prod(q**(f-a) for q,a,_,f in data)
    K = max(P,2)
    while True:
        K += 1
        if is_prime(K) and 2*H*step <= p**K and p**(K+1)>max(M,2*j):
            break
    c = p**(K+1)*(p**K-1)
    u, modulus = 1,p
    for q,a,r,f in data:
        qa = q**a
        assert valuation(c,q)==a and (r-j)%qa==0
        modq = q**(f-a)
        local = ((r-j)//qa * pow(c//qa,-1,modq)) % modq
        assert gcd(modulus,modq)==1
        u += modulus*((local-u)*pow(modulus,-1,modq)%modq)
        modulus *= modq
    assert modulus==step and 1<=u<=step
    for h in range(H):
        t = u+step*h
        x = c*t
        n=x+j
        assert 2*t<=p**K
        assert valuation(x,p)==K+1 and central(x,p)==K
        assert central(n,p)==K+central(j,p)
        for q in (p,)+primes:
            assert central(n,q)>=legendre(n,q)-legendre(n-M,q)
    return K, step, u, c*u+j, c*step


if __name__=="__main__":
    for L in range(2,100):
        largest=max(p for p in range(2,2*L-1) if is_prime(p))
        M=L+largest
        assert all(safe_offset(M,j) for j in range(L))
        assert not safe_offset(M-1,L-1)
    for M,j,p in ((49,18,31),(19,7,13),(2,1,2)):
        K,step,u,n,d=build(M,j,p,97,64)
        print(f"M={M}, j={j}, p={p}, primes through 97, H=64, K={K}")
        print(f"u0={u}, parameter step={step}, first endpoint has {len(str(n))} digits")
