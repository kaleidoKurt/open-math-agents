"""Check large-prime units carries and bound the generic affine density for power one."""
from math import gcd
from sys import argv


def units_carry(modulus, shift, slope, intercept, prime):
    delta = modulus * intercept - slope * shift
    k = (-delta * pow(prime, -1, modulus)) % modulus
    if k == 0:
        return int(delta < 0)
    if 2*k == modulus:
        return int(delta > 0)
    return int(2*k > modulus)


def check_units():
    for modulus in range(1, 18):
        for shift in range(-5, 6):
            if gcd(modulus, shift) > 1:
                continue
            for slope in range(1, 10):
                for intercept in range(-5, 6):
                    for prime in (307, 311, 313, 317, 331, 337, 347, 349):
                        n = (-shift * pow(modulus, -1, prime)) % prime
                        direct = 2*((slope*n+intercept) % prime) >= prime
                        assert units_carry(modulus, shift, slope, intercept, prime) == direct


def runs(weights):
    groups = []
    for i, weight in weights:
        if groups and groups[-1][2] == weight:
            groups[-1][1] = i
        else:
            groups.append([i,i,weight])
    return groups


def convolution(groups, prefix, n, offset):
    total = 0
    for first, last, weight in groups:
        if first > n:
            break
        total += weight*(prefix[n+offset-first+1]-prefix[n+offset-min(last,n)])
    return total


def enclose(grid, bits=40):
    # F(x) uses f(x)=1-2^(-floor(1/x)), F(0)=f(0)=1.
    assert grid >= 64 and 1 <= bits <= 60
    s = 1 << bits
    lower = [s] + [s-(1<<max(0,bits-grid//i)) for i in range(1,grid+1)]
    upper = [s] + [s-(s>>(grid//i)) for i in range(1,grid+1)]
    low_runs = runs(enumerate(lower[2:],2))
    high_runs = runs(enumerate(upper[:-1],1))
    low_prefix, high_prefix = [0,s], [0,s]
    # F(1/grid)>=1-(grid+1)/(grid*2^grid), so S-1 is safe.
    for n in range(1,grid+1):
        den = n*s
        low = s-1 if n == 1 else convolution(low_runs,low_prefix,n,1)//(den-lower[1])
        high = (convolution(high_runs,high_prefix,n,0)+den-1)//den
        assert low <= high <= s
        low_prefix.append(low_prefix[-1]+low)
        high_prefix.append(high_prefix[-1]+high)
    return low, high, s


if __name__ == '__main__':
    check_units()
    low,high,s = enclose(int(argv[1]) if len(argv)>1 else 65536)
    print(f'{low}/{s} <= generic affine density <= {high}/{s}')
    print(f'{low/s:.9f} .. {high/s:.9f}')
