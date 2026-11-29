"""Enclose the Ford--Konyagin c_1 with monotone quadrature, exact integer arithmetic.
Run: python3 -I -S fk_density_bound.py 1000
"""
from fractions import Fraction
from sys import argv


def bound(M, bits=32, moment=1):
    assert M >= 2 and bits >= 1 and moment >= 1
    scale = 1 << bits
    # lower and upper dyadic bounds for f(i/M), including f(0)=1.
    flo, fhi = [scale], [scale]
    for i in range(1, M+1):
        exponent = M//i - 1
        denom = scale**(moment-1)
        flo.append((scale - (1 << max(0, bits-exponent)))**moment // denom)
        fhi.append(((scale - (scale >> exponent))**moment + denom-1) // denom)
    initial_loss = (moment*scale*(M+1)+M*(1 << (M-1))-1) // (M*(1 << (M-1)))
    lo = [scale, max(0,scale-initial_loss)]
    hi = [scale]
    for j in range(1, M+1):
        if j > 1:
            subtotal = sum(flo[i]*lo[j+1-i] for i in range(2, j+1))
            lo.append(subtotal // (j*scale-flo[1]))
        subtotal = sum(fhi[i-1]*hi[j-i] for i in range(1, j+1))
        hi.append((subtotal + j*scale-1) // (j*scale))
    assert all(lo[i] <= hi[i] for i in range(M+1))
    return Fraction(lo[-1], scale), Fraction(hi[-1], scale)


if __name__ == '__main__':
    for M in map(int, argv[1:] or [1000]):
        lower, upper = bound(M)
        print(f'M={M}: {lower} <= c1 <= {upper}; {float(lower):.10f} .. {float(upper):.10f}; 9*lower-1 = {9*lower-1}')
