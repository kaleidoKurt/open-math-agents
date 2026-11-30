"""Verify the seven normalized cubic shapes and their integral sextic progressions.

With a path to the compiled cubic_split_pairs executable, rerun the height-550
enumeration and verify the normalization of each surviving chart.
"""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import subprocess
import sys
from sympy import Poly, symbols

x,t=symbols('x t')
# A, four levels, C, K, parameter residue, progression step, number of linear factors
CHARTS=[
    (31,(-60,-30,0,30),6,40,10,90,4),
    (61,(-180,-60,60,180),-240,3961,451,7200,2),
    (469,(-3900,-3060,-2220,-1380),888,23905,181315,186480,4),
    (991,(-8190,-2730,2730,8190),6636,217645,2729845,9058140,0),
    (2689,(-36960,-18480,0,18480),360,45049,527177,1663200,0),
    (9849,(-329960,-125840,78280,282400),840,172041,165729,529200,2),
    (196149,(-60641980,-31452820,-2263660,26925500),-1704,519801,87641841,153513360,4),
]


def canonical(line):
    j,d,e,h,y1,y2=map(int,line.split()[1:])
    H=4*h*h; m=e*e-d*d+3*h*h; r=m+2*d*h; s=m-2*d*h
    first=[3*z-2*m for z in (0,r,s)]
    second=[3*z-2*m for z in (H,m-2*h*h+2*e*h,m-2*h*h-2*e*h)]
    C=H*(H-r)*(H-s)
    A=3*(m*m+12*d*d*h*h);offset=2*m*(m*m-36*d*d*h*h)
    relative=[(0,1,2,3),(-1,0,1,2),(0,Q(1,2),1,Q(3,2)),(0,Q(1,3),Q(2,3),1)][j]
    other=[(2,3),(-1,2),(Q(1,2),Q(3,2)),(Q(1,3),Q(2,3))][j]
    for z,k in [(z,0) for z in first]+[(z,1) for z in second]+[(y1,other[0]),(y2,other[1])]:
        assert z**3-A*z==27*C*k-offset
    mult=gcd(*first,*second,y1,y2)
    levels=[Q(27*C*k-offset,mult**3) for k in relative]
    if sum(levels)>0:levels=[-v for v in levels]
    assert all(v.denominator==1 for v in levels) and A%(mult*mult)==0
    return A//(mult*mult),tuple(sorted(map(int,levels)))


def main():
    for A,levels,C,K,r,M,linears in CHARTS:
        step=levels[1]-levels[0];H=abs(step*C**3); degrees=[];old=[]
        assert all(v-u==step for u,v in zip(levels,levels[1:]))
        for v in levels:
            old.append(sum(f.degree()==1 for f,n in Poly(x**3-A*x-v,x).factor_list()[1]))
            z=x*x-K
            N=Poly(z**3-A*C*C*z-v*C**3,x)
            fs=N.factor_list()[1]
            assert all(n==1 for f,n in fs)
            degrees.extend(f.degree() for f,n in fs)
            coeff=Poly(N.as_expr().subs(x,r+M*t),t).all_coeffs()
            assert all(a%H==0 for a in coeff)
        assert sorted(old)==[1,1,3,3]
        assert max(degrees)==2 and degrees.count(1)==linears
        print('A',A, 'linear factors',linears,'quadratic factors',degrees.count(2))
    if len(sys.argv)>1:
        lines=subprocess.check_output([str(Path(sys.argv[1]).resolve()),'550'],text=True).splitlines()
        assert lines[-1]=='bound 550, primitive 138806934, tested 138, charts 72'
        assert len(lines)==73
        results={canonical(line) for line in lines[:-1]}
        assert results=={(A,levels) for A,levels,*_ in CHARTS}
        print(lines[-1], 'distinct primitive shapes',len(results))


if __name__=='__main__':
    main()
