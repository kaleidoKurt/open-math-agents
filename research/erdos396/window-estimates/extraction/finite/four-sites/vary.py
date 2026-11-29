from math import gcd,isqrt
from functools import cache
from fractions import Fraction
from itertools import product
from sympy import divisors, sqrt_mod, factorint
import sys,json

def primes_ap(cap):
 out={}
 for x in range(2,2*isqrt(cap)+2):
  if 4*x*(x*x-1)>cap:break
  for y in range(1,x):
   if gcd(x,y)>1 or (x-y)%2==0:continue
   H=4*x*y*(x*x-y*y)
   if H>cap:continue
   rs=tuple(sorted((abs(x*x-2*x*y-y*y),x*x+y*y,x*x+2*x*y-y*y)))
   assert rs[1]**2-rs[0]**2==rs[2]**2-rs[1]**2==H
   out[H,rs]=1
 return sorted(out)

def centers(cs,D,V):
 candidates=set()
 for v in range(1,V+1):
  for c in cs:
   K=(D-c*c)*v*v
   for lo in divisors(abs(K)):
    for h in (lo,-lo):
     h=int(h);hi=K//h
     if (h+hi)%2:continue
     u=c*v+(hi-h)//2
     if u>0 and gcd(u,v)==1:candidates.add((u,v))
 for u,v in sorted(candidates):
  split=tuple(c for c in cs if (z:=u*u-2*c*u*v+D*v*v)>=0 and isqrt(z)**2==z)
  if len(split)>=3:yield u,v,split

@cache
def roots(z,mod): return tuple(map(int,sqrt_mod(z,mod,all_roots=True)))
@cache
def squares(mod):return frozenset(t*t%mod for t in range(mod) if gcd(t,mod)==1)
def frac_fails(f,mod,sgn):
 g=gcd(f*f,mod);h=mod//g; k=(f*f//g)%h
 z=squares(h)
 bad=sum((0<2*r<h or (r==0 and sgn>0) or (2*r==h and sgn<0)) for a in z for r in [(k*a)%h])
 return Fraction(bad,len(z))
if __name__=='__main__':
 cap,V=map(int,sys.argv[1:3])
 rankings=[]
 for H,rs in primes_ap(cap):
  cs=tuple(z for c in rs for z in (c,-c))
  for D in [rs[0]**2-H,rs[2]**2+H]:
   for u,v,split in centers(cs,D,V):
    if v!=1: continue
    if 0 in [u*u-2*c*u*v+D*v*v for c in cs]: continue
    non=[c for c in cs if c not in split]
    best=None
    for m0 in roots(D%H,H):
     old=tuple(frac_fails(m0+c,H,-1 if c>0 else 1) for c in non)
     for a0 in roots((2*u*m0+u*u+D)%(2*u*H),2*u*H):
      new=tuple(frac_fails((m0+u+t*a0)%H,H,-t) for t in (1,-1))
      score=(sum(old+new),sum(z>0 for z in old),sum(z>0 for z in new))
      if best is None or score<best[0]:best=(score,m0,a0,old,new)
    if best:rankings.append((best[0],H,rs,D,u,v,split,best[1:]))
 print('primitive triples',len(primes_ap(cap)),'lifts',len(rankings))
 for row in sorted(rankings)[:30]:print(row)
