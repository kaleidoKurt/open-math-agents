"""Exact deterministic all-class test, including quadratic splitting characters."""
from vary import primes_ap, roots,squares
from math import gcd,isqrt
from fractions import Fraction as Fr
from functools import cache
from sympy import divisors, factorint, jacobi_symbol
from sys import argv
from pathlib import Path
import json
@cache
def fundamental(n):
 if n==0:return 0
 f=(-1 if n<0 else 1)
 for p,e in factorint(abs(n)).items():
  if e%2:f*=p
 return f if f%4==1 else 4*f
def adverse(r,h,sgn):return 0<2*r<h or (r==0 and sgn>0) or (2*r==h and sgn<0)
@cache
def necessary(f,H,sgn):
 g=gcd(f*f,H);h=H//g;k=f*f//g
 return any(adverse(k*t*t%h,h,sgn) for t in squares(h))
@cache
def protected(f,H,sgn,disc):
 g=gcd(f*f,H);h=H//g;k=f*f//g
 if any(adverse(k*t*t%h,h,sgn) for t in squares(h)):return False
 if not any(adverse(k*t%h,h,sgn) for t in squares(h)):return True
 if h%abs(disc):return False
 # all old and new irreducible discriminants here have Kronecker test at odd p
 for x in range(1,2*h+1,2):
  if gcd(x,h)==1 and adverse(k*x*x%h,h,sgn) and jacobi_symbol(disc,x)==1:return False
 return True
@cache
def candidates(c,D,v):
 K=(D-c*c)*v*v
 us=set()
 for lo in divisors(abs(K)):
  for h in [int(lo),-int(lo)]:
   t=K//h
   if (h+t)%2:continue
   u=c*v+(t-h)//2
   if u>0 and gcd(u,v)==1:us.add(u)
 return us
def solve(cap):
 found=[];n=total=lowest=0;missing=0
 for H,rs in primes_ap(cap):
  cs=tuple(z for c in rs for z in (c,-c))
  for m in roots(rs[0]**2%H,H):
   must=[c for c in cs if necessary((m+c)%H,H,-1 if c>0 else 1)]
   if not must:
    missing+=1; continue
   n+=1
   for D in (rs[0]**2-H,rs[2]**2+H):
    for v in ([1,2] if H%16 else [1]):
     for u in set.intersection(*(candidates(c,D,v) for c in must)):
      ds=[u*u-2*c*u*v+D*v*v for c in cs]
      split=[c for c,z in zip(cs,ds) if z>=0 and isqrt(z)**2==z]
      if not all(c in split or protected((m+c)%H,H,-1 if c>0 else 1,fundamental(z)) for c,z in zip(cs,ds)):continue
      total+=1
      for mm in range(m,H*v,H):
       q=2*u*v*v*H
       for A in roots((2*u*v*mm+u*u+D*v*v)%q,q):
        if all(protected((v*mm+u+t*A)%(v*v*H),v*v*H,-t,fundamental(D)) for t in [1,-1]):
         found.append((H,rs,D,u,v,split,mm,A,q))
 print('primitive',len(primes_ap(cap)),'states',n,'no mandatory sign',missing,'old passes',total,'classes',len(found))
 classes={}
 for H,rs,D,u,v,split,m,A,q in found:
  key=H,rs,D,u,v,tuple(split)
  if key not in classes:classes[key]=[]
  classes[key].append((m,A,q))
 for k,ls in classes.items():print(k,len(ls),ls[:2])
 return found
if __name__=='__main__':
 cap=int(argv[1]);out=solve(cap)
 Path('covered-classes.json').write_text(json.dumps(out,indent=1))
