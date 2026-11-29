"""Replay the free singleton cover using the unsimplified Legendre criterion."""
from math import isqrt
from pathlib import Path
import sys


def vp(n, p):
    a=0
    while n%p==0:
        a+=1
        n//=p
    return a


def legendre(n,p):
    a=0
    while n:
        n//=p
        a+=n
    return a


def replay(N, file):
    entries=[tuple(map(int, line.split())) for line in Path(file).read_text().splitlines()]
    largest=max(p for p,_ in entries)
    primes=bytearray([1])*(largest+1)
    primes[:2]=b"\0\0"
    for q in range(2,isqrt(largest)+1):
        if primes[q]:
            primes[q*q::q]=bytes((largest-q*q)//q+1)
    assert len({p for p,_ in entries})==len(entries)
    impassable=bytearray(N+1)
    for p,h in entries:
        assert primes[p] and p>2 and h>=0
        for b in range((p-1)//2,N-h,p):
            if legendre(2*b,p)-2*legendre(b,p)<vp(2*b+1,p):
                impassable[h+1+b]=1
    assert b"\0\0\0" not in impassable
    print(len(entries),"distinct odd primes,",sum(impassable),"failed singletons,",N-1,"blocked triple starts")


if __name__=="__main__":
    replay(int(sys.argv[1]),sys.argv[2])
