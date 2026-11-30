"""Fourth-root sieve on the full rank-one asymmetric three-split pencil."""
from math import isqrt


def local_allowed(p):
    image={(4*v*v+8*v-3-8*pow(v,-1,p))%p for v in range(1,p)}
    x0,y0=1,6%p
    x,y=x0,y0
    allowed=[True]
    while True:
        allowed.append(x in image)
        if x==x0 and y==(-y0)%p:
            break
        if x==x0:
            slope=(3*x*x+22*x+24)*pow(2*y,-1,p)%p
        else:
            slope=(y-y0)*pow(x-x0,-1,p)%p
        xx=(slope*slope-11-x-x0)%p
        x,y=xx,(slope*(x-xx)-y)%p
    return bytes(allowed)


def check(bound=1000000):
    length=bound+1
    mask=int.from_bytes(bytes([1])*length,'little')
    for p in range(7,4000):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        allowed=local_allowed(p)
        cyclic=(allowed*(length//len(allowed)+1))[:length]
        mask &= int.from_bytes(cyclic,'little')
        if mask==257: # exactly indices zero and one
            break
    residual=mask.to_bytes(length,'little')
    candidates=[n for n,test in enumerate(residual) if test]
    print('Absolute indices through',bound,'surviving through prime',p,candidates)
    assert candidates==[0,1]
    # For nonintegral T, (25+3T)/T reduces to the nonsquare 3 in F_5.
    squares={0,1,4}
    assert {t for t in squares if (t+3)%5 in squares}=={1}
    assert 3 not in squares


if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
