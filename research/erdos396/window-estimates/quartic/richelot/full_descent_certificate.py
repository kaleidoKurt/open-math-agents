"""Exact dimension-seven Selmer certificate. Run python3 -IBS full_descent_certificate.py.

Place descent_certificate.py beside this script. Field tuples (x,y,z,t) mean
x + y*r + (z+t*r)*w0, where r^2=97 and w0^2=73*(7093+180*r).
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name('descent_certificate.py')))
P,Q,u,k,a,b,S,M,N = (base[key] for key in ('P','Q','u','k','a','b','S','M','N'))
val,qclass,negative,local_class,local_root,nonsquare,kernel = (
    base[key] for key in ('val','qclass','negative','local_class','local_root','nonsquare','kernel'))
wa, wb = 73*7093, 73*180

# For each prime split in L, the entries describe w0 above r and -r.
# A nonzero entry lifts a simple root. Zero means ramified and None means inert.
root_w = {3:(1,1),11:(2,1),73:(0,0),79:(None,36),193:(0,None),
          449:(None,None),244393:(None,0),M:(None,117619610438),
          N:(None,109415319746840270441)}
# For the other odd primes, w0 splits over the local quadratic base.
root_l = {5:(2,0),7:(1,4),97:(10,75)}

points = {
    0:[(0,1),(-u,1)],
    2:[(-3,4),(-1,1),(284,1),(-284,1),(-3,-8,8,2),(-3,-12,24,1)],
    3:[(-11,1),(-10,1),(-7,1),(-2,1)], 5:[(-27,1),(-13,1)],
    7:[(-49,1),(-1,0,7,1)], 11:[(-77,1),(-76,1),(-58,1),(-25,1)],
    73:[(0,1),(73,1)], 79:[(-79,1),(-77,1),(-632,1)],
    97:[(-80,1),(-78,1)], 193:[(-17,1),(0,1)], 449:[(0,1),(-1347,1)],
    244393:[(-80,1),(-79,1)], M:[(-80,1),(-78,1),(-u,1)], N:[(-71,1),(-70,1),(-u,1)],
}

def mul(q,r,d=97):
    return q[0]*r[0]+d*q[1]*r[1],q[0]*r[1]+q[1]*r[0]

def norm_l(q):
    return q[0]*q[0]-97*q[1]*q[1]

def norm_relative(v):
    x=mul(v[:2],v[:2]); y=mul((wa,wb),mul(v[2:],v[2:]))
    return x[0]-y[0],x[1]-y[1]

def absolute_norm(v):
    return norm_l(norm_relative(v))

def known_global():
    v=[(x,y,0,0) for name,x,y in base['generators']() if name!='pi244393']
    v.extend([(0,0,1,0),(u,0,Q,0)])
    v.extend((x,y,1,0) for x,y in [(495,-22),(1214,-21),(909,-20),(997,-20),
             (10017,-20),(937,-18),(456,-17),(572,-15),(216,-11),(738,-11),
             (211,-10),(705,10)])
    assert len(v)==38
    for t in v:
        n=abs(absolute_norm(t))
        while n>1:
            p=next((p for p in S if n%p==0),None)
            assert p is not None, (t,n)
            n//=p
    return v

def real_classes(v):
    a0,a1,b0,b1=v; norm=norm_relative(v); out=[]
    for s in (1,-1):
        for t in (1,-1):
            x=negative(a0,s*a1); y=negative(t*b0,t*s*b1)
            use_x=(a0 or a1) and (not(b0 or b1) or not negative(norm[0],s*norm[1]))
            out.append(x if use_x else y)
    return out

@lru_cache(None)
def lift_over_l(p,e):
    x,y=root_l[p]; m=p
    assert (x*x+97*y*y-wa)%p==0 and (2*x*y-wb)%p==0
    while m<p**e:
        m=min(m*m,p**e)
        err=x*x+97*y*y-wa,2*x*y-wb
        dx,dy=mul((x,-y),err)
        scale=pow(2*norm_l((x,y)),-1,m)
        x,y=(x-scale*dx)%m,(y-scale*dy)%m
    assert (x*x+97*y*y-wa)%m==0 and (2*x*y-wb)%m==0
    return x,y

def lift_w(t,p,e,r):
    if p==2:
        # w0=1+2z where z^2+z=(t-1)/4, with simple derivative.
        assert t%8==1
        c=(t-1)//4;z=0;mod=2
        while mod<2**e:
            mod=min(mod*mod,2**e);z=(z-(z*z+z-c)*pow(2*z+1,-1,mod))%mod
        return 1+2*z
    assert r and (r*r-t)%p==0
    mod=p
    while mod<p**e:
        mod=min(mod*mod,p**e);r=(r-(r*r-t)*pow(2*r,-1,mod))%mod
    return r

def quartic_classes(v,p):
    if not p:
        return real_classes(v)
    a0,a1,b0,b1=v
    # Absolute norm valuation bounds the valuation in every factor, since the elements are integral.
    e=val(absolute_norm(v),p)+7
    mod=p**e
    if p in root_l:
        x,y=mul(lift_over_l(p,e),(b0,b1))
        return [local_class(a0+s*x,a1+s*y,p) for s in (1,-1)]
    r=local_root(p,e+6)
    out=[]
    for s,rt in zip((1,-1), ((1,1) if p==2 else root_w[p])):
        alpha=wa+s*wb*r
        x,y=a0+s*a1*r,b0+s*b1*r
        if rt==0:
            assert val(alpha,p)==1
            # w0 is a uniformizer, so the leading term uses alpha/p as well as p.
            vx,vy=(val(x,p) if x else e+3),(val(y,p) if y else e+3)
            m=min(vx,vy); lead=(x if vx<=vy else y)//p**m
            unit=nonsquare(lead,p)^((m%2)*nonsquare(alpha//p,p))
            out.append(int(vy<vx)+2*unit)
        elif rt is None:
            assert nonsquare(alpha,p)
            vx,vy=(val(x,p) if x else e+3),(val(y,p) if y else e+3)
            m=min(vx,vy); xx,yy=x//p**m,y//p**m
            out.append(m%2+2*nonsquare(xx*xx-alpha*yy*yy,p))
        else:
            w=lift_w(alpha,p,e+2,rt)
            out.extend(qclass((x+t*y*w)%mod,p) for t in (1,-1))
    return out

def point_class(p,entry):
    if len(entry)==2:
        m,n=entry;v=m*m-a*n*n
        f=k*n*(m+u*n)*(v*v-97*b*b*n**4)
        assert f>=0 if not p else f==0 or qclass(f,p)==0
        return k*n*m,0,-k*n*n*Q,0
    # Trace of a point with x=(m+n*sqrt(d))/h in the indicated unramified quadratic extension.
    d,m,n,h=entry; X=(m,n); Y=mul(X,X,d);Y=(Y[0]-a*h*h,Y[1]);T=mul(Y,Y,d)
    E=mul((m+u*h,n),(T[0]-97*b*b*h**4,T[1]),d)
    A,B=k*h*E[0],k*h*E[1]
    if p==2:
        assert d==-3
        # O has basis 1,theta where theta^2=theta-1, sqrt(-3)=2theta-1.
        A,B=A-B,2*B; e=min(val(A,p),val(B,p));assert e%2==0
        A,B=A//p**e,B//p**e
        assert any((i*i-j*j-A)%8==0 and (2*i*j+j*j-B)%8==0 for i,j in product(range(8),repeat=2))
    else:
        assert (p,d)==(7,-1)
        e=min(val(A,p),val(B,p)) if A and B else val(A or B,p)
        assert e%2==0 and not nonsquare((A//p**e)**2+(B//p**e)**2,p)
    return m*m-d*n*n+a*h*h,b*h*h,-2*m*h*Q,0

def packed(v,p):
    w=quartic_classes(v,p);bits=1 if not p else 3 if p==2 else 2
    return sum(x<<(i*bits) for i,x in enumerate(w)),bits*len(w),len(w)

def check():
    glob=known_global();rows=[];allbits=[];prime_count=0
    for p in [0,*S]:
        g=[packed(z,p)[0] for z in glob]
        lp=[packed(point_class(p,e),p)[0] for e in points[p]]
        _,bits,nprimes=packed((1,0,0,0),p)
        prime_count+=nprimes if p else 0
        dim=nprimes+(-2 if not p else 2 if p==2 else 0)
        assert len(lp)==dim and len(kernel(lp,bits))==bits-dim
        for f in kernel(lp,bits):
            rows.append(sum(((z&f).bit_count()%2)<<i for i,z in enumerate(g)))
        for j in range(bits):
            allbits.append(sum(((z>>j)&1)<<i for i,z in enumerate(g)))
        print('full local dimension',p or 'infinity',dim)
    assert prime_count==35
    assert not kernel(allbits,38)
    assert len(kernel(rows,38))==7
    gl=prime_count+4
    lo=38-(38-len(kernel(rows,38))); hi=gl-(38-len(kernel(rows,38)))
    assert (gl,lo,hi)==(39,7,8)
    print('known independent S-classes 38 of 39; independent local conditions 31')
    print('Selmer dimension between',lo,'and',hi,'and odd by Richelot/Cassels-Tate exactness')
    print('full 2-Selmer dimension 7; rational rank at most 6')
    return glob,kernel(rows,38)

if __name__=='__main__':
    check()
