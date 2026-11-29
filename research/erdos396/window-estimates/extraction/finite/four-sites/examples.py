"""Trial division and independent Legendre checks for the selected classes."""
def factors(n):
    out={}
    p=2
    while p*p<=n:
        while n%p==0:
            n//=p
            out[p]=out.get(p,0)+1
        p=3 if p==2 else p+2
    if n>1:out[n]=1
    return out

def valuation_c(n,p):
    q=p;s=0
    while q<=2*n:
        s+=2*n//q-2*(n//q)
        q*=p
    return s

for s,a,expected in [(2,787,[]),(2,3859,[(0,49037,1,0)]),(6,17303,[]),(6,51863,[(0,875779,1,0)])]:
    m,rem=divmod(a*a-s*s-73,2*s);assert rem==0
    N,rem=divmod(m*m-73,24); assert rem==0
    bad=[]
    for i in range(4):
        f=factors(N+i)
        for p,v in f.items():
            u=valuation_c(N+i,p)
            if u<v:bad.append((i,p,v,u))
    assert bad==expected
    if bad:
        p=bad[0][1];assert 4*a<p and p*p<a**3
        assert (m+s+a)*(m+s-a)%p==0
    print(s,a,N,bad)
