"""Independent Legendre and divisibility checks on a joint 3-and-7 endpoint."""
n=11047747234406


def factorial(n,p):
    x=0
    while n:
        n//=p
        x+=n
    return x


def central(n,p):
    return factorial(2*n,p)-2*factorial(n,p)


def order(n,p):
    k=0
    while n%p==0:
        k+=1
        n//=p
    return k


if __name__=="__main__":
    tests=[(p,factorial(n,p)-factorial(n-18,p),central(n,p)) for p in (3,7)]
    assert tests==[(3,9,17),(7,3,4)]
    bad=[t for t in range(18) if any(order(n-t,p)>central(n-t,p) for p in (3,7))]
    assert bad==[2,5,8,11,14,15]
    assert all(any(t<=s<=t+2 for s in bad) for t in range(16))
    assert (central(n-1,3),order(2*n-1,3))==(0,17)
    assert (central(n-5,7),order(2*n-9,7))==(0,5)
    assert all(233%d for d in range(2,16))
    assert order(n,233)==1 and central(n,233)==0
    print(n,tests,bad,"full descending failure at 233")
