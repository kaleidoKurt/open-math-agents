# Nine balanced factors in an 18-term window

Write $x=(hy^2-P)/Q$ and $N=(x^2-1)/24$. For integer $x$ coprime to 6, the seven offsets $i=0,1,2,5,7,12,15$ give differences of squares, since $1+24i$ is a square. Each corresponding quartic in $y$ factors into two quadratics up to a constant.

The substitution can split additional offsets. Set $d=1+24i$. If $P^2-dQ^2=b^2$ and $2h(P+b)=s^2$, the following identity holds.

```
24 Q² (N−i) = (hy²+sy+b)(hy²−sy+b).
```

Both signs of $b$ are allowed. The condition $P^2-b^2=dQ^2$ can be enumerated by divisors for each $Q$. For example, $x=(y^2-301)/12$ splits offsets 3 and 11 in addition to the seven above. At offset 3 take $b=-283,s=6$. At offset 11 take $b=-229,s=12$. Both identities hold as polynomials in $y$.

The search inspected reduced denominators $1\le Q\le1200$, the three windows ending at $N,N+1,N+2$, and substitutions recovered by this identity. It required at least nine balanced factors in the window and an integer progression giving legal $x$. It found 23 substitutions and 51 substitution/window choices. The subsequent scan covered all their positive parameters with $x\ge50$ and $N+2<2^{63}$. That gave 1,240,721 parameter occurrences and 2,773,933 endpoint occurrences. Overlap between families and earlier searches is possible. Every full width-18 test failed. Among the 1,343 parameters passing all seven original split-factor tests and at least one small-prime test, the largest joint count was 14. Earlier rejection can mask other partial windows.

Run `python3 the fiber enumeration 1200 fibers1200.txt` to reproduce the symbolic list. The saved `families.txt` groups its rows by `P Q h` and records the allowed shifts as a bit mask. Compile the scan with `clang++ -O3 -std=c++17 -I ../pentagonal-search the original quartic scan -o scan` and run `./scan families.txt`. The primality and carry routines are shared with the independently tested pentagonal scan.
