# The least possible size of a quartic with four equally spaced split values

One possible attack on width four would use a polynomial all four of whose consecutive values split into rational linear factors. For a quartic, every such construction has primitive triad height at least **569,482**. Under the coprimality condition below this lower bound is **3,135,158,458**. The height measures rational roots after a common translation, scaling and clearing their denominators. A search over small quartic coefficients alone need not use this normalization.

Translate the variable of the polynomial so the sum of the roots in every fiber is zero, and make the quartic monic. Any quadruple of roots with sum zero can be written
\[
           a+b+c,\quad a-b-c,\quad -a+b-c,\quad -a-b+c.
\]
Indeed the half sums of the first root with each of the other three recover \(a,b,c\). Write \(S=a^2+b^2+c^2,\ V=abc,\ W=a^2b^2+b^2c^2+c^2a^2\). The monic equation of the fiber is
\[
              t^4-2St^2-8Vt+S^2-4W=0.
\]
Consequently four equally spaced levels give four triples with common \(S,V\) and four distinct \(W\)'s in arithmetic progression. Clear all denominators together and divide by their common integer factor. Let \(H\) be the maximum absolute coordinate over these primitive integral triples and \(d>0\) the step between their \(W\)'s.

The following divisibility and real bounds hold:
\[
  8{,}764{,}674{,}061{,}107{,}734{,}209{,}440\mid d,\qquad 12d\le H^4 .
\]
For the divisibility, the odd primes \(5,7,11,13,17,19,23,29,31,37,43,53,59,61\) each admit no four distinct equally spaced fully split values of a monic depressed quartic over \(\mathbb F_p\). Two independent finite checks establish this. One uses all \(t^4+At^2+Bt\), up to scaling \(t\) by a nonzero field element, counting multiple roots with multiplicity. The other enumerates the unordered triples of squares \(x,y,z\), groups the values \(xy+yz+zx\) by the pair \((x+y+z,xyz)\), and looks for four distinct terms of an arithmetic progression in any one group. If a prime in this list did not divide \(d\), the reduced triples would supply the forbidden progression. Performing the second test modulo \(2^7\) and \(3^5\), with all nonzero steps allowed, also forces \(2^5\mid d\) and \(3^3\mid d\). Equal squared products are a necessary condition even over these rings. The same two prime-field calculations force \(41\cdot47\cdot71\cdot73\cdot79\cdot89\cdot103\cdot127\mid d V\). [Entry point for the exact arithmetic checks](quartic_fiber_certificate.py) · [Quartic enumeration](quartic_fibers_mod.py) · [Prime-power enumeration](quartic_triad_local.py)

For the real bound normalize each squared coordinate by \(H^2\). One triple is \((u,v,1)\); write any other in increasing order as \((x,y,z)\). Its sum is at least one, so \(z\ge1/3\). Since \(uv=xyz\) and \(4yz\ge x\), we get \(u+v\ge2\sqrt{xyz}\ge x\). Equality of sums implies \(y+z\ge1\). Evaluate at \(1\) the monic cubics with these triples as roots. They have equal sums and products, and this gives
\[
             (W-W_0)/H^4=(1-x)(1-y)(1-z)\in[0,1/4].
\]
The last inequality follows from \((1-y)+(1-z)\le1\). Thus the total span \(3d\) is at most \(H^4/4\), giving the claimed unconditional height. If \(V\) is coprime to all eight extra primes, insert their product into the lower bound for \(d\).

Choudhry and Wróblewski exhibited families of triples with common \(S,V\). Four of their explicit one-parameter families can be excluded here for all rational parameter values. For a chosen middle term \(W_j\), the condition for three equally spaced values is \(W_1+W_2+W_3-3W_j=0\). Factoring this polynomial over \(\mathbb Q\) for every choice of middle term gives only \(0,\pm1\) for the two triples of families from their (3.13), only \(0,1\) for (3.24), and no rational parameter for (3.38). In each finite root case the three values coincide. The leading terms likewise exclude three distinct levels at infinity. These checks leave the authors' general construction open. [Choudhry and Wróblewski, original paper](https://www.impan.pl/shop/en/publication/transaction/download/product/92058) · [Exact rational parameter check](quartic_triad_family.py)

Congruences at finitely many primes cannot alone rule out every rational step. For example, \(P(t)=(t-1)(t-3)(t-5)(t+9)\) has four distinct integral roots. Given a finite set of primes choose a nonzero rational \(d'\) sufficiently small at each of them and in the real absolute value. Hensel's lemma gives four local roots of each \(P(t)-j d'\) for \(0\le j\le3\); the four simple real roots persist as well. Existence of four rationally split levels and the resulting factorial carry estimates remain open.
