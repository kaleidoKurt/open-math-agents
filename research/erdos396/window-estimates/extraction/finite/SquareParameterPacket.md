# Eleven consecutive squares would give a width-19 witness

Write \(C_n=\binom{2n}{n}\) and \(D_K(n)=n(n-1)\cdots(n-K+1)\). Suppose the eleven integers
\[
t^2,(t+1)^2,\ldots,(t+10)^2
\]
all satisfy \(D_{70}(n)\mid C_n\). At least one of them satisfies \((n!)^2\mid (2n-38)!\). Thus \(a=n-19\) is a width-19 factorial-square witness, and \(n\) is an ordinary descending witness at that width. The argument is finite and uniform in \(t\). It supplies no value of \(t\) passing the eleven input tests.

## Where a failed square can occur

Let \(n=m+d\), \(W=(m+1)\cdots(m+d)\), \(U=2^d\prod_{j=0}^{d-1}(2n-2j-1)\) and \(P=D_{K-d}(m)\), with \(K\ge d\). The binomial recurrence gives \(WC_n=UC_m\). The descending hypothesis is \(WP\mid C_n\), while the requested square is equivalent to \(W^2\mid C_m\). A failure therefore has a prime \(p\mid W\) with \(v_p(U)>v_p(P)\). In particular a prime dividing \(W\) and none of \(U\) cannot cause failure. At two, \(v_2(U)=d\), so \(v_2((K-d)!)\ge d\) excludes two.

At an odd failing prime choose \(0\le j<d\) maximizing \(v_p(2n-2j-1)\). Every other odd factor has valuation at most that of its distance from this one. Their valuations sum to at most \(v_p(j!(d-1-j)!)\le v_p((d-1)!)\). Consequently
\[
 2n\equiv 2j+1\pmod {p^e},\qquad
 e=1+v_p((K-d)!)-v_p((d-1)!).
\]
Here \(K-d\ge d-1\). Since \(p\mid W\), some \(0\le i<d\) also satisfies \(n\equiv i\bmod p\). Thus \(p\mid (2j+1-2i)\), a nonzero odd integer of absolute value at most \(2d-1\). This proves a general finite obstruction and confines all its possible primes to an explicit list. [General prime-power theorem](lean/PairedEndpoints.lean)

## The eleven square endpoints

Take \(K=70,d=19\). At \(p=3,5,7,11,13,17,19,23,29,31,37\), the respective exponents \(e\) are
\[
16,\ 10,\ 7,\ 4,\ 3,\ 3,\ 3,\ 3,\ 2,\ 2,\ 2 .
\]
For every remaining prime \(p\) let \(J_p\) consist of the integers \(0\le j<19\) for which \(2j+1\equiv2i\bmod p\) at some \(0\le i<19\). For the prime 37 the only possibility is \(j=18,i=0\). But \(2x^2\equiv37\bmod37^2\) would force \(37\mid x\), and then \(37^2\mid2x^2\). This excludes 37.

If \(p\) can obstruct the endpoints \(x^2,(x+h)^2\), then for some \(j,l\in J_p\) and \(q=p^e\),
\[
 2x^2\equiv2j+1\pmod q,\quad 2(x+h)^2\equiv2l+1\pmod q .
\]
Subtract, divide by 2, and square. The result is
\[
  (l-j-h^2)^2-2h^2(2j+1)\equiv0\pmod q .
\]
For \(p=3,5,7,11,13,17,19,23,29,31\), there are **zero** such triples \(j,l\in J_p,\,1\le h\le10\). The certificate checks this polynomial residue for each triple. An independent calculation lifts the square roots at each prime power one digit at a time and counts the number of forbidden starts in each block of eleven consecutive parameters. The successive minimum cyclic distances between eligible roots are \(447541,30298,1110,335,37,11,24,50,56,20\), respectively. Thus each of ten primes can obstruct at most one of the eleven squares. At least one endpoint gives the complete factorial divisibility. [Prime-power verifier](square_parameter_packet.py) · [Lean statement and proof](lean/SquareParameterPacket.lean)

The verifier also gives a conventional refinement to input width **65**. For each possible maximizing \(j\), write \(b=v_p(j!(d-1-j)!)\). Begin at \(e=\max(1,1+v_p((K-d)!)-b)\). If \(2n\equiv2j+1\bmod p^e\), the valuation of \(P\) is at least
\(\sum_{i=d}^{K-1}\min(e,v_p(2j+1-2i))\) because \(p\) is odd. Replace \(e\) by the larger of its current value and one plus this sum minus \(b\). Iteration terminates since the sum is bounded. If \(p^e>2d-1\), the \(p\)-valuation of the first \(d\) factors is fixed, and the first \(e\) digit levels of \(m=n-d\) supply at least \(v_p(C_{d-1-j})\) carries. Indeed \(m\equiv(p^\ell-1)/2-(d-1-j)\bmod p^\ell\) at every level \(\ell\le e\), and the addition of \(m\) to itself carries at that level exactly when the addition of \(d-1-j\) to itself does. The computed obstruction again covers at most ten endpoints. The Lean theorem above uses width 70.
