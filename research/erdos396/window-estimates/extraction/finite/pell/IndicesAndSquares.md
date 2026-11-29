# Which Pell indices protect a factorial square?

Put \(\alpha=5+\sqrt{24}\), write \(\alpha^r=U_r+V_r\sqrt{24}\), and let \(n_r=2+49V_{2r}^2\). At width 19 we count exactly which indices pass the residue test. We also bound the number of genuine width-57 ordinary witnesses that could fail to give a width-19 factorial square. The bound holds in every arithmetic progression of indices, regardless of its starting point or spacing. A supply of genuine witnesses at large widths remains open. [Pell construction](README.md) · [Arithmetic obstruction and exact registered target](https://github.com/kaleidoKurt/open-math-agents/blob/e31b11983648c743fd4a9d9268fd3c6bdf827ee0/research/erdos396/window-estimates/extraction/finite/CofinalResidues.md)

## An index progression at every width

For each \(d\ge4\) there is an explicit positive integer \(M_d\) with \(\log M_d=o(d)\) such that every \(r\) divisible by \(M_d\) passes all residue restrictions of the width-\(3d\) supply hypothesis. In particular, just one such \(r\) with \(n_r\ge3d\) and \(n_r(n_r-1)\cdots(n_r-3d+1)\mid\binom{2n_r}{n_r}\), for arbitrarily large \(d\), would settle both #727 and #396.

For odd primes \(p\le 2d-1\) set
\[
 h_p=1+\max_{0\le j<d} v_p(|3-2j|),\qquad t_p=\lceil h_p/2\rceil .
\]
Every integer \(a\le2d\) has a multiple in \([d,2d]\). Applying this to the largest power of \(p\) up to \(2d\) gives
\[
 1+v_p((2d)!)-v_p((d-1)!)\ \ge\ 1+\lfloor\log_p(2d)\rfloor\ \ge\ h_p.
\]
Thus \(n_r\equiv2\bmod p^{h_p}\) excludes all the high congruences \(2n_r\equiv2j+1\). It suffices to have \(p^{t_p}\mid V_{2r}\).

For \(p\ge5\), let \(m_p=p-(\frac{24}{p})\). The reduction of \(\alpha\) is in the norm-one group, of order \(p-1\) in the split algebra and \(p+1\) in the quadratic field. Hence \(p\mid V_{2m_p}\). At \(p=3\) direct multiplication gives \(3\mid V_6\). Whenever \(p^s\mid V_k\) with \(s\ge1\), the binomial expansion of \((U_k+V_k\sqrt{24})^p\) gives \(p^{s+1}\mid V_{kp}\). The addition formula also shows \(V_k\mid V_{kb}\) for every positive \(b\). We may therefore take the least common multiple of \(3^{t_3}\) and the integers \(m_p p^{t_p-1}\) for \(5\le p\le2d-1\).

To bound its size, write \(x=2d\). Only \(p\le\sqrt{x}\) can have \(t_p>1\), and their extra prime powers cost \(O(\sqrt{x}\log x)\) in the logarithm. The least common multiple of all \(p-1,p+1\) for primes \(p\le x\) has logarithm \(o(x)\). Indeed prime powers of exponent at least two contribute \(O(\sqrt{x}\log x)\). For any fixed \(A>2\), primes \(q\le x/A\) cost \(O(x/A)\) by Chebyshev's estimate. A larger prime divisor \(q\) of \(p\pm1\) gives two primes \(q,kq\pm1\) for some \(1\le k\le 2A\). For each fixed \(k\) and sign their proportion among primes tends to zero. To see this, sieve by a fixed finite set of odd primes \(\ell\nmid k\). One reduced class of \(q\bmod\ell\) makes \(\ell\mid kq\pm1\). The prime number theorem in the finitely many progressions bounds the upper proportion by \(\prod_\ell(1-1/(\ell-1))\). The exceptions where \(kq\pm1=\ell\) are finite. Increasing the sieve set sends the product to zero. The contribution for each fixed \(A\) is therefore \(o_A(x)\). Letting \(A\) grow proves the claim.

The earlier Pell theorem gives indices in any prescribed set of multiples that meet the ordinary test at every prime in a finite list. Its width parameter can be any \(L\) at most the endpoint of the chosen initial index. Increase the initial multiple of \(M_d\) until its endpoint exceeds \(3d\), and apply that theorem. Thus for every \(d\) and every fixed cutoff there are infinitely many indices on this protected progression passing all ordinary prime tests through the cutoff. The outstanding part is control of the remaining prime divisors. [Finite-prime theorem](lean/PellFinite.lean)

## Width 19

For \(d=19\) the exact permitted fraction among Pell indices is
\[
 \frac{26829245698909}{32857631007201}=0.8165301294\ldots .
\]
The smallest positive modulus containing any entirely permitted residue class is **693**. Its permitted classes are \(0,63,315,378,630\bmod693\). Here an entirely permitted class means that every index in it passes the explicit residue conditions.

The verifier iterates the invertible recurrence \((u,v)\mapsto(49u+240v,10u+49v)\) from \((1,0)\) modulo each of the eleven prime powers in the arithmetic theorem. It uses \(n_r=2+49v^2\). For each local period \(T\) it lists the bad indices. A class modulo \(m\) meets a local bad class exactly when their residues agree modulo \(\gcd(m,T)\). Testing all \(m\le693\) proves minimality. Inclusion–exclusion with the Chinese remainder theorem gives the displayed fraction. These are counts of Pell indices. The frequency of complete width-57 descending witnesses among them is unknown. [Exact calculations and primality certificate](protected_indices.py)

A second computation starts from \(n_0=2,n_1=4902\) and uses \(n_{r+2}=9602n_{r+1}-n_r-9400\) modulo each prime power. It recovers the same excluded indices in every local cycle. The least common multiple of all pairwise greatest common divisors of the seven active periods is 693. After fixing \(r\bmod693\), the remaining periods are pairwise coprime. Multiplication of their allowed proportions in each of the 693 classes, followed by averaging, gives the same exact fraction.

The first positive index in those five classes, \(r=63\), fails already at offset 15. Put \(x=7U_{126}\) and \(q=(x+19)/26\). Then \(q\mid n_{63}-15\), since \(24(n_{63}-15)=(x-19)(x+19)\) and \(q\) is coprime to 24. Both possible base-\(q\) carry levels give zero. The factorization of \(q-1\) and an element of order \(q-1\) certify its primality in the linked verifier. Thus this 251-digit endpoint passes the residue test and fails the required descending divisibility.

## Counting ordinary witnesses that fail to give a square

Fix \(d\ge4\). Call an index exceptional if \(n_r\ge3d\), its width-\(3d\) descending product divides \(\binom{2n_r}{n_r}\), and \((n_r!)^2\nmid(2(n_r-d))!\). At \(d=19\), every progression \(a+ht\), \(0\le t<H\), \(a\ge0,\ h\ge1\), contains at most
\[
 O\!\left(H^{\log(15)/\log(29)}\log(2H)\right)
\]
exceptional indices, with an absolute implied constant. The exponent is \(0.80422105\ldots\). In particular, a supply of \(H^{0.805}\) genuine width-57 ordinary witnesses in progressions of unbounded length would give infinitely many width-19 factorial squares. All indices in the progression may lie in one of the coarse excluded residue classes.

For general \(d\), take the maximum \(s_d\) of \(\log((p+1)/2)/\log p\) over the odd primes \(p\le2d-1\) whose local exclusion meets the Pell orbit. If there are none, there are no exceptional indices. Otherwise the bound for every progression is \(O_d(H^{s_d}(1+\log H)^{b_d})\) for a constant \(b_d\) depending only on \(d\). One ordinary population of size \(H^{s_d+\epsilon_d}\) along arbitrarily long progressions for each of arbitrarily large \(d\), with any fixed \(\epsilon_d>0\) at each width, would settle both original questions.

**Which digits must be small.** Write \(n=n_r\), \(m=n-d\), \(W=n(n-1)\cdots(n-d+1)\). At a failed square choose a prime with \(v_p\binom{2m}{m}<2v_p(W)\). The pointwise proof shows that this prime is odd, is at most \(2d-1\), and admits an offset \(j<d\) with \(2n\equiv 2j+1\pmod{p^e}\), where \(e=1+v_p((2d)!/(d-1)!)\). Indeed \((2d)!W\mid\binom{2n}{n}\). The binomial shift identity gives excess valuation in the odd numerator at the selected prime, and removing one factor of largest order yields that congruence. Also \(p\mid n-i\) for some \(i<d\). As \(p^e>2d\), for each \(i<d\) we have \(v_p(n-i)=v_p(|2j+1-2i|)\). Thus \(v_p(W)=B_{p,j}\) is fixed by \(p,j,d\). The base-\(p\) expansion of \(m\) has at most \(2B_{p,j}-1\) digits greater than \((p-1)/2\), because each such digit forces a carry in \(m+m\). [Pointwise valuation proof](../lean/HigherResidueProof.lean)

**Why the Pell map preserves the varying digits.** Two identities from its norm give
\[
 n_r-2=49V_{2r}^2,\qquad 24n_r+1=49U_{2r}^2,\qquad
 (49V_{4r})^2=4(n_r-2)(24n_r+1).
\]
The listed high congruence bounds both factors on the right in \(p\)-adic order strictly below \(e\). For the first, \(0<|2j-3|<2d\). For the second it suffices to prove \(p^e\nmid24j+13\). This is immediate for \(p=3\). For \(p\ge5\) one has \(e\ge2\). If \(d\ge3p\), put \(k=\lfloor d/p\rfloor\). Then \(e\ge k+1\) and \(p^k\ge5^k>24(k+1)\), giving \(p^e>24d\). If \(d<3p\) and \(p\ge7\), divisibility by \(p^2\equiv1\pmod{24}\) would require a positive cofactor at least 13, while \(13p^2>72p>24j+13\). At \(p=5\), \(d\le13\) gives \(24j+13<325\). At \(d=14\) the interval \([14,28]\) contains 15, 20 and 25, giving \(e\ge5\). This exhausts the cases.

Let \(T\) be the period of \((U_{2r},V_{2r})\) modulo \(p^e\). On every locally excluded class \(r=b+T u\), \(0\le b<T\), the preceding identities give \(b>0\) and \(v_p(V_{4b})<e\). Since \(p^e\mid V_{2T}\), for unequal indices in the class
\[
 v_p(n_{b+Tu}-n_{b+Tv})
 =c_b+v_p(u-v),\qquad c_b=v_p(49)+v_p(V_{4b})+v_p(V_{2T}).
\]
Indeed \(n_r-n_s=49V_{2(r+s)}V_{2(r-s)}\) for \(r>s\). The first Lucas factor has the fixed order of \(V_{4b}\) by periodicity. The second has order \(v_p(V_{2T})+v_p(u-v)\) by Lucas lifting. The earlier Lean theorems prove this distance identity and the resulting permutation of the variable digit blocks. [Distance identity and lifting](lean/PellOrbit.lean) · [Distance on a progression](lean/PellFinite.lean) · [Digit permutation](lean/LocalPermutation.lean)

Split the given index progression by its parameter residues mod \(T\). Each resulting class has \(u=u_0+h't\) for some positive integer \(h'\). Put \(L=c_b+v_p(h')\). In that class, \(n_r-d\) has fixed digits below position \(L\), and its next \(k\) digits run through every word once as \(t\) runs through a complete residue system mod \(p^k\). This follows from the distance identity by injectivity on two finite sets of the same size. Lean checks the critical product and the digit permutation for every positive spacing and admissible fixed shift. At width 19 the integer verifier independently checks the next two digits on every excluded class with spacings 1 and \(p\). [Lean proof](lean/SquareDigits.lean) · [Replay](replay_lean.py) Positions with \(n_r<d\) may be omitted, or the same congruences may be taken for the integer \(n_r-d\).

With \(g=(p+1)/2\) there are at most \(\sum_{l\le 2B_{p,j}-1}\binom{k}{l}(p-g)^l g^{k-l}\) permitted words, taking \(0\le l\le k\) in the sum. Choose \(p^{k-1}<H\le p^k\). Each word occurs at most once in each part of the original progression. Summing over the fixed primes, residues and offsets proves the general estimate. At width 19 the verified local enumeration leaves exactly \(3,11,13,17,19,23,29\). The largest exponent occurs at 29. There \(B_{29,j}=1\), since there is at most one multiple of 29 in the 19-site window and the signed odd differences have absolute value at most 37. All smaller exponents absorb their logarithmic factors. This proves the stated width-19 bound. The exponent improves on the coarse local fraction because the proof also counts the missing carries of a genuine failed square.

## A condition on the index alone

For every fixed \(d\), there is a constant \(C_d\) such that any genuine ordinary width-\(K\) witness \(n_r\), \(r\ge1\), with \(K>C_d\log(2+r)\) gives \((n_r!)^2\mid(2(n_r-d))!\). In particular a sequence of genuine witnesses with \(K/\log(2+r)\) unbounded suffices for the full infinitude in #727. This gives an index range for a single Pell orbit even when its endpoints grow faster than \(\exp(CK)\) for every fixed \(C\).

For each fixed \(j<d\) put \(Z=\alpha^{4r}\). The norm identity gives
\[
 48Z(2n_r-2j-1)=49Z^2+(46-96j)Z+49 .
\]
At each fixed odd \(p\le2d-1\), both roots \(\xi\) of the quadratic are nonzero. In a splitting field at a place above \(p\), \(Z\) is a unit. Nonunit roots contribute bounded valuation to \(Z-\xi\). For a unit root, apply Yu's theorem on \(p\)-adic logarithms to \(\alpha^{4r}\xi^{-1}-1\). This expression is nonzero because \(2n_r-2j-1\) is odd. Its valuation is \(O_{p,j}(\log(2+r))\), including multiplicities when a root repeats. The constants for the coefficients and the ramification index are fixed. One may extend the field by a fourth root of unity to meet Yu's field condition at odd primes. It follows that \(v_p(2n_r-2j-1)=O_{p,j}(\log(2+r))\). [Yu, *p-adic logarithmic forms and group varieties II*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf)

For a failed square the general endpoint theorem forces some \(p\le2d-1\) and \(j<d\) with
\[
 v_p(2n_r-2j-1)\ \ge\ 1+v_p((K-d)!)-v_p((d-1)!).
\]
For \(K\ge3d\) the binary hypothesis of that theorem holds. The displayed lower bound grows at least as fast as \(K/p-O_d(1)\), and there are only finitely many \(p,j\). This proves the stated index condition. Along a sequence with unbounded ratios the endpoints are unbounded, since \(K\le n_r\); a subsequence supplies infinitely many starts at each fixed width. [General prime-power theorem](https://github.com/kaleidoKurt/open-math-agents/blob/7c6e2c3c7d9ec7140c58a602183281f147fa0e3a/research/erdos396/window-estimates/extraction/finite/lean/PairedEndpoints.lean)
