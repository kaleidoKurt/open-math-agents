# A bounded-height obstruction to obtaining the required endpoint from finite prime tests

Write \(C(n)=\binom{2n}{n}\), \(D_H(n)=\prod_{j=0}^{H-1}(n-j)\), and \(\kappa_p(n)=v_p(C(n))\). For any \(Q\ge2H\ge6\) there is an ordinary integer \(n\ge H\) such that

\[
 \log n\ll (H\log(2H)+Q)\log(2+H\log(2H)+Q),
\]

every prime \(q\le Q\) passes the full descending inequality for \(D_H(n)\), and \(v_3(n-2)=1>\kappa_3(n-2)=0\). Moreover **every** subwindow inside these \(H\) sites passes its own descending inequality at **every** tested prime other than 3. Taking \(Q=\lceil H\log(2H)\rceil\) gives \(\log n\ll H(\log H)^2\). Consequently none of these examples belongs to any residue family that locally protects all the top three sites, irrespective of its retained fraction or period.

## Short ternary representatives

For every integer \(U\ge2\) coprime to 3, every residue modulo \(U\) has a nonnegative representative with at most \(O(\log(2U)\log\log(3U))\) ternary digits, all zero or one. Here is a proof for the precise digit set and arbitrary composite modulus. It uses the same Fourier principle as the Chung–Diaconis–Graham random affine walk; their original displayed model uses multiplier two and different increments. [Chung, Diaconis and Graham, *Random walks arising in random number generation*](https://doi.org/10.1214/aop/1176992088)

Take \(L=2+\lceil\log_3 U\rceil\). For a nonzero frequency \(h\pmod U\) write

\[
 \phi(h)=\prod_{i=0}^{L-1}|\cos(\pi 3^ih/U)|.
\]

Call an index far if the distance of \(3^i h/U\) from the integers is at least \(1/6\), and put \(\rho=\cos(\pi/6)<1\). Every nonzero frequency has some far index: while points remain near integers the distance is multiplied by three, starting from a distance at least \(1/U\). In a consecutive near run the fractional parts stay on the same side, since tripling a point in \([0,1/6)\) gives a point in \([0,1/2)\) and the reflected assertion holds at one. The corresponding ternary digits of \(h/U\) are therefore all zero or all two in each such run. With \(k\) far positions there are at most \(2\binom Lk6^k\) possibilities for the first \(L\) ternary digits: choose the positions, freely choose these \(k\) digits, and choose each of at most \(k+1\) constant near runs. Each word specifies at most one residue \(h\) because \(3^{-L}<1/U\), and \(\phi(h)\le\rho^k\).

Use \(B\) consecutive blocks of \(L\) independent fair zero-one digits. The absolute Fourier coefficients of their sum of powers of three are \(\prod_{r=0}^{B-1}\phi(3^{rL}h)\). Multiplication by \(3^{rL}\) permutes nonzero residues. Hölder's inequality therefore bounds their total over \(h\ne0\) by

\[
 \sum_{h\ne0}\phi(h)^B\le 2\{(1+6\rho^B)^L-1\}<1
\]

for \(B=O(\log(2L))\) with a sufficiently large absolute constant. Fourier inversion now gives strictly positive probability in every residue. The modulus one case uses representative zero.

## All the finite descending inequalities at one integer

Let \(K\ge2\) exceed \(\log_3(2H)\) and dominate \(\sum_{i<H}v_3(1-2i)\). One may take \(K=O(H)\), by counting a single residue class of \(i\) at each power of 3 up to \(2H\). Put

\[
 n=(3^K+1)/2+3^K u.
\]

The descending valuation at 3 is exactly the indicated sum, while all lowest \(K\) carry flags of the endpoint are positive. If \(u\) has only ternary digits zero and one, then \(n-2=(3^K-3)/2+3^K u\) has units digit zero, valuation one and zero carries anywhere.

For each other prime \(q\le Q\), set \(a_q=\lceil\log_q(H+1)\rceil\) and \(E_q=a_q+v_q(H!)\). Prescribe \(n\equiv-1\pmod{q^{E_q}}\). The \(q\)-valuation of every \(n-i\) is now exactly \(v_q(i+1)\). At every shifted endpoint \(n-d\), \(0\le d<H\), the base-\(q\) digits in positions \(a_q,\ldots,E_q-1\) equal \(q-1\) and supply at least \(v_q(H!)\) carries. The total demand of any subwindow lies below this bound. At \(q>H\) the demand is zero.

These prescriptions amount to one residue condition on \(u\) modulo \(U=\prod_{q\le Q,q\ne3}q^{E_q}\), coprime to three. The factorial valuations contribute at most \(\log(H!)\) to \(\log U\). The extra exponents for \(q\le H\) contribute \(O(\pi(H)\log(2H)+\vartheta(H))=O(H)\). Those for \(q>H\) contribute \(O(Q)\) by Chebyshev. Apply the digit lemma to this residue for \(u\), which yields the stated height bound. In particular this result requires neither a separate integer for each prime nor an unspecified completion of the digits above a CRT threshold.

For a finite check, at \(H=6,Q=12,K=8\) one such integer is \(n=10212927647999\). Every claimed small-prime and shifted inequality passes. The unrestricted parent fails, for example at \(p=5393\), with valuation one in \(D_6(n)\) and zero in \(C(n)\). A separate modular reachability computation covered every residue for each of the 1,666 moduli \(2\le U\le2500\) coprime to three, in at most 15 zero-one ternary digits.

## The remaining supply question

The construction does not assert the parent divisibility at primes above \(Q\); for such primes the descending and self-site tests at their divisible site can still fail together. A single bad offset also leaves open the occurrence of long good runs elsewhere in the window. Thus this result delimits an approach to locating an endpoint in a locally protective region, while the original all-prime implication remains open.

Here is one sufficient population condition which allows arbitrarily separated witnesses. At \(M=\lfloor H/3\rfloor\), for any fixed \(\epsilon>0\) the period construction yields \(P_H\le\exp((4/3+\epsilon)H)\) with a complement of at most \(C_\epsilon P_H/\log H\) residues. Indeed use a small fixed cutoff \(U=\eta H\) in the proof, with \(\eta<1/5\) sufficiently small that its extra log-period cost \(O(\eta H)\) is below \(\epsilon H/2\). For the small primes take the permitted exponent \(\lceil3\log H/\log p\rceil\), so their total exclusion is at most \(H\pi(\eta H)/H^3\). The large-prime two-digit exclusions then have total fraction \(O_\eta(1/\log H)\); the small-prime exclusions are \(o(1/\log H)\). At this target width the critical interval is empty. If, for cofinally many \(H\), the genuine width-\(H\) endpoints occupy more than \(C_\epsilon P_H/\log H\) distinct residues modulo this explicit \(P_H\), they must meet the permitted family and #727 follows. Bare #396 supplies at least one residue at each width, with no proved lower bound of this size. The known height implication uses the full descending premise and an ineffective, fixed-set estimate for parts of polynomial values; its effective version has a different exponent. [Protective-period argument](../PeriodThreshold.md) · [Bugeaud, Evertse and Győry, Theorems 2.1–2.2](https://arxiv.org/html/1708.08290#S2.SS1)
