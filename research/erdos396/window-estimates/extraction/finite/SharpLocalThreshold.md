# Which top sites follow from the descending condition at each prime?

Write \(C(x)=\binom{2x}{x}\), \(\kappa_p(x)=v_p(C(x))\), and \(D_M(n)=\prod_{i=0}^{M-1}(n-i)\). Take \(n\ge M\ge L\ge1\) and consider the first \(L\) sites \(x=n-j\), \(0\le j<L\). For a single offset put
\[
 A_p(M,j)=v_p(j!)+v_p((M-1-j)!).
\]
Call the offset safe when \(\kappa_p(j)\le A_p(M,j)\) for every prime. For \(L\ge2\) the **least width at which every one of the first \(L\) offsets is safe** is
\[
 M_*(L)=L+\max\{p\text{ prime}:p\le2L-2\}.
\]
For \(L=1\) the answer is \(M_*=1\). In particular \(M_*(18)=49\), \(M_*(19)=50\), and width \(M=19\) certifies the first seven sites by this criterion. At \(M=49,L=19\) the last of those sites fails the criterion at \(p=31\). At \(M=19,L=8\) it fails at \(p=13\).

## Safe high valuations, uniformly in the endpoint

Suppose \(p^e\Vert x\) and \(p^e>\max(M,2j)\). Every remaining term of \(D_M(n)\) has the \(p\)-valuation of its nonzero displacement from \(x\), so its full demand is \(e+A_p(M,j)\). The base-\(p\) digits of \(x+j\) concatenate the upper digits of \(x\) with the low digits of \(j\), and \(2j<p^e\) prevents a carry between those two parts when doubling. Hence \(\kappa_p(n)=\kappa_p(x)+\kappa_p(j)\). The descending test at \(p\) forces \(\kappa_p(x)\ge e\) at each safe offset. The guard on \(2j\) matters for this exact identity at general widths. At \(M\ge M_*(L)\) it follows from \(p^e>M\), since Bertrand gives \(\max\{p\le2(L-1)\}>L-1\).

At bounded valuations \(p^e\le M\), supplying \(\lfloor\log_p M\rfloor\) carries at each relevant \(n-j\) suffices. Only primes \(p\le M\) remain. For each of them an index class in an arbitrary positive-step progression can place that many high base-\(p\) digits equal to \(p-1\) in all the offsets simultaneously. More explicitly write the step as \(p^v d'\), \(p\nmid d'\), put \(k=\lfloor\log_p M\rfloor+1,\ b=\lfloor\log_p M\rfloor\), and choose an index modulo \(p^{k+b}\) so that the quotient of the endpoint by \(p^v\) is \(-1\bmod p^{k+b}\). Such a choice exists because \(d'\) is a unit. Subtracting \(j<L\) decreases the quotient by at most \(j\) (for \(j=0\) there is no decrease). Because \(j<p^k\), this leaves all \(b\) digits in positions \(v+k,\ldots,v+k+b-1\) equal to \(p-1\). Only endpoints large enough for the sites to be nonnegative are counted. The Chinese remainder theorem combines these index classes over \(p\le M\). A progression of actual descending endpoints of length
\[
 \prod_{p\le M}p^{\,2\lfloor\log_p M\rfloor+1}
\]
contains an endpoint whose first \(L\) sites all divide their own central binomial coefficients. This product is \(\exp(O(M))\), since its logarithm is at most \(3\pi(M)\log M\). The supplied earlier proof of grouped digit forcing gives the same argument in Lean. [Grouped digit proof](./lean/OfficialProof.lean)

## Exact optimum for the first \(L\) sites

For every \(p,j\) there are at most \(\lfloor\log_p(2j)\rfloor\) carries for \(j\ge1\). Set \(t=\lfloor j/p\rfloor\). The inequalities \(2j<2p(t+1)\le p^{t+2}\) follow from \(p^{t+1}\ge2(t+1)\). Consequently \(\kappa_p(j)\le t+1\le v_p(j!)+1\). The case \(j=0\) is immediate. At \(M=M_*(L)\), the left block length \(M-1-j\) is at least the greatest prime at most \(2L-2\). Thus every \(p\le2j\) supplies at least the one potentially missing valuation in this left block, while every \(p>2j\) has \(\kappa_p(j)=0\). Larger \(M\) only increases the margin.

Conversely take \(j=L-1\ge1\) and let \(p\) be the greatest prime at most \(2j\). We have \(j<p\le2j\) by Bertrand when \(j\ge2\), and \(p=2\) when \(j=1\). Therefore \(\kappa_p(j)=1\) and \(v_p(j!)=0\). At every smaller width \(L\le M<L+p\) also \(M-1-j<p\), giving \(A_p(M,j)=0\). The uniform arithmetic construction below realizes this defect at every term of a long progression while controlling any prescribed finite prime set.

## Counterexamples with every prescribed finite prime test satisfied

Fix arbitrary \(M,j,p\) with \(0\le j<M\) and \(\kappa_p(j)>A_p(M,j)\). Fix an arbitrary length \(H\ge1\) and finite prime cutoff \(P\). There is a positive-step progression of \(H\) endpoints \(n\ge M\) such that every \(q\le P\), and also \(p\), passes the full descending valuation test \(v_q(D_M(n))\le\kappa_q(n)\), yet every \(x=n-j\) fails \(v_p(x)\le\kappa_p(x)\).

Take arbitrarily large prime \(K>\max(P,2)\) and put \(c=p^{K+1}(p^K-1)\), \(x=cu\). For \(1\le t\le p^K\), the lower \(K\) digits of \((p^K-1)t=(t-1)p^K+(p^K-t)\) complement the upper \(K\) digits. Hence their total digit sum is \(K(p-1)\). Prescribe \(p\nmid u\) and \(2u\le p^K\). Applying the digit-sum identity at both \(u\) and \(2u\) gives exactly \(\kappa_p(x)=K\); multiplying by \(p^{K+1}\) shifts the digits. Meanwhile \(v_p(x)=K+1\). For \(p^{K+1}>\max(M,2j)\) the endpoint supply and demand are \(K+\kappa_p(j)\) and \(K+1+A_p(M,j)\). The parent descending test therefore passes at \(p\).

For every prime \(q\le P\), \(q\ne p\), write \(a_q=v_q(p-1)\). Then \(v_q(c)=a_q\). In fact if \(q\mid p-1\) then \((p^K-1)/(p-1)\equiv K\bmod q\) is a unit. Otherwise the order of \(p\bmod q\) divides \(q-1<K\) and exceeds one, so it does not divide the prime \(K\). These arguments include \(q=2\).

Choose the unique \(r_q\in[-q^{a_q},-1]\) congruent to \(j\bmod q^{a_q}\). Its negativity ensures that every \(r_q-i\), \(0\le i<M\), is nonzero. Take \(f_0\) with \(q^{f_0}>M-r_q\) and let \(f=f_0+\sum_{i=0}^{M-1}v_q(i-r_q)\). Request \(n=j+cu\equiv r_q\bmod q^f\). Its demand at \(q\) is exactly the finite sum in \(f-f_0\), whereas its digits in positions \(f_0,\ldots,f-1\) are all \(q-1\) and force at least this many carries. The congruence has a solution for \(u\) modulo \(q^{f-a_q}\) because \(v_q(c)=a_q\) and \(q^{a_q}\mid r_q-j\). This compatible negative residue is essential when \(q\mid p-1\) and \(q\nmid j+1\).

Combine all the congruences with \(u\equiv1\bmod p\). Their product modulus \(U\) depends on \(M,j,p,P\) alone. Choose \(K\) sufficiently large that \(2HU\le p^K\); all the congruences above still apply. The least positive CRT solution \(u_0\le U\) yields \(H\) admissible consecutive progression terms \(u_0+tU\). This proves the assertion. All-prime descending divisibility of these counterexamples is unknown. The example rules out finite-prime substitutes for it at unsafe widths.

The standard-library verifier found the predicted threshold at every \(2\le L\le99\). It independently checked all 64 constructed terms against every prime through 97 for \((M,j,p)=(49,18,31),(19,7,13),(2,1,2)\) via Legendre floor sums. The first two use \(K=101\) and have 421- and 285-digit first endpoints. [Construction and verifier](./finite_counter.py)
