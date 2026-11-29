# Short arithmetic progressions at width \(3L-2\)

Put \(M=3L-2\), \(D_M(n)=\prod_{i<M}(n-i)\), \(C(n)=\binom{2n}{n}\), and \(\kappa_p(n)=v_p(C(n))\). Indices are \(0\le t<H\) and endpoints \(n_t=a+dt\) with \(a\ge M,d\ge1\). A local obstruction at \(p\) means \(v_p(D_M(n_t))\le\kappa_p(n_t)\) and \(v_p(n_t-j)>\kappa_p(n_t-j)\) for some \(0\le j<L\).

At this safe width, an actual progression with a local obstruction at every index can have length \((1-o(1))L\), even if descending tests at every prime below any prescribed cutoff must pass. The truncated digit problem admits length \(\exp((1/\log 2-o(1))(\log L)^2)\). Its extension to a single genuine integer progression of that length remains open. Indeed, at the shorter length \(H=\lceil M^{C\log\log M}\rceil\), \(C>1/\log 2\), there are only \(O_{L,H,\epsilon}(X^\epsilon)\) possible genuine pairs \((a,d)\) in *any* square of side \(X\), for sufficiently large fixed \(L\). All logarithms without a subscript are natural.

## Half-integer anchors

Choose a prime \(p\ge5\), \(m=(p-1)/2\), \(j=(p+1)/2<L\), with \(j+p<M\le j+2p\). The primes in \((3L/2,7L/4)\) all qualify for sufficiently large \(L\). Write
\[
h=(p^2+1)/2,\qquad n=h+p^2z,\qquad n-j=p(m+pz).
\]
Exactly two offsets in the descending window hit \(p\), namely \(j\) and \(j+p\). Each has valuation one because \(m,m-1\) are units. Doubling the low two digits \(j,m\) of \(n\) gives two carries, so the parent passes independently of \(z\ge0\). The site \(n-j\) fails at \(p\) exactly when *every* digit of \(z\) is at most \(m\). This uses Kummer's criterion for doubling.

## A genuine one-prime progression with all ancillary descending tests

Fix an arbitrary finite prime cutoff \(P\). For \(q\le P,\ q\ne p\), put \(f_q=\max(v_q(M!),1+\lfloor\log_q M\rfloor)\) and \(U=\prod q^{f_q}\). At \(n\equiv-1\bmod q^{f_q}\) the demand is \(v_q(M!)\) and the bottom \(f_q\) digits supply at least \(f_q\) carries. Thus we need \(z=B+tD\), with \(B\equiv(-1-h)/p^2\bmod U\) and \(D\equiv0\bmod U\).

Take \(K\ge1\) with \(p^K\equiv1\bmod U\), and a positive representative \(b\) of the required residue for \(B\). Define
\[
B=\sum_{i=0}^{b-1}p^{Ki},\qquad D=\sum_{i=b}^{b+U-1}p^{Ki}.
\]
These have disjoint digit supports and the desired residues. For \(0\le t\le m\), all digits of \(B+tD\) belong to \(\{0,1,t\}\) and are at most \(m\). Thus \(a=h+p^2B,\ d=p^2D\) give a genuine local obstruction at every one of \(H=m+1\) indices, and every \(q\le P\) passes the parent. If necessary increase \(b\) by \(U\) to ensure \(a\ge M\). Taking the largest prime \(p\le2L-3\) gives \(H=(1-o(1))L\) by the prime number theorem. For a fixed anchor prime, \(m+1\) is optimal: after removing the fixed initial digits of \(B+tD\) below \(v_p(D)\), the next digit is distinct on every set of at most \(p\) consecutive indices. Only \(m+1\) digit values are allowed.

## Quasi-polynomial lower bound for the finite-digit sieve

Take \(\mathcal P=\{p:3L/2<p<7L/4,\ p\ {\rm prime}\}\), and inspect the lowest \(k\) digits of each \(z_p=(n-h_p)/p^2\). Choose independently uniform \(b_p\bmod p^k\). Prescribe
\[
 a\equiv h_p+p^2b_p,\qquad d\equiv p^2\pmod{p^{k+2}}\quad(p\in\mathcal P).
\]
For each \(q\le P\) outside \(\mathcal P\), impose \(a\equiv-1,\ d\equiv0\bmod q^{f_q}\) as above. CRT produces positive integer \(a,d\), arbitrarily large as required, with *all* the selected and ancillary descending tests passed, on every index. For a fixed \(t\) the probability that all \(k\) inspected digits at \(p\) are small is \(\theta_p^k\), where \(\theta_p=(p+1)/(2p)>1/2\). These events are independent across primes. The expected number of indices having no such prime is at most
\[
 H\exp(-|\mathcal P|2^{-k}).
\]
For any fixed \(\beta>3\), let \(k=\lfloor\log_2 L-\beta\log_2\log L\rfloor,\ H=L^k\). Then \(H\le p^k\) at every selected prime, \(|\mathcal P|\gg L/\log L\), and \(|\mathcal P|2^{-k}\gg(\log L)^{\beta-1}>\log H\) for large \(L\). Some fixed tuple of translates therefore covers every index. At \(L=4096,k=2\) a fixed, reproducible selection uses 115 primes and covers all \(16{,}777{,}216\) indices. [Integer and finite-digit verifier](./verify.py)

The common anchors themselves force \(W=\prod_{p\in\mathcal P}p^2\) to divide both \(2a-1\) and \(d\). Its logarithm is \(\asymp L\) by the prime number theorem. In particular even the smallest positive solution has \(\log a\gg L\), while the inspected moduli have \(\log(p^{k+2})=O((\log L)^2)\). Every base in the construction necessarily has \(\gg L/\log L\) further digits above the inspected suffix. Taking a favorable short representative cannot remove them.

**Finite congruences cannot certify the prospective obstructions.** Fix *any* compatible congruences prescribing finitely many low digits of \(a,d\), any finite prime set \(S\), and any finite \(H\). There is a completion in which every top site and every parent passes at *every* \(p\in S\). Fix a positive admissible \(d\). For a given \(p\in S\), let \(s\) be its prescribed suffix depth for \(a\) (zero if absent) and choose \(b\) inside \((Hd+M,\ p^v-Hd-M)\) agreeing with the prescribed suffix modulo \(p^s\), with \(v\) sufficiently large. Impose
\[
 a\equiv b+p^v(p^{Mv}-1)\pmod{p^{(M+1)v}}.
\]
All \(a+dt-i\), \(0\le i<M\), have lower \(v\)-digit residue strictly between 0 and \(p^v\), hence valuation \(<v\), and all share the next \(Mv\) digits equal to \(p-1\). Each supplies at least \(Mv\) carries. This covers even the entire descending demand, which is \(<Mv\). CRT combines these extensions with the original suffixes at the remaining primes. Consequently no family of favorable low-digit congruences at fixed primes, even absolutely accurate about the parents, forces genuine failure by those primes.

## How rare actual completions must be

The following estimate allows a different prime and a different site at every index, and requires the parent to pass only at the prime used there.

**A bound for a single prime.** At a genuine obstruction let \(x=n-j,\ e=v_p(x)\). Necessarily \(p^e\le M\). Otherwise the other \(M-1\) valuations sum to \(v_p(j!)+v_p((M-1-j)!)\) and \(\kappa_p(n)=\kappa_p(x)+\kappa_p(j)\) by digit concatenation since \(2j<p^e\). If \(p>2j\), then \(\kappa_p(j)=0\). Otherwise \(p\le2j\le M-1-j\) and \(\kappa_p(j)\le1+\lfloor j/p\rfloor\le1+v_p(j!)\): putting \(u=\lfloor j/p\rfloor\), we have \(2j<2p(u+1)\le p^{u+2}\), so there are at most \(u+1\) carries. The flank factorials therefore cover \(\kappa_p(j)\); the parent would force \(\kappa_p(x)\ge e\).

Put \(E_p=\lfloor\log_p M\rfloor,\ \theta_p=\lceil p/2\rceil/p,\ \sigma_p=-\log\theta_p\). A bad \(x\) has at most \(E_p-1\) digits exceeding \((p-1)/2\), since each such digit forces a carry. This includes \(p=2\). Let \(R=\log H/\log M\), \(v=v_p(d)\), \(w=\max(v,\lceil\log_p L\rceil)\), \(b=w-v\), and \(m=\lfloor\log_p H\rfloor-b\). For an index \(t\), every top site yields one of just two upper quotients upon division by \(p^w\), namely \(V_t=\lfloor(a+dt)/p^w\rfloor\) or \(V_t-1\). In every block of \(p^{b+m}\) consecutive indices, the lowest \(m\) digits of each quotient run through all possibilities exactly \(p^b\) times: before the last division by \(p^b\), the sequence has slope \(d/p^v\), a unit. Counting both quotients and bounding the incomplete block by a complete one shows that \(p\) can cover at most the following fraction of all indices, when \(R\) is large:
\[
 4\theta_p^m\sum_{i=0}^{E_p}\binom mi
 \ \le\ 4\exp\{-m\sigma_p+E_p\log(2eR)\}.
\]
Here \((R-3)E_p\le m\le2RE_p\), and \(\sum_{i=0}^{E_p}\binom mi\le (em/E_p)^{E_p}\). For \(E_p=1\) we have \(p>\sqrt M\) and \(\sigma_p=\log 2+o(1)\). For \(E_p\ge2\), \(E_p\sigma_p\ge2\log(3/2)>\log2\). Consequently this coverage fraction is at most
\[
 \exp\{-(\log2-o(1))R\}
\]
uniformly in \(a,d,p\) as \(M,R\to\infty\). A genuine cover needs at least \(\exp((\log2-o(1))R)\) distinct primes. This also yields the arithmetic extraction upper bound at \(H=\lceil M^{(1+\delta)\log_2 M}\rceil\) for every fixed \(\delta>0\), as there are fewer than \(M\) available primes.

**A bound for all pairs of integer parameters.** Fix \(C>1/\log2\), set \(H=\lceil M^{C\log\log M}\rceil\), and fix sufficiently large \(L\). Choose one witnessing prime at every index of an actual cover. The set \(S\) of primes used must have size at least \((\log M)^{C\log2-o(1)}\); in particular
\[
 \Delta(S)=\sum_{p\in S}\frac{\sigma_p}{\log p}>2
\]
for all sufficiently large \(L\). Pick one assigned index \(t_p\) and a witnessing offset \(j_p\) for each prime. The \(t_p\) are distinct, and for fixed \(L,H\) there are finitely many choices.

Count candidate integer pairs \((a,d)\) inside any translated side-\(X\) square. Put \(k_p=\lceil\log_p((H+1)X)\rceil\). The high quotient \(\lfloor(a+dt_p-j_p)/p^{k_p}\rfloor\) takes at most two values in the square. After fixing those values, the normalized remainders lie on an affine two-plane with rows \(X p^{-k_p}(1,t_p)\) in the normalized start and step coordinates. The scales \(Xp^{-k_p}\) stay in \([1/(p(H+1)),1/(H+1)]\). Replacing at most \(E_p-1\) large digits in each normalized remainder by zero leaves a point of the closed base-\(p\) Cantor set with digits \(0,\ldots,\lfloor(p-1)/2\rfloor\). There are \(O_{L,H}((1+\log X)^{\sum_{p\in S} E_p})\) possible translation vectors to put all remainders in this fixed product.

Its coordinate dimensions sum to \(|S|-\Delta(S)\). Every two rows of the plane are independent since their indices differ; hence every nonzero normal has at least three nonzero coordinates. Compactness of the allowed positive scales gives the uniform margin required in Corso–Shmerkin's Theorem 1.15. Apply it in codimension \(|S|-2\) at a small fixed multiple of \(1/X\). The normalized parameter lattice images are separated on this scale, by inverting any two rows. The bound per slice is \(O_{L,H,\epsilon}(X^{\max(2-\Delta(S),0)+\epsilon})\). The finite choices and logarithmic factors can be absorbed by adjusting \(\epsilon\). This proves the asserted subpower count in every translated square. The invariant digit sets satisfy the theorem's hypotheses, and distinct prime bases are pairwise multiplicatively independent. [Corso–Shmerkin, Theorem 1.15](https://arxiv.org/html/2409.04608#S1.SS6)

The count gives no finiteness result. A single exceptional pair for each prescribed cutoff, or even an infinite sufficiently sparse sequence at a fixed width, remains possible. Known exact simultaneous small-digit theorems in two prescribed odd bases and the almost-all-digits result in several bases do not supply the many exact digit conditions above. [Erdős–Graham–Ruzsa–Straus](https://users.renyi.hu/~p_erdos/1975-27.pdf) · [Bloom–Croot](https://arxiv.org/html/2509.02835)
