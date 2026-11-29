# Which prime powers must be aligned over a long descending window?

Let \(D_H(n)=\prod_{j=0}^{H-1}(n-j)\), \(C(n)=\binom{2n}{n}\), and \(\kappa_p(n)=v_p(C(n))\). An offset \(j\) passes if \(n-j\mid C(n-j)\). For each odd prime assign a nonnegative exponent \(e_p(H)\). A positive exponent requires \(p^{e_p(H)}\mid2n+1\); exponent zero imposes no condition. For integer existence assume the requirements have finite support at each \(H\). Define

\[
 q_p=p^{\max(1,e_p(H))},\qquad
 M_\alpha(H)=\sum_{\substack{H^\alpha<p<H\\q_p<H}}\frac1p
 \quad(0<\alpha<1).
\]

The use of \(q_p=p\) at exponent zero is bookkeeping for this sum. It does not impose divisibility by \(p\).

**Theorem.** Suppose \(M_\alpha(H)\to0\) at every fixed \(\alpha>0\), along the widths under consideration. Uniformly for all \(n\ge H\) satisfying the midpoint congruences and \(D_H(n)\mid C(n)\), all but \(o(H)\) offsets pass. Along any cofinal sequence this yields arbitrarily long runs of consecutive passing sites and hence Erdős #727. Conversely, #727 gives arbitrarily long intervals of genuine descending endpoints for each fixed \(H\), so one can find members satisfying any one such finite system of midpoint congruences. [Previously established progression equivalence](../../README.md)

The condition on \(M_\alpha\) is also necessary for the uniform \(o(H)\) conclusion in the **independent-prime model** below. This necessity concerns what the local carries and size of the interval alone can prove. The theorem gives sufficiency for ordinary integer endpoints.

## Small primes in a translated interval

For \(p^h\) write \([z]_{p^h}\) for the least residue. By Legendre's formula the contribution at level \(h\ge1\) to \(\kappa_p(z)\) is \({\bf1}_{2[z]_{p^h}\ge p^h}\). Equivalently, it is the outgoing carry at this digit when doubling in base \(p\). The expression also defines \(\kappa_p\) in \(\mathbb Z_p\), with the value infinity permitted. [Ford and Konyagin, §1](https://arxiv.org/pdf/1909.03903)

For any choice of \(z_p\in\mathbb Z_p\) independently at each prime, the fraction of \(0\le j<H\) with \(v_p(z_p-j)>\kappa_p(z_p-j)\) for some \(p\le H^\alpha\) satisfies

\[
 \lim_{\alpha\downarrow0}\limsup_{H\to\infty}\sup_{(z_p)}\frac{\#\{j\text{ of this kind}\}}{H}=0. \tag{1}
\]

First treat a fixed prime \(p\). Valuations at least \(r\) cost at most \(H/p^r+1\). For valuations below \(r\), a failure has fewer than \(r\) carries. Among the lowest \(m\) digits there must then be fewer than \(r\) digits at least \(\lceil p/2\rceil\), since each forces its own outgoing carry. The proportion of such residues modulo \(p^m\) tends to zero for fixed \(r\) as \(m\to\infty\), by the binomial formula. Each translated interval of \(H\) indices visits these residues with discrepancy at most one per residue, uniformly in \(z_p\). Take \(H\to\infty\) with \(m,r\) fixed, then \(m\to\infty\), then \(r\to\infty\). This disposes of every fixed finite set of primes.

For \(P<p\le H^\alpha\), \(P\ge3\), valuations at least two cost at most \(H\sum_{p>P}1/p^2+\pi(H^\alpha)\). With valuation one a failure has zero carries. For the indices with \(p\mid z_p-j\), the quotients \((z_p-j)/p\) form a translated interval in \(\mathbb Z_p\) of length at most \(H/p+1\). Its tested members have all digits at most \((p-1)/2\).

Put \(h=\lfloor\log H/\log p\rfloor\). Among every block of \(p^{h-1}\) indices in this quotient interval, exactly \(((p+1)/2)^{h-1}\) have permitted lowest \(h-1\) digits. Since \(p^{h-1}\le H/p\), the number of failures is at most

\[
 3(H/p)\left(\frac{p+1}{2p}\right)^{h-1}.
\]

The harmonic prime mass in \(H^{1/(h+1)}<p\le H^{1/h}\), restricted to \(p>P\), is \(O(1)\) uniformly in every nonempty band. For \(a=\max(P,H^{1/(h+1)})\) and \(b=H^{1/h}\), partial summation of \(\pi(t)\ll t/\log t\) bounds it by \(O(1/\log b+\log(\log b/\log a))=O(1)\). Endpoints exactly at (P) are excluded. Summing the geometric bound over \(h\ge\lfloor1/\alpha\rfloor\) gives, for \(0<\alpha<1\), an upper limiting proportion \(O(1/P+(2/3)^{\lfloor1/\alpha\rfloor-1})\), with absolute constants. Let \(P\) grow and then let \(\alpha\) decrease. No descending or midpoint assumption enters (1). [Chebyshev, *Mémoire sur les nombres premiers*](https://www.numdam.org/item/JMPA_1852_1_17__366_0/)

## Large primes and arbitrary omitted sets

If \(p\ge2H-1\) and \(p\mid z_p-j\), adding \(j\) replaces the zero lowest digit by \(j\) with \(2j<p\), leaving the carry count unchanged. The descending valuation inequality at \(p\) therefore implies the site test.

If \(q=p^e\ge H\), \(e\ge1\), and \(q\mid2z_p+1\), the first \(e\) digits of \(z_p\) all equal \((p-1)/2\), hence produce zero carries. At each level \(h>e\), the first residue producing an outgoing carry, \((p^h+1)/2\), is \((q+1)/2\pmod q\). The distance back from \(z_p\equiv(q-1)/2\pmod q\) to such a threshold is at least \(q-1\), with equality staying at the threshold. Subtracting \(j<H\le q\) cannot change a positive carry into a zero carry. A wrap across residue zero can only increase it. Thus \(\kappa_p(z_p-j)\ge\kappa_p(z_p)\), sufficient by the local descending inequality. This proof works at every precision.

Primes \(H\le p<2H\) affect at most one site each, for a total \(O(H/\log H)\); this also handles omitted primes in this range. For \(H^\alpha<p<H\) the remaining primes have \(q_p<H\) and each affects at most \(H/p+1\) sites. Their total is at most \(HM_\alpha(H)+\pi(H)\). Together with (1) this gives the asserted \(o(H)\). If \(b\) sites fail, some run has length at least \((H-b)/(b+1)\). The published prime-divisor density law for one binomial coefficient is unnecessary for this argument.

One may apply the whole theorem to a top segment of length \(J=J(H)\le H\), since \(D_J(n)\mid D_H(n)\). Thus \(J\to\infty\) may grow arbitrarily slowly, and the necessary congruences for this sufficient condition may all lie below any prescribed divergent cutoff in the source width. This gives a run somewhere in the top segment. A statement about the proportion of all \(H\) sites still uses the sums at scale \(H\).

## Converse for independent primes

At width \(H\) a permitted profile consists of one \(z_p\in\mathbb Z_p\) per prime. It satisfies all the midpoint congruences and all local descending inequalities \(\sum_{i<H}v_p(z_p-i)\le\kappa_p(z_p)\). A bad site has \(v_p(z_p-j)>\kappa_p(z_p-j)\) for some \(p\). With \(v_p(0)=\infty\), the proof above also proves sufficiency in this model.

Fix \(0<\alpha<1\). From the primes in \(M_\alpha(H)\) discard those with \(q_p>H/2\). Their reciprocal mass is \(o_\alpha(1)\). Indeed \(q_p=p^k\) with \(1\le k\le1/\alpha\), and for each fixed \(k\) the primes lie in the interval \(((H/2)^{1/k},H^{1/k})\). Partial summation as above gives \(O_\alpha(1/\log H)\) per interval.

At every odd prime choose \(z_p=q_p-1/2\), and take \(z_2=-1\). Every \(z_p-i\) is nonzero in \(\mathbb Z_p\) for \(i\ge0\). The odd-prime parent has infinitely many carries, because at levels \(p^h>2q_p-1\) its least residue is \((p^h+2q_p-1)/2\); the binary parent has every digit one. All descending demands are finite. The prescribed midpoint powers are satisfied even when an unnecessary first power is imposed in a previously unrestricted class.

For each retained prime and each integer \(b\ge0\) with all base-\(p\) digits at most \((p-1)/2\), mark

\[
 j=q_p+(p-1)/2+pb<H.
\]

Then \(z_p-j=p(-1/2-b)\) has positive valuation and zero carries. In fact at level \(h\), the low \(h\)-digit number \([-1/2-b]_{p^h}\) is \((p^h-1)/2-[b]_{p^h}\), reduced modulo \(p^h\). Its carry flag equals the flag for \(b\) itself. Multiplication by \(p\) shifts the digits.

There are \(\gg_\alpha H/p\) such \(b\) uniformly for every retained \(p\). Since \(q_p\le H/2\) and \(p\le q_p\), every \(0\le b<H/(4p)\) works as far as the size bound on \(j\) is concerned. In this initial interval all numbers have at most \(\lceil1/\alpha\rceil+1\) digits. Replacing each digit \(d\) by \(\min(d,p-1-d)\) never increases the integer, gives admissible digits, and has at most \(2^{\lceil1/\alpha\rceil+1}\) preimages. Finally every assigned prime divides \(2j+1\), so one site has at most \(\log(2H)/\log(H^\alpha)\le 2/\alpha\) labels. Thus the fraction of bad sites in this single profile is at least

\[
 c_\alpha\bigl(M_\alpha(H)-o_\alpha(1)\bigr)
\]

for some \(c_\alpha>0\). Positive limiting mass on any fixed logarithmic scale prevents a uniform vanishing fraction in the independent-prime model.

For example, if \(1/2<\alpha<\beta\le1\) and at most the squarefree midpoint is required for \(H^\alpha<p\le H^\beta\), the distinct marked sites in that range alone number \((\log(\beta/\alpha)+o(1))H\). Take \(2j+1=pt\) with odd \(3\le t\le(2H-1)/p<p\), so \(b=(t-3)/2\) automatically has permitted digits. Each prime contributes \(H/p+O(1)\) sites and different primes give disjoint sites since the product of two exceeds \(2H\). [Mertens, *Ein Beitrag zur analytischen Zahlentheorie*](https://doi.org/10.1515/crll.1874.78.46)

### What CRT realizes

Fix \(H\), a finite set of tested primes containing every label, and any finite desired digit precision. One can realize all corresponding classes of this profile at a single integer \(n\ge H\) by CRT. Increase the precision at each prime first to stabilize all parent demands and to include enough positive endpoint carry flags for its full descending test. Every marked site still has zero outgoing carries through every specified precision and has its strictly positive valuation fixed. This ensures genuine descending divisibility at each of the specified primes. The unexamined upper digits of \(n-j\) can create carries. Thus the CRT statement gives neither actual simultaneous failures over the labeled primes nor verification of the descending inequalities at every prime.

In fact every finite cylinder also contains ordinary integers at which **all** its tested local parent and self conditions pass. At each prime choose a negative representative \(b_p\) of its prescribed class. Take \(h\) with \(p^h>H+|b_p|\). Requiring \(n\equiv b_p\pmod{p^{h+R}}\) freezes all demands, and for each \(j<H\) the digits at positions \(h,\ldots,h+R-1\) of \(n-j\) are \(p-1\). Choose \(R\ge\sum_{j<H}v_p(b_p-j)\), and combine the finitely many choices. A profinite profile with a positive fraction of defects therefore provides an obstruction to a uniform separate-prime count. Such a profile can still have arbitrarily long good runs, and a proof using simultaneous integer arithmetic could behave differently.

## Supplying the endpoint from a single moving divisor

The one-affine-divisor result gives positive natural density for any one chosen \((n-j)^a\mid C(n)\) at fixed \(a,j\), in the chosen fixed midpoint progression at each fixed \(H\). In that progression the finitely many fixed-prime descending tests at the other sites hold with relative density one: control the valuations of all input factors by their geometric tails, and count any fixed number of forced endpoint carry digits as in (1). The remaining tests involve independent growing divisors of the other affine forms. [Exact one-divisor theorem and proof](../affine/AffineDivisorDensity.md)

Here is a direct arithmetic obstruction to covering those remaining divisors by one. Let \(n=At+B\), \(A>0\), and suppose the proposed coverage is \(D_H(At+B)\mid cF(t)^s\), for a fixed nonzero integer polynomial \(F\), fixed nonzero integer \(c\), and positive \(s\). Discard the finitely many inputs with \(F(t)=0\) or \(At+B<H\), taking \(t\ge0\). For every \(i<H\) with \(F((i-B)/A)\ne0\), the prime divisors of \(At+B-i\) must belong to the finite set dividing \(c A^{\deg F}F((i-B)/A)\). Indeed every prime dividing both \(At+B-i\) and \(F(t)\) divides this nonzero integer by polynomial division after clearing denominators. One unmatched site already leaves \(O_{F,A,B,H,c}((1+\log X)^{|S|})\) possible \(t\le X\), by counting exponent vectors of its \(S\)-smooth value. Two unmatched sites \(i\ne k\) allow only **finitely many** \(t\), since dividing their values by \(k-i\) gives two \(S'\)-units with difference one, enlarging \(S\) by the prime divisors of \(k-i\). The rational \(S\)-unit theorem applies. [Evertse, *On sums of S-units and linear recurrences*](https://www.numdam.org/item/CM_1984__53_2_225_0/)

In particular a single affine moving divisor with any fixed power cannot cover an infinite family at \(H\ge3\), or a positive-density family at \(H\ge2\), even after passing to the chosen progression. This rules out that direct divisibility transfer. It leaves open a joint carry estimate for several distinct divisors or an existence argument unrelated to such coverage.
