# A fixed power saving for popular translations into a cap-four set

Let \(n\) be a positive integer and let \(A,B\) be finite subsets of a real vector space with \(|A|,|B|\le n\). Suppose that every affine line contains at most four points of \(B\). For \(0<\delta\le1\), put

\[
 H=\{p:|\{x\in A:x+p\in B\}|\ge\delta n\}.
\]

There is no geometric condition on \(A\). With natural logarithms, define

\[
 \eta=\frac{\delta^2\log 2}{3\log(2/\delta)}.
\]

Then

\[
                 |H|\le C_\delta n^{12/(12+\eta)}.                    \tag{1}
\]

The proof gives a dimension-free statement. Its new input here is a cardinality estimate for every nonempty \(S\subseteq H\),

\[
              |S-(2\cdot S)|\ge c_\delta |S|^{1+\eta},
              \qquad 2\cdot S=\{2s:s\in S\}.                         \tag{2}
\]

If every endpoint also has \(\delta n\) simultaneous roots at two distinct fixed affine ratios, a direct argument improves the exponent in (1) to \(1/(1+\eta)\). These exponents depend on \(\delta\). They do not give an exponent below \(19/20\) for arbitrarily small fixed \(\delta\).

## Independent samples along a dyadic chain

Write \(r_B(w)=|\{b\in B:b+w\in B\}|\). For any nonzero \(w\) and any finitely many distinct positive scalars \(t_i\),

\[
                     \sum_i r_B(t_i w)\le 3n/2.                        \tag{3}
\]

On an occupied line parallel to \(w\) with \(s\le4\) points, there are \(\binom s2\le3s/2\) unordered pairs. Each contributes at most once on a prescribed oriented ray. The bound also applies when the signs of the scalars differ and their absolute values are distinct, by \(r_B(v)=r_B(-v)\).

Fix nonempty \(S\subseteq H\), and write \(s=|S|\). Put \(m=\lceil3\delta^{-2}\rceil\), \(D=\log(2\delta m/3)\), and \(k=\lceil\log(2s)/(mD)\rceil\). These are well-defined since \(D\ge\log(2/\delta)>0\). For each \(i=0,\ldots,m-1\), draw a separate independent list of \(k\) uniform roots from a universe of size \(n\), padding \(A\) with dummy points which never match. Use sampling with replacement. Let \(S_i\) be the shifts in \(S\) which match every root in the \(i\)th list. Each shift survives with probability at least \(\delta^k\), independently between different lists. Thus for the random product \(Q=S_0\times\cdots\times S_{m-1}\),

\[
                 \mathbb E |Q|\ge s^m\delta^{km}.
\]

Map this product by \(\Phi(x)_i=x_{i+1}-2x_i\), \(0\le i<m-1\). If distinct ordered tuples \(x,y\in S^m\) have the same image, their differences satisfy \(y_i-x_i=2^i d\), where \(d=y_0-x_0\ne0\). There are at most \(s^{m+1}\) such ordered off-diagonal collisions before sampling. The first ordered pair fixes \(d\), and each of the remaining \(m-1\) entries of \(x\) determines the corresponding entry of \(y\).

For a fixed \(i\), a root \(a\) matching both \(x_i,y_i\) produces the two outputs \(a+x_i,a+y_i\) at displacement \(2^i d\). Different roots give different first outputs. The chance both shifts survive the \(i\)th list is at most \((r_B(2^i d)/n)^k\). Multiplication across the **independent** lists, followed by AM–GM and (3), bounds the probability that both tuples survive by

\[
 \prod_{i=0}^{m-1}(r_B(2^i d)/n)^k
                         \le (3/(2m))^{km}.
\]

The common-root probability within a list need not factor between the two shifts. Reusing one list for all \(i\) would also invalidate the multiplication across lists.

The expected number of ordered off-diagonal collisions is at most \(s^{m+1}(3/(2m))^{km}\le s^m\delta^{km}/2\), by the choice of \(k\). Any fiber of size \(j\) loses at most its \(j(j-1)\) ordered off-diagonal pairs when passing to its image. It follows that

\[
 |S-2\cdot S|^{m-1}\ge\mathbb E|\Phi(Q)|
       \ge \tfrac12 s^m\delta^{km}
       \ge \tfrac12\,2^{-\theta}\delta^m s^{m-\theta},
       \qquad \theta=\frac{\log(1/\delta)}{D}.
\]

Since \(1-\theta\ge\log 2/\log(2/\delta)\) and \(m-1\le3\delta^{-2}\), the exponent after taking the \((m-1)\)st root is at least \(1+\eta\). One can take \(c_\delta=2^{-(1+\theta)/(m-1)}\delta^{m/(m-1)}\). This proves (2) for every \(s\ge1\).

## A dense restricted-difference graph

Write \(h=|H|>0\), and let \(\beta=\delta^2/2\). Join a left copy of \(p\in H\) to a right copy of \(q\in H\) if they have at least \(\beta n\) common roots in \(A\). Its bipartite graph has at least \(\beta h^2\) edges. Indeed, if \(d(a)\) is the number of shifts matching \(a\), then

\[
 \sum_{p,q}|\{a:a+p,a+q\in B\}|=\sum_{a\in A}d(a)^2
                   \ge \delta^2nh^2 .
\]

On the left the \(a\)'s lie in \(A\). Each summand is at most \(n\), giving the claimed number of edges. Every edge difference \(p-q\) belongs to \(R=\{w:r_B(w)\ge\beta n\}\), and \(|R|\le |B|^2/(\beta n)\le n/\beta\).

For explicit exponents the following elementary four-edge-walk form of the polynomial Balog–Szemerédi–Gowers argument suffices. A published energy version is also given below. Write \(\nu=\beta^2/64\). Call two left vertices a bad ordered pair when they have fewer than \(\nu h\) common right neighbors. For a uniform right vertex \(b\), write \(X=N(b)\), \(M=|X|\), and let \(U\) count bad ordered pairs within \(X\). Then \(\mathbb E M\ge\beta h\) and \(\mathbb E U\le\nu h^2\). Some \(b\) satisfies

\[
                  M-(16/\beta)U/h\ge3\beta h/4.
\]

In particular \(M\ge3\beta h/4\) and \(U\le\beta h M/16\le M^2/12\). Delete from \(X\) each vertex with at least \(M/4\) bad partners in \(X\). The remaining set \(S\) has \(s\ge 2M/3\ge\beta h/2\). For any \(x,y\in S\), there are at least \(M/2\) choices \(z\in X\) good for both; each gives at least \((\nu h)^2\) choices of \(b_1,b_2\) for a walk \(x,b_1,z,b_2,y\). Thus each ordered endpoint pair has at least \(\gamma h^3\) such walks, where \(\gamma=3\beta\nu^2/8\).

For each \(d\in S-S\) choose one representation \(d=x-y\). A walk between these chosen endpoints gives

\[
 d=(x-b_1)-(z-b_1)+(z-b_2)-(y-b_2).
\]

These are four signed occurrences of labels from \(R\). The unsigned ordered list of the four displayed differences and the fixed \(x\) recover \(b_1,z,b_2,y\). Lists for different values of \(d\) are disjoint because the alternating sum recovers \(d\). Therefore

\[
 |S-S|\le |R|^4/(\gamma h^3),\qquad
 K=\frac{|S-S|}{s}\le \frac{2}{\gamma\beta^5}(n/h)^4.
\]

Use the Plünnecke–Ruzsa inequality with initial set \(S\), summand \(-S\), and summand multiplicities \(2,1\). It gives \(|S-S-S|\le K^3s\). Since \(S-2\cdot S\subseteq S-S-S\), (2) gives \(c_\delta s^\eta\le K^3\). Substituting \(s\ge\beta h/2\) gives (1), with constants depending only on \(\delta\). [Petridis, *New Proofs of Plünnecke-type Estimates for Product Sets in Groups*, Theorem 1.2](https://arxiv.org/pdf/1101.3507)

For a direct published polynomial BSG input, Reiher and Schoen show that energy \(E(H)\ge h^3/K_0\) gives, at fixed \(\epsilon=1/3\), a subset of size \(s\ge h/(2\sqrt{K_0})\) with \(|S-S|\le C K_0^4s\). Here Cauchy–Schwarz on the restricted differences gives \(E(H)\ge(\beta h^2)^2/|R|\ge\beta^3 h^4/n\), so \(K_0=n/(\beta^3 h)\) is valid. Their theorem with (2) and the same Plünnecke inequality gives \(h=O_\delta(n^{(12+\eta/2)/(12+3\eta/2)})\) on its own. The preceding elementary graph argument gives the slightly better exponent (1) by retaining a constant fraction of \(H\). [Reiher and Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*](https://doi.org/10.1007/s00493-024-00092-5)

## Two simultaneous outputs

Suppose \(P\) has \(h\) endpoints and for every \(p\) at least \(\delta n\) roots \(x\in A\) satisfy simultaneously \(x+a p\in B\) and \(x+b p\in C\), where \(|A|,|B|,|C|\le n\), \(B\) is capped at four, \(a,b\ne0\), and \(|b/a|\ne1\). Then

\[
                        h\le C_\delta n^{1/(1+\eta)}.               \tag{4}
\]

Use the undirected symmetric graph on \(P\) of endpoint pairs sharing at least \(\beta n\) roots for the simultaneous condition. The same Cauchy–Schwarz calculation gives at least \(\beta h^2\) oriented edges, with loops allowed. Repeatedly discard vertices of degree below \(\beta h/4\), charging all ordered incidences removed at most twice the current degree. At least \(\beta h^2/2\) oriented incidences remain, on at least \(\beta h/2\) vertices. There are therefore at least \(\omega h^m\) ordered walks with \(m\) vertices, where \(\omega=(\beta/2)(\beta/4)^{m-1}\).

For each adjacent pair \(p,q\), the label \(a q-b p\) has at least \(\beta n\) representations as a difference from \(B-C\), one per common root. Hence all such labels lie in one set \(R'\) of at most \(n/\beta\) elements. Use the preceding independent root samples with the simultaneous match condition, retaining only the \(m\)-tuples which are walks. Their expected number is at least \(\omega h^m\delta^{km}\). Give each walk the labels \((a x_{i+1}-b x_i)_{0\le i<m-1}\). Colliding distinct walks have differences \(y_i-x_i=(b/a)^i d\) with \(d\ne0\). The output \(B\) alone bounds the joint-match probability at step \(i\) by \((r_B(a(b/a)^i d)/n)^k\). Their absolute lengths are distinct, so (3) again bounds the probability that both walks survive by \((3/(2m))^{km}\). Use \(k=\lceil\log(2h/\omega)/(mD)\rceil\). As before there are at most \(h^{m+1}\) candidate off-diagonal ordered collisions. This gives

\[
 (n/\beta)^{m-1}\ge |R'|^{m-1}\ge
       \tfrac12\omega h^m\delta^{km}
       \ge 2^{-1-\theta}\delta^m\omega^{1+\theta}h^{m-\theta}.
\]

Taking roots proves (4). This part uses neither BSG nor Plünnecke. The other output \(C\) needs only its cardinality bound.

## Consequence for fixed division ratios on marked spokes

For one fixed \(t\notin\{0,1\}\), \(n\) possible roots and a cap-four output set of size at most \(n\), count endpoints \(p\) for which at least \(\delta n\) roots give \((1-t)x+tp\) in the output set. The source is scaled by \(1-t\) and the shifts are \(tp\); (1) applies directly. For a fixed menu of \(J\) values, choose one value with at least \(\delta n/J\) matches for each endpoint. Summing the \(J\) bounds gives \(O_{\delta,J}(n^{12/(12+\eta(\delta/J))})\) endpoints.

For two fixed distinct output ratios \(t_1,t_2\notin\{0,1\}\) on the same \(\delta n\) roots, the three nonendpoint positions on a spoke are \(p+\theta_i(x-p)\), where \(\theta_0=1,\theta_j=1-t_j\) for \(j=1,2\). They have three distinct nonzero \(\theta_i\). Choose as the new root the index \(i\) for which \(1/\theta_i\) is smallest. For fixed \(p\) this change of root is injective. After dividing each of the two other outputs by \(\theta_j/\theta_i\), its coefficient of the new root is one and its coefficient of \(p\) is \(\theta_i(1/\theta_j-1/\theta_i)\). The two latter coefficients have the same sign and different absolute values. Consequently (4) applies even when one starting normalization gives opposite equal-magnitude endpoint coefficients, provided the three sets of nonendpoint points are all cap-four sets of size at most \(n\) as they are for a single ambient geometric configuration.

For a fixed logarithmic root sample of \(r=\lfloor\log_2(n)/M\rfloor\), take a fixed heavy-endpoint threshold \(\delta=2^{-3M}\). An endpoint with fewer than \(\delta n\) admissible roots covers a uniform \(r\)-subset with probability at most \(\delta^r\le 2^{3M} n^{-3}\). Outside an event of probability at most \(2^{3M}n^{-2}\), all covered endpoints are heavy. In the fixed-menu setting their unordered pairs are therefore bounded by the square of the corresponding upper bound on their number. This gives a fixed power saving below exponent two, depending on \(M\) and the menu size, in that submodel. Arbitrary division ratios and the specific required exponent \(19/10\) remain separate.

## High self-overlap

For \(A=B\) and \(2/3<\delta\le3/4\) there is a simpler, stronger estimate. Extend a chosen set of popular shifts by their negatives when needed. For the full symmetric family \(H\), subadditivity of \(|A\setminus(A+v)|=|A|-r_A(v)\) under translations shows every \(d\in H-H\) is \((2\delta-1)\)-popular, and every \(w\in H-2\cdot H\) is \((3\delta-2)\)-popular. By (3), the number of distinct members of \(H-H\) on any open ray from zero is at most \(t=\lfloor3/(2(2\delta-1))\rfloor\le4\). The chain map on \(H^{t+1}\) with \(t\) labels \(x_{i+1}-2x_i\) is now injective: a nontrivial collision would place \(d,2d,\ldots,2^td\) in \(H-H\) on a single ray. Hence

\[
                    h\le\left(\frac n{3\delta-2}\right)^{t/(t+1)}.
\]

This gives exponent \(4/5\) throughout that interval, improving to \(3/4\) for \(11/16<\delta\le3/4\). At exact saturation the Laurent factorization in [the covariance and projection note](covariance_and_popular_shifts.md) gives the sharp \(2\log_4 n\) oriented nonzero shifts.
