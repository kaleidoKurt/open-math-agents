# Popular translations on a variety and on concentric ellipsoids

Let $Q,C$ be finite subsets of a real vector space, each of size at most $n>0$. A shift $v$ is $\delta$-popular if it sends at least $\delta n$ points of $Q$ into $C$, where $0<\delta\le1$.

**One structured side suffices.** For $h$ popular shifts put $U_v=(Q+v)\cap C$. Counting ordered pairs of shifts at every point of $C$ gives $\sum_{v,w}|U_v\cap U_w|\ge\delta^2 n h^2$. Some pivot $w$ has at least $\delta^2h/2$ partners $v$ with $|U_v\cap U_w|\ge\delta^2n/2$. For each partner, $v-w$ translates at least $\delta^2n/2$ points of $Q$ back into $Q$. Different partners give different differences. Swapping the two sides gives the same conclusion for $C$.

## Fixed-dimensional algebraic sets

Suppose $Q$ meets each real affine line in at most four points and is contained in a complex affine algebraic variety of dimension at most $k$ and cumulative degree at most $D$. If its real locus contains no whole real affine two-plane, there are $O_{k,D,\delta}(1)$ popular shifts into $C$. The target set and ambient dimension are arbitrary.

By the pivot argument it suffices to treat two capped sets $Q,C$ on varieties $V,W$ satisfying those hypotheses. Induct on the sum of the dimensions. The two varieties have at most $D^2$ pairs of irreducible components. For each shift, one pair carries at least $\delta n/D^2$ matches. A common component pair works for at least a $1/D^2$ fraction of the shifts. Restrict both point sets to those components and write $\eta$ for the resulting positive richness threshold.

If $V,W$ have equal dimension, first count shifts for which $V+v=W$. They form a coset of the real translation stabilizer, if one exists. If $V+b=V$, continuation of its defining polynomials from integer multiples of $b$ gives $V+tb=V$ for every real $t$. This stabilizer is a vector space of dimension at most one. Otherwise it would carry a real input point across an entire plane in $V$. Every affine line in shift space contains at most $4/\eta$ popular shifts, since each input point has at most four possible images in $C$ under these translations. If either irreducible support is a point, a popular shift requires $n\le1/\eta$, giving the assertion by counting all possible pairs.

For the remaining shifts assume $\dim W\ge\dim V$. The common-output pivot leaves a positive fraction of the shifts with at least $\eta^2n/2$ matches into $C'=C\cap(Q+v_0)$. Its support $W\cap(V+v_0)$ has dimension strictly smaller than $\dim W$, by the dimension inequality or by irreducibility and the exclusion of coincident translates. Its cumulative degree is at most $\deg V\deg W$ by the affine Bézout inequality, and its real locus still contains no entire plane. Apply the induction. If $\dim V>\dim W$, swap the sets and negate the shifts before taking the pivot. All losses and degree increases depend only on the dimensions, degrees and richness threshold at each step. [Krick, Pardo and Sombra, §1.2, affine Bézout inequality](https://www.maia.ub.edu/~sombra/publications/arith-nss/maino.pdf)

## A bound exponential in the ellipsoid dimension

Suppose $Q$ lies on $K$ concentric level sets of a positive-definite quadratic norm in $\mathbb R^d$. Then there are at most $(cK^2/\delta^2)^{d+O(1)}$ popular shifts into an arbitrary $C$, for an absolute $c$. In particular the count is $n^{o(1)}$ if $K,\delta$ are fixed and $d=o(\log n)$. The points can occupy an arbitrarily sparse part of their ambient space.

Pass to self-translations by the pivot argument. For every nonzero $\eta$-popular self-shift $v$, choose two squared-norm levels carrying at least $\gamma n$ matches, with $\gamma=\eta/K^2$. Their source set $B_v$ is contained in a hyperplane normal to $v$ in the quadratic metric, since $\|x+v\|^2-\|x\|^2=2\langle x,v\rangle+\|v\|^2$.

There is a common sample $S\subseteq Q$ of size at most $m=\lceil4d/\gamma\rceil$ with the following property for at least half the shifts. At most $d$ sampled members of $B_v$ span a flat $F_v$ containing at least $\gamma n/2$ of its members. Maintain an initially empty witness list per shift, appending a sampled point only if it belongs to that shift's set and raises its affine rank. While more than half the shifts fall short, each has at least $\gamma n/2$ points that raise its rank. Averaging over $Q$ gives a point that raises at least $\gamma h/4$ ranks. Their total is at most $dh$. The checked theorem applies at density $\gamma n/|Q|$ in $Q$. [Lean proof of the sampling theorem](RichFlat.lean)

All shifts assigned to the same flat $F$ are perpendicular to its direction space. Their translates $F+v$ are pairwise disjoint, each with at least $\gamma n/2$ target points. There are at most $2/\gamma$ shifts per flat and at most $\sum_{j=0}^d\binom mj\le(em/d)^d$ flats when $d\ge1$. Include the zero shift and undo the pivot to obtain the stated bound. If each chosen $B_v$ lies in a flat of dimension at most $s$, the same sample proof uses $s+1$ in place of $d$.

These estimates control repeated affine division parameters on spokes. Extracting enough such matches from an arbitrary family of four-point lines remains open. [Common-neighbor criterion](CommonNeighborCriterion.lean) · [Checked energy inequality](PopularShiftEnergy.lean)
