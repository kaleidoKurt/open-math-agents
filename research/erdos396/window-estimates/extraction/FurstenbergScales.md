# Occupied exponential scales in simultaneous base restrictions

Let $p_1,\dots,p_d$ be distinct odd primes. Write $A_j$ for the closed base-$p_j$ Cantor set on digits $0,\ldots,(p_j-1)/2$, $s_j=\log((p_j+1)/2)/\log p_j$, and $\Delta=\sum_j(1-s_j)$. Fix integers $h_1,\ldots,h_d$ and $B>1$. If $\Delta>1$, the set of nonnegative indices
$$
 \left\{k:\exists n\in[B^k,B^{k+1}]\cap\mathbb N,\quad
              n-h_j\ge0,\ p_j\nmid \binom{2(n-h_j)}{n-h_j}\quad(1\le j\le d)\right\}
$$
has upper Banach density zero. Equivalently its intersection with any $M$ consecutive indices has size $o(M)$ uniformly in the first index. This adds information to the subpower integer-counting bound: a set containing one element per geometric interval may still have subpower counting. Under failure of #727, the finite cover in [FurstenbergTransfer.md](FurstenbergTransfer.md) gives the same scale conclusion for the *whole* fixed-width witness set $\mathcal D_{K_0}$, using a single fixed $K_0$. Infinite lacunary sets remain possible.

## A transverse surface estimate

Put $E=\prod_j A_j$. If a compact smooth embedded surface patch $\Sigma$ has every two-coordinate projection of every tangent plane of rank two, then
$$
 \overline{\dim}_{\rm B}(E\cap\Sigma)\le a,\qquad
 a=\max(2-\Delta,0).
\tag{1}
$$
Only $d\ge3$ is required here. In the prime application $\Delta>1$ necessitates $d\ge3$. The rank condition means that there is no nonzero tangent normal supported on just two coordinates, so $Z(P^\perp)\le d-3$ in the notation of Corso and Shmerkin. On a compact patch this holds with a common margin $\eta>0$, preserved after applying any positive diagonal transformation ranging through a fixed compact subset of invertible matrices. Their Theorem 1.15 with codimension $d-2$ bounds all such affine-plane slices of $E$, uniformly in their location and orientation, by $C_\epsilon\delta^{-a-\epsilon}$ covering elements at scale $\delta$. [Corso–Shmerkin, Theorem 1.15](https://arxiv.org/html/2409.04608#S1.SS6)

Here are details passing from affine planes to the smooth surface. On a box of side $r$, decompose each $A_j$ into base-$p_j$ prefix cylinders of length between $r/p_j$ and $r$. At most $O(p_j)$ such grid cylinders meet the interval in that coordinate. After blowing up by $1/r$, the product in this box is contained in $O_S(1)$ diagonal affine copies of $E$ with diagonal factors in $[1/\max p_j,1]$ and bounded translates. The blown-up surface portion, when nonempty, lies within $o_{r\to0}(1)$ of some transverse tangent plane uniformly. This holds for the compact smooth charts used below because their inverses are Lipschitz; alternatively restrict to finitely many embedded bi-Lipschitz charts.

At **fixed** small $\delta>0$, there is $\tau(\delta)>0$ such that the same diagonal copies in a $\tau(\delta)$-neighborhood of any of these planes have a scale-$\delta$ covering bound $C'_\epsilon\delta^{-a-\epsilon}$. Otherwise take convergent subsequences of copies, planes, and a set of mutually $\delta$-separated points violating that bound. The limiting points are still separated and lie on the exact limiting slice, contradicting the theorem at a fixed smaller multiple of $\delta$. The allowed matrices, bounded translations and transverse planes through a bounded neighborhood all range over compact sets. The constant $C'_\epsilon$ includes the finitely many copies and dimension-dependent covering conventions and is independent of $\delta$. Thus, for all sufficiently small $r$, any box of side $r$ can be refined into at most $C''_\epsilon\delta^{-a-\epsilon}$ boxes of side $r\delta$ covering the occupied patch. Choose $\delta$ with $\log C''_\epsilon/\log(1/\delta)<\epsilon$ and iterate, giving upper box dimension at most $a+2\epsilon$. This proves (1).

## The scaling torus without reciprocal-log independence

First take $B=p_1$ and write $\ell_j=\log p_j$. For $j>1$ set $\alpha_j=\ell_1/\ell_j$ and put $H=\overline{\{k\alpha\bmod1:k\in\mathbb Z\}}\subset\mathbb T^{d-1}$. It is a finite union of cosets of a connected torus, with rational tangent subspace $V$. Every coordinate projection of $V$ is nonzero: otherwise the corresponding projection of $H$ is finite, contrary to irrationality of $\alpha_j$. Pick a rational vector $v\in V$ with every coordinate nonzero by avoiding finitely many proper rational hyperplanes. The numbers
$$
 c_1=0,\qquad c_j=v_j\ell_j \quad (j>1)
$$
are pairwise distinct since a ratio of two distinct prime logarithms is irrational.

If $p_1^k\le n\le p_1^{k+1}$, put $x=n/p_1^k\in[1,p_1]$ and $\theta_j=\{k\alpha_j\}$, with $\alpha_1=1,\ \theta_1=0$. Fix $L_j$ so $p_j^{L_j}>2p_1p_j$. A simultaneous hit gives
$$
 (n-h_j)/p_j^{\lfloor k\alpha_j\rfloor+L_j}
     = x p_j^{\theta_j-L_j}+o_{k\to\infty}(1)\in A_j.
$$
All tails of high indices have shifts tending to zero after normalization because the $h_j$ are fixed. Define $F\subset H$ as the set of phases for which a representative $\theta\in[0,1]^{d-1}$ (both endpoints allowed above the torus seam) and some $x\in[1,p_1]$ satisfy $xp_j^{\theta_j-L_j}\in A_j$ for all $j$. It is compact by projection of a closed subset of a compact product. Every accumulation of occupied phases belongs to $F$, by compactness and the closed digit sets.

We claim $F$ has Haar measure zero in $H$. The coordinate seams have Haar measure zero because each coordinate projection is onto the circle. In a chart disjoint from them, parametrize any Haar component by line segments $\theta=y+tv$ and complementary coordinates in the tangent subspace. On a fixed such segment the possible vectors in $E$ lie on the surface
$$
 \Phi(s,t)_j=\exp(s+b_j+c_jt),\qquad s=\log x ,
$$
where the $b_j$ depend only on the chosen segment and its chart. Every two distinct coordinate rows in $D\Phi$ are independent since their determinant is the product of their coordinates times $c_j-c_i\ne0$. The two parameters are recovered by two linear combinations of coordinate logarithms, so the inverse on a compact rectangle is Lipschitz. By (1), the Hausdorff dimension of the allowed $t$-set is at most $a=\max(2-\Delta,0)<1$, and that subset of the segment has length zero. Fubini on charts, together with the null seams, proves the Haar-null claim. This argument uses only pairwise multiplicative independence, even when $V$ has dimension one.

Translation by $\alpha$ is uniquely ergodic on its orbit closure $H$, including disconnected $H$. For a continuous function this uniformity follows by checking characters via a finite geometric sum and approximating uniformly by finite character sums. Occupied sufficiently high indices lie in each chosen open neighborhood of $F$, by the accumulation argument. Continuous majorants of a neighborhood of $F$ can have arbitrarily small Haar integral. Their orbit averages bound the density of occupied indices over all consecutive blocks of growing length, uniformly in the initial index. Finitely many initial indices do not affect the upper Banach density. This proves the claim for scale base $p_1$. To change to any $B>1$, observe that any $B$-shell overlaps boundedly many $p_1$-shells and conversely, while $M$ consecutive $B$-shells meet $O_{B,p_1}(M)$ consecutive $p_1$-shells. This completes the proof.

Burrell–Yu's earlier geometric-scale conclusion uses rational independence of the reciprocal logarithms in its scaling torus. Their Lemma 4.2 is stated for a missed digit and its proof exhibits the uniform-rotation mechanism. Here the transverse two-dimensional slices supply Haar nullity on the actual orbit closure even when some of those reciprocals are rationally dependent. [Burrell–Yu, §4.2](https://arxiv.org/html/1905.00832#S4.SS2)
