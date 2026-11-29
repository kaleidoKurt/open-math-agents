# Six-pair descent to a coordinate of a correlated product

**Theorem.** Fix real numbers \(c,q>0\). There are \(C=C(c,q)>0\), \(Q=Q(c,q)>0\), and \(n_0=n_0(c,q)\) with the following property. Let \(S\) be an \(n\)-point subset of a product of real affine spaces, where each coordinate image of \(S\) has at most four points on any line. If \(n\ge n_0\) and \(G_q(S)\ge cn^2\), some coordinate image \(B=\pi_i(S)\) satisfies

\[
G_Q(B)\ge Cn^2,\qquad |B|\ge\sqrt{12C}\,n.
\]

A carrier of a finite set is a line containing exactly four of its points. For a pair \(x,y\) on a carrier \(L\), an external common neighbor is a point \(z\) off \(L\) for which \(xz\) and \(yz\) are both carriers. \(G_q(S)\) counts carriers on which each of the six pairs has at least \(n/q\) such neighbors in \(S\). Different pairs can have different witness sets. \(G_Q(B)\) uses \(|B|/Q\) and all of \(B\). One may start with any \(S\subseteq\prod_i T_i\) with each \(T_i\) cap-four, with arbitrary dependence among its coordinates and any number of factors.

## 1. A coordinate carrying many nonconstant lines

The source \(S\) is cap-four. Every spanned line varies in some coordinate, where the affine map is injective along the line. In particular, \(12G_q(S)\le n(n-1)\) by counting ordered pairs. It suffices to consider \(c<1/12\).

Take the family of carriers good in the original \(S\). Repeatedly remove a point on fewer than \(cn/2\) currently surviving carriers and discard all carriers through that point. This removes at most \(cn^2/2\) carriers in total. At least \(cn^2/2\) survive, each with all four points in the final set \(U\). Every remaining point belongs to at least \(cn/2\) surviving carriers. Goodness is measured in the original \(S\), where the external witnesses can lie outside \(U\).

Different carriers through \(x\in U\) have disjoint triples of other points. Thus \(x\) has at least \(3cn/2\ge(3c/2)(|U|-1)\) other points on lines with at least three points in \(U\). The fractional Sylvester–Gallai theorem gives \(\dim\operatorname{aff}(U)\le12/(3c/2)=8/c\). Its complex formulation applies by complexifying the finite-dimensional real affine span. The rank of the real difference vectors is the same over both fields. [Dvir, Saraf and Wigderson, Definition 1.7 and Theorem 5.1 (2014)](https://www.math.ias.edu/~avi/PUBLICATIONS/DvirSaWi2015.pdf)

The coordinate maps on the direction space \(V\) of this span have zero common kernel. Starting with \(V\), while the current intersection of kernels is nonzero, take a nonzero vector in it and select a coordinate in which that vector is nonzero. Each step lowers dimension, so at most \(8/c\) selected coordinate maps are jointly injective on the span. Every surviving carrier varies in at least one selected coordinate. Consequently a single projection \(\pi\) is nonconstant on at least \(\gamma n^2\) surviving good carriers, with \(\gamma=c^2/16\). Call the lines on which \(\pi\) varies *crossing*. From here on, all fibre sizes, carrier counts for error estimates, and witnesses refer to the full \(S\) and \(B=\pi(S)\).

## 2. Crossing carriers touching large fibres

Write \(F_b=\{x\in S:\pi(x)=b\}\), \(w_b=|F_b|\). Let \(E_K\) be the number of crossing carriers of \(S\) touching any fibre of size \(>K\). For positive integers \(t,K\) with \(K\ge t\),

\[
\frac{E_K}{n^2}\le\frac{\eta(t)}2+\frac{t^2}{3K},\qquad \eta(t)\longrightarrow0. \tag{1}
\]

Indeed, a crossing carrier projects to four distinct marks on a carrier \(\ell\) of \(B\). Sort its four labels by fibre size with a fixed tie-breaker, and denote their sizes by \(a\le e\le f\le d\). Two lifted points from two specified fibres determine the entire lifted line. So at most \(ae\) lines lift \(\ell\).

There is also a uniform bound of \(\eta(t)f^2\) lifts when \(f>t\). Let \(u,v,w\) be the labels of the three smallest fibres in sorted order. On the target line there is a unique real \(\lambda\ne0,1\) with \(w=(1-\lambda)u+\lambda v\). On every lifted line the points \(x,y,z\) above these labels obey exactly \(z=(1-\lambda)x+\lambda y\), because the projection restricts to an affine isomorphism of lines. Distinct lifts give distinct triples. The union \(A=F_u\cup F_v\cup F_w\) in the **original** product is cap-four and has size between \(f\) and \(3f\). Its three fibres may have different shapes.

The planar theorem \(\mathrm{FixedDivision.uniform}\) bounds the number of all ordered triples in a cap-four set \(A\) satisfying one such equation by \(o(|A|^2)\), uniformly in \(\lambda\). For a finite higher-dimensional \(A\), take an affine projection of its affine span to the plane that separates all pairs and preserves noncollinearity of all noncollinear triples. Such a map exists since each failure imposes a proper algebraic condition on the matrix of the map, and there are only finitely many conditions. Its finite image is cap-four, and affine equations of the displayed form survive. This gives the same bound in every dimension, with the same threshold. Explicitly, given \(\rho>0\), use the theorem at \(\rho/9\) and take \(t\) at least its size threshold. The count is then at most \((\rho/9)(3f)^2=\rho f^2\) for \(f>t\). Equivalently define \(\eta(t)\) as the supremum of lifts divided by \(f^2\) over all these instances with \(f>t\), taking zero for an empty family. This proves its limit. [FixedDivision.uniform](../FixedDivision.lean) · [Underlying bounded-ratio proof](../MergedBoundedRatios.lean) · [Earlier unequal-fibre estimate](../cartesian-four-lines.md)

For \(f>t\), charge \(\eta(t)f^2\le\eta(t)fd\) to the pair of largest fibres. Each unordered pair of labels determines at most one target carrier, so the total charge is at most \(\eta(t)\sum_{b<b'}w_bw_{b'}\le\eta(t)n^2/2\), where the sum uses any fixed label order. For \(f\le t\) and \(d>K\), there are at most \(ae\le t^2\) lifts per target carrier. At most \(n/K\) labels have size \(>K\). Each such label lies on at most \((|B|-1)/3\le n/3\) target carriers, since the other three labels on different carriers are disjoint. This proves (1).

## 3. Transfer all six pairs and their external witnesses

Set \(\epsilon=\gamma/[2(1+16q)]\). Choose an integer \(t\ge1\) with \(\eta(t)\le\epsilon\), then an integer \(K\ge\max\{t,2t^2/(3\epsilon)\}\). Thus \(E_K\le\epsilon n^2\). Points in fibres of size \(>K\) will be called heavy. The remaining points are light.

For a light point \(x\), let \(h(x)\) count heavy points \(z\) for which \(xz\) is a carrier in \(S\). Such a carrier crosses, since its endpoints have different fibre labels. A crossing carrier containing \(j\) heavy points contributes exactly \(j(4-j)\le4\) to the sum over light \(x\). Hence \(\sum_{x\ {\rm light}}h(x)\le4E_K\). Mark the light points with \(h(x)>n/(4q)\). There are at most \(16q\epsilon n\) marked points. Each point lies on at most \((n-1)/3\le n\) source carriers. Discard from the \(\gamma n^2\) candidates those through a heavy or marked point. Heavy points cost at most \(E_K\) carriers because every candidate crosses. Marked points cost at most \(16q\epsilon n^2\). At least \(\gamma n^2/2\) candidate carriers remain.

Fix one remaining carrier \(L\) and any of its pairs \(x,y\). There were at least \(n/q\) external common neighbors in \(S\). At most \(h(x)\le n/(4q)\) of them are heavy. Also at most \(4K\) points of \(S\) project onto the whole geometric line \(\pi(L)\). Indeed \(B\) has exactly the four projected marks there, and all four of their fibres are light. For \(n\ge16qK\) at least \(n/(2q)\) of the witnesses are light and project off \(\pi(L)\).

For each such \(z\), both joining lines \(xz\) and \(yz\) are nonconstant under projection, as their projected endpoints differ. Their four distinct marks therefore project to four distinct marks of \(B\) on each join. Cap-four makes these image joins carriers, and the projected \(z\) is geometrically external. Each surviving image witness accounts for at most \(K\) original witnesses. Thus the projected pair has at least \(n/(2qK)\ge |B|/(2qK)\) external common neighbors in \(B\). This works for each pair on the same line, so \(\pi(L)\) is counted by \(G_Q(B)\) for \(Q=2qK\) (or \(\lceil2qK\rceil\) if an integer is wanted).

For any remaining image carrier, fix two of its labels. Each has at most \(K\) lifts, hence at most \(K^2\) remaining source carriers could give that image. It follows that \(C=\gamma/(2K^2)\) works. In particular \(12Cn^2\le12G_Q(B)\le |B|(|B|-1)\). We may take \(n_0=\max\{1,\lceil16qK\rceil\}\). The size of the threshold in the fixed-division input is not evaluated here.

## A stronger conclusion from the ambient six-pair theorem

If one only needs the count in the image, the source hypothesis can be weakened to \(L_4(S)\ge cn^2\), where \(L_4\) counts all carriers. Both final constants \(C,Q\) then depend only on \(c\). This version allows the image to supply its own witnesses.

Perform step 1 with all source carriers. From (1) choose \(K\) depending only on \(\gamma=c^2/16\) so that \(E_K\le(\gamma/2)n^2\). At least \((\gamma/2)n^2\) crossing carriers remain with all four fibres of size at most \(K\). Dividing by \(K^2\) as above gives \(L_4(B)\ge\alpha n^2\), where \(\alpha=\gamma/(2K^2)\), hence \(|B|\ge\sqrt{12\alpha}\,n\).

Apply the ambient six-pair theorem with exceptional budget \(\nu=\alpha/2\). It gives numbers \(\theta>0\) and \(N\) depending solely on \(\nu\). For \(|B|\ge N\), fewer than \(\nu |B|^2\) carriers in \(B\) can have a pair with fewer than \(\theta|B|\) external common neighbors. The planar version applies in any dimension via the faithful affine projection used in step 2. It preserves every line trace because it separates all pairs and preserves both collinearity and noncollinearity of all triples. Taking \(n\ge N/\sqrt{12\alpha}\) gives

\[
G_{1/\theta}(B)\ge\alpha n^2-\nu |B|^2\ge(\alpha/2)n^2.
\]

This deduction verifies the count independently of the direct transfer of source witnesses in step 3. [AmbientSix.all_six_outside_exception](../AmbientSix.lean)

## Consequences and scope

A sequence of correlated products with a fixed positive six-pair density and unbounded size would already contain coordinate images of size comparable to the source, with a fixed positive six-pair density. Thus factors whose coordinate images have uniformly subquadratic \(G_Q\) for every fixed \(Q\) cannot produce a counterexample by taking arbitrary subsets of their products. The one-coordinate case allows an arbitrary cap-four set, so the theorem still needs an independent bound for the factor class to settle that case. The transfer controls \(B=\pi_i(S)\). A larger prescribed \(T_i\) has its own witness threshold \(|T_i|/Q\).

The lower threshold on \(n\) matters. Take \(S=\{0,1,2,3\}^2\). For any two points on either long diagonal, the other two corners of the axis-parallel rectangle are external common neighbors, witnessed by their full rows and columns. Hence \(G_8(S)\ge2=(1/128)|S|^2\). Each coordinate has just four collinear points and no external witnesses at all. This disproves a threshold-free positive lower bound.

The descent above is a written proof. The local Lean theorem supplies the fixed-division input. The companion finite check enumerates genuine carriers and witnesses with exact integer arithmetic, including the small exception and a correlated set with unequal fibres. [Finite check](product_check.py)
