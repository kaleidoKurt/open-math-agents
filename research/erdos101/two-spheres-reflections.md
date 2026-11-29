# Rich sphere secants and four-point lines with two marks on an ellipsoid

**Sphere secants.** Fix an ambient Euclidean dimension \(d\) and \(\varepsilon>0\). There are \(\gamma=\gamma(d,\varepsilon)>0\) and \(n_0(d,\varepsilon)\) with the following property. Let \(X\) consist of at most \(n\) points of one sphere in \(\mathbb R^d\), and let \(P\) be any finite set with at most four members on each line. For \(n\ge n_0\), at most \(n^\varepsilon\) centers of \(P\) lie on \(n^{1-\gamma}\) or more lines containing two distinct points of \(X\) **different from the center**. In particular, at most \(n^{o(1)}\) centers lie on \(\delta n\) such secants for any fixed \(\delta>0\). The statement is uniform in the sphere, \(X\) and \(P\). The distinction about the center is necessary: every \(p\in X\) lies on \(|X|-1\) lines through itself and a second point of \(X\).

**Two marked points on one ellipsoid.** Let \(T\) be any \(n\)-point real set with at most four points on each line. Fix one ellipsoid surface. In each fixed ambient dimension \(d\), at most \(O_d(n^{2-\eta_d})\) four-point lines of \(T\) contain two marked points of \(T\) on the ellipsoid, for some \(\eta_d>0\). If the ambient dimension may depend on \(n\), that count is uniformly \(o(n^2)\). Consequently every set covered by at most three ellipsoid surfaces, with at most four points on each line, satisfies the same bounds for all its four-point lines. The surfaces may have different shapes, centers and axes. An ellipsoid here is an affine image of a positive-radius Euclidean sphere in its own affine hull.

## A bounded list of affine spans

Write \(\alpha n\) for the required number of proper secants. A qualifying center \(p\) does not lie on the sphere, since a line meets a sphere in at most two points. The \(2h\ge2\alpha n\) endpoints of its \(h\) proper chords form a set \(E\subset X\) partitioned into mate pairs. Start with \(F=\mathbb R^d\). Whenever some proper affine subflat of \(F\) contains more than \(3|E|/4\) endpoints, restrict to that subflat. A subflat missing \(p\) contains at most one endpoint of each pair. Thus the chosen subflat contains \(p\), and every retained endpoint has its mate in that subflat. After at most \(d\) restrictions, \(p\in F\), \(|E|\ge2(3/4)^d\alpha n\), and every proper subflat of \(F\) contains at most \(3|E|/4\) endpoints. When \(\alpha n\) tends to infinity, \(j=\dim F\ge2\). The section of the original sphere by \(F\) is a positive-radius sphere in \(F\).

Choose one terminal \(F\) for each center. A given terminal \(j\)-flat has at least \(|E|(|E|/4)^j\) ordered affinely independent tuples of \(j+1\) points of \(X\), by successively avoiding an already spanned proper subflat. Each such tuple spans just one \(j\)-flat. Therefore at most \(O_d(\alpha^{-(j+1)})\) different terminal \(j\)-flats arise.

## Secant involutions and free tuples

Normalize one terminal flat to \(\mathbb R^j\) and its sphere to the unit sphere. On \(V=\mathbb R^{j+1}\) use \(B((x,s),(y,t))=x\cdot y-st\). The sphere consists of the null rays represented by \(\hat x=(x,1)\). Let \(G=O^+(j,1)\) be the Lorentz group preserving future null rays. For a center \(p\) put \(u=(p,1)\), which satisfies \(B(u,u)\ne0\), and define
\[
 r_u(z)=z-2\frac{B(z,u)}{B(u,u)}u.
\]
Exactly one of \(r_u,-r_u\) belongs to \(G\). Denote it by \(s_u\). Its projective action on a proper chord through \(p\) exchanges its endpoints: it preserves their projective line, sends a null point to a null point, and fixes that endpoint only in the tangent case. Distinct centers yield distinct maps, since a reflection has its normal as its unique one-dimensional negative eigenspace, and for \(j\ge2\) its negative cannot be another hyperplane reflection.

The group \(G\) acts freely on ordered \((j+1)\)-tuples of affinely independent unit-sphere points. Such a tuple gives a basis of null vectors \(v_1,\dots,v_{j+1}\). A stabilizer element scales each by some \(a_i>0\). Any two distinct future null rays have nonzero pairing, so \(a_i a_l=1\) for all distinct indices. With at least three vectors all \(a_i=1\), giving the identity. The tuple space is invariant since affine independence here is linear independence of homogeneous representatives.

Take \(Y\) to be the free tuples from \(X\cap F\); then \(|Y|\le n^{j+1}\). Every retained reflection satisfies \(|Y\cap s_uY|\ge\beta |Y|\) with \(\beta=c_d\alpha^{j+1}\) for a suitable \(c_d>0\). Indeed the independent tuples from its retained endpoints all map to independent tuples from the same endpoints.

## Nilpotent Lorentz subgroups

Every nilpotent subgroup of \(G\) has an abelian subgroup of index bounded in terms of \(j\) alone. The Malcev–Platonov lemma supplies a subgroup of bounded index simultaneously triangularizable over \(\mathbb C\). The following elementary argument proves that a triangularizable nilpotent subgroup \(H\subset G\) is abelian. [Breuillard–Green–Tao, Lemma 6.3 and Appendix B](https://arxiv.org/pdf/1005.1881)

Take a common complex eigenline of \(H\). The real and imaginary parts of a generator span an invariant real space \(W\) of dimension one or two; the induced action on \(W\) is abelian, given by real scalars or complex scalar multiplication. If the Lorentz form is nondegenerate on \(W\), split off \(W\) orthogonally. Restrictions to invariant subspaces and induced quotients of a simultaneous triangularization are triangularizable: intersect or project a common complete invariant flag and discard repetitions. A triangularizable group preserving a definite form is abelian, since an orthonormal basis adapted to the common flag makes all its matrices simultaneously unitary and triangular, hence diagonal. If \(W^\perp\) is Lorentzian, the time orientation restricts there, and induction on the ambient dimension applies. The one-dimensional cases are immediate; the same argument also covers Lorentz dimension two.

If \(W\) is degenerate, its radical is a real null line \(\ell\), since the real Witt index is one. It is invariant under \(H\). The subgroup of \(G\) stabilizing \(\ell\) acts faithfully by Euclidean similarities on the other boundary points. Here are details. Choose null generators \(e_+,e_-\) with \(\ell=\mathbb R e_+\), \(B(e_+,e_-)=-1\), and let \(E_0=\langle e_+,e_-\rangle^\perp\). The remaining boundary rays have unique representatives
\[
               b(x)=e_-+x+\tfrac12\|x\|^2e_+,\qquad x\in E_0.
\]
For \(g e_+=a_g e_+\) with \(a_g>0\), the normalized representative \(a_g g b(x)\) parametrizes the similarity \(x\mapsto D_g x+t_g\), where \(D_g=a_g A_g\) and \(A_g\) is the induced orthogonal transformation on \(\ell^\perp/\ell\cong E_0\). In Lorentz dimension at least three the action is faithful, since fixing all boundary rays fixes a free tuple as above. In Lorentz dimension two a subgroup fixing one null line fixes both null lines individually and consists of commuting diagonal matrices in the null basis.

The \(A_g\) for \(g\in H\) are simultaneously triangularizable and orthogonal, so they commute. Hence the normal linear parts \(D_g\) commute as well. For \(g,h\in H\), their commutator is now translation by
\[
                t=(I-D_h)t_g+(D_g-I)t_h.
\]
Conjugating a translation of vector \(v\) by \(g\) sends its vector to \(D_gv\). Repeated commutation with \(g\) and with \(h\) gives \((D_g-I)^k t=(D_h-I)^k t=0\) for some \(k\), by nilpotence. Normality gives \(D_gt=D_ht=t\). But the displayed formula makes \(t\) orthogonal to the common fixed space: \(\operatorname{im}(D-I)\) is orthogonal to \(\ker(D-I)\) for a normal \(D\). Thus \(t=0\). All elements of \(H\) commute, as claimed.

## A coset contains few of the reflections

Any left coset of an abelian subgroup of \(G\) contains at most \(\max(4,j+1)\) reflections \(s_u\) from a cap-four family of centers. If all distinct normals in the coset are pairwise \(B\)-orthogonal, they are linearly independent, since each is nonisotropic. Otherwise fix independent \(u,v\) with \(B(u,v)\ne0\), and set \(b=r_u r_v\). For any other normal \(w\) from this coset, \(r_u r_w\) commutes with \(b\): the corresponding signed products of coset representatives lie in the same abelian subgroup, and central signs cancel.

Writing \(W=\langle u,v\rangle\), one has \(\operatorname{im}(b-I)=W\) even when \(B|_W\) degenerates. Indeed
\[
 (b-I)x=-2\frac{B(x,v)}{B(v,v)}r_u(v)-2\frac{B(x,u)}{B(u,u)}u;
\]
the two functionals are independent, as are \(r_u(v),u\). The commuting operator \(r_u r_w\) preserves this image, and \(r_u\) preserves \(W\), hence \(r_w\) preserves \(W\). Its formula implies either \(w\in W\) or \(w\perp W\). In the latter case \(r_w\) commutes with \(b\), hence so does \(r_u\). Since \(r_u b r_u=b^{-1}\), this would make \(r_ur_v=r_vr_u\). The latter commutation forces \(r_u\) to preserve the normal line of \(v\), which by independence forces \(B(u,v)=0\). This contradiction leaves \(w\in W\). Thus the centers lie on the affine trace of \(\mathbb P(W)\), with at most four members.

## The incidence estimate

Let \(A\) be the \(m>0\) reflections assigned to the fixed flat. For each fixed positive integer \(J\), apply Murphy's free-action theorem to \(A,Y\) with
\[
                    L=\beta^{-2^J}(|Y|/m)^{1/J}.
\]
It produces a \(K\)-approximate group \(S\subset G\), \(K\ll_J L^{C}\), and a translate \(gS\) containing \(\gg_J L^{-C}m\) members of \(A\), where the exponent \(C\) is absolute. Freeness also gives \(m\beta|Y|\le |Y|^2\) by counting ordered pairs of tuples, hence \(L\ge1\). [Murphy, Theorems 24 and 28](https://arxiv.org/pdf/1907.13569#page=22)

View \(S\) as a real matrix approximate group in \(\mathrm{GL}_{j+1}(\mathbb C)\). The characteristic-zero linear approximate-group theorem covers it by \(O_j(K^{C_j})\) left cosets of a nilpotent subgroup \(H\). For each translated covering coset meeting \(G\), choose \(g_0\) in the intersection; this intersection is \(g_0(H\cap G)\). The preceding Lorentz lemma splits each such coset into \(O_j(1)\) abelian cosets in \(G\), each carrying \(O_j(1)\) relevant reflections. We conclude \(m\ll_{d,J} L^{C_d}\) for an exponent independent of \(J\). [Breuillard–Green–Tao, Theorem 2.5](https://arxiv.org/pdf/1005.1881#page=6)

Summing over the bounded list of terminal flats gives, whenever \(\alpha n\) is sufficiently large in terms of \(d\),
\[
    |P_{\mathrm{rich}}|\le C_{d,J}\,\alpha^{-C_{d,J}} n^{C_d/J}.
\]
Here constants in the exponent of \(n\) have absorbed \(j+1\le d+1\). For a prescribed \(\varepsilon\), choose \(J\) large enough and then \(\gamma>0\) small enough to substitute \(\alpha=n^{-\gamma}\). This gives the sphere-secant assertion.

## Two marks and uniform dimension reduction

First treat a sphere \(S\). A qualifying four-point line has exactly two points of \(T\) on \(S\) and exactly two outside \(S\). For an off-sphere vertex \(p\), its number of qualifying incidences is at most the number of its proper secants of \(X=T\cap S\). The sphere-secant theorem with \(\varepsilon=1/2\) shows that at most \(n^{1/2}\) such vertices have \(n^{1-\gamma}\) or more incidences. Each has at most \(n\) incidences overall. Summing over all off-sphere vertices counts every qualifying line twice and gives \(O_d(n^{3/2}+n^{2-\gamma})\). There is no constraint on the two off-sphere points beyond their membership in \(T\).

For arbitrary dimension, suppose that \(T\) has at least \(c n^2\) qualifying four-point lines for a fixed positive \(c\). Regard their complete four-point supports as hyperedges. Repeatedly delete a vertex of current retained-edge degree below \(cn/2\), deleting each whole incident edge. At most \(cn^2/2\) edges are removed, so the surviving hypergraph has at least \(cn^2/2\) edges and minimum degree at least \(cn/2\). Through each vertex, the other triples in these incident edges are disjoint. Every surviving vertex sees at least \(3cn/2\) other surviving points on lines containing a third surviving point. The surviving set \(T'\) is therefore a fractional Sylvester–Gallai configuration with parameter at least \(c\). Its real affine dimension is bounded by \(12/c\), since the affine rank of real coordinate vectors is unchanged over \(\mathbb C\). [Dvir–Saraf–Wigderson, Theorem 1.9](https://doi.org/10.1017/fms.2014.2)

In the affine hull of \(T'\), the sphere cuts out a sphere, a point or the empty set. The retained edges have both original sphere marks, so the section must be a positive-radius sphere. The fixed-dimensional two-mark bound gives \(O_c(n^{2-\eta(c)})\) such four-point lines on \(T'\), contradicting the surviving \(cn^2/2\) for sufficiently large \(n\). This proves the arbitrary-dimensional uniform little-o.

For one ellipsoid, a nonsingular affine change of ambient coordinates takes it to a sphere in its affine hull; an affine normalization of a lower-dimensional hull extends to ambient space by choosing a linear complement. The sphere in that hull lies on a full-dimensional sphere of the same center and radius. Incidences and size bounds are preserved. If \(T\) is covered by at most three ellipsoids, assign each point one covering ellipsoid. On each four-point line two points have the same assigned ellipsoid, and summing the single-ellipsoid estimate proves the result. In particular this applies to two arbitrary spheres. With \(o(n)\) outliers from the three-ellipsoid union, the uniform little-o persists, since the lines containing any outlier account for at most \(o(n^2)\) four-point lines.

The dimension dependence of the power saving is necessary. Before their generic planar projection, the even-\(k\) construction of Solymosi and Stojaković lies on \(k/2\) concentric spheres. With \(k=4\) it has \(n^{2-O(1/\sqrt{\log n})}\) four-point lines, each with two points on each of two spheres. [Solymosi–Stojaković, even case of Theorem 1](https://doi.org/10.1007/s00454-013-9526-9)
