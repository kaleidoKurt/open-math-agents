# Using the fourth point to recover one common additive label

Write the four marks on an original real line in order as \(p_1,p_2,p_3,p_4\), in either orientation. Let \(a,b,c>0\) be the three successive lengths in a fixed affine chart. For a multiplicative subgroup \(\Gamma\subset\mathbb R_{>0}\) of rank \(r\), ask for three pieces of information on a line:

1. At \(p_2\), the ratio of its two distances on the \(p_4\) side belongs to \(\Gamma\).
2. At \(p_3\), the ratio of its two distances on the \(p_1\) side belongs to \(\Gamma\).
3. At **one** exterior point, some ratio of two distances to the other three belongs to \(\Gamma\).

There are no selected distance values and no restriction on their sizes. The subgroup is shared across the lines. It may depend on the configuration. The test is unchanged by invertible affine transformations: on each individual carrier all lengths are scaled by one positive factor.

**Fourth-point elimination.** If \(M\) lines pass, at least \(M\exp(-C(r+1))\) of those original lines have the same scalar \(U>1\) with
\[
                      p_1+(U-1)p_3=U p_2
\]
in affine vector coordinates after orienting toward the chosen exterior test as below. Thus labels \(a(p)=p,\ b(p)=(U-1)p,\ c(p)=Up\) are injective within their roles and give \(a+b=c\), with no fourth label. If disjoint point pools are required, three-coloring costs at most 27. This result gives a fixed positive loss for bounded \(r\). It also applies when the three tests use three fixed groups: take the group they generate, of rank at most the sum.

## Where real order enters

Reverse the line when necessary so the tested exterior point is \(p_1\). Put \(U=(a+b)/b,\ V=(b+c)/b\), both greater than one and in \(\Gamma\). In units of \(b\) the three distances at \(p_1\) are \(U-1,\ U,\ U+V-1\). Let \(W>1\) be the larger divided by the smaller for whichever pair passes. There are exactly three possibilities:

| Chosen ratio \(W\) | Identity of positive real numbers |
| --- | --- |
| \(U/(U-1)\) | \(1/U+1/W=1\) |
| \((U+V-1)/U\) | \(UW+1=U+V\) |
| \((U+V-1)/(U-1)\) | \(UW+1=U+V+W\) |

Each is a nondegenerate unit equation. In the last two cases one side consists of \(UW\) and \(1\), while every term on the other side is greater than \(1\). In a partition into two disjoint vanishing pieces, each must use one of the positive-side terms. The piece using \(1\) would equate it to a nonempty sum of numbers exceeding it. This also covers coincident values of terms. The first case is immediate from positivity. Normalize the last two equations as \(U+V-UW=1\) and \(U+V+W-UW=1\). The unknown tuple lies in a product subgroup of rank at most \(4r\). The uniform unit equation theorem gives at most \(\exp(C(r+1))\) normalized tuples over all three cases, with the first case determining \(U\) by its reciprocal. The resulting finite list for \(U\) is shared across all carriers. On the retained ones \(p_3-p_1=U(p_3-p_2)\), as claimed. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604) · [Lean checks of the order and identities](StraightLineLabels.lean)

The earlier uniform bound for any one affine fraction now gives
\[
            M\le C n^2\exp\!\bigl(C(r+1)-c(\log(2n))^{1/7}\bigr).
\]
This uses the cap on collinear points. For completeness, if the additive energy of \(S\) is \(n^3/K\), polynomial Balog–Szemerédi–Gowers gives \(A\subset S\) of size \(n/(2K)^{O(1)}\) or greater, with doubling \(L\le(2K)^{O(1)}\). Sanders gives a proper progression \(P\subset2A-2A\) of rank \(O(\log^6(2L))\) and size at least \(|A|\exp(-O(\log^6(2L)\log(2\log(2L))))\); the torsion subgroup is trivial. By Plünnecke \(|A+P|\le L^5|A|\). Averaging places at least \(|P|/L^5\) points of \(A\) in a translate of \(-P\). Its slices parallel to any nontrivial side contain at most four such points, so that side has at most \(4L^5\) elements. Taking logarithms gives \(\log(2n)=O(\log^7(2K))\). For any fixed \(U>1\) the number of triples above is at most \(\sqrt{n E_+(S)}\), by Cauchy–Schwarz on the output and then on the two dilated difference multiplicities. This proves the displayed estimate. A fixed positive fraction passing therefore requires \(r\gg_\delta(\log n)^{1/7}\) for sufficiently large \(n\), even when the chart and the global group are chosen after seeing the marks. [Tao, Balog–Szemerédi–Gowers](https://arxiv.org/abs/math/0601431) · [Sanders, Theorem 1.1](https://doi.org/10.2140/apde.2012.5.627)

Both inner tests by themselves leave infinitely many real shapes even in the fixed rank-one group \(\langle2\rangle\). For \(U=2^j\) and \(V=U^2\), take positions \(0,U-1,U,U+U^2-1\). One increasing interior fraction for each of the four triples is respectively \((U-1)/U,\ (U-1)/(U^2+U-1),\ U/(U^2+U-1),\ 1/U^2\). All four are nonconstant rational functions. Every reordering takes a fixed fractional linear transform of the corresponding fraction. Any fixed finite list of triple shapes therefore covers only finitely many \(j\). The examples can be put on separate generic carriers without further collinear triples. Their density tends to zero.

## A near-quadratic geometry where affine ratio tests miss existing group labels

For arbitrarily large \(n\) there are real configurations with no five collinear and \(n^2\exp(-O(\sqrt{\log n}))\) original lines with consistent additive triples in an abstract label space. Yet for **every** marked pin \(o\), even after choosing a different affine chart keeping \(o\) finite and a different subfield \(F_o\subset\mathbb R\) of transcendence degree at most \(r\), at most
\[
                         \exp(O((r+2)\sqrt{\log n}))
\]
of its four-point lines have **any** affine division ratio of three distinct finite marks in \(F_o\). This includes ratios in a pin's own rank-\(r\) multiplicative group; the field generated by such a group has transcendence degree at most \(r\). The estimate concerns the affine ratios in the chosen chart and is valid when the triple omits the pin. Choosing the line at infinity through the pin would lose the conclusion. These configurations use a transcendental real projection.

Use the integer two-shell construction with coordinate bound \(B=\exp(O(\sqrt{\log n}))\). Its designated sets on each carrier are \(2x-y,x,y,2y-x\), and its total size and line count have the stated relation. Use homogeneous rational representatives \((1,v)\). Map their vector space to \(\mathbb R^3\) by a matrix whose entries are algebraically independent over \(\mathbb Q\), then projectivize. Each prescribed noncollinearity and distinctness survives by genericity. The original abstract labels \(2x,-y,2x-y\) still sum correctly on the projected designated lines. Role coloring, if needed, keeps a fixed proportion. [Source construction and size estimates](pencil-projection-obstruction.md) · [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327)

Fix one original pin with representative \(O\). Suppose there are \(k\) accepted spokes from which one can pick representatives \(X_1,\ldots,X_k\) independent modulo \(O\). Put \(o=\pi O,\ x_i=\pi X_i\). The \(3k\) entries of the \(x_i\) are algebraically independent over \(K=\mathbb Q(o_1,o_2,o_3)\): rational independence of \(O,X_1,\ldots,X_k\) makes these vector images independent linear coordinates on the matrix space. Normalize the chosen chart covector \(\ell\) by \(\ell(o)=1\) and put \(m_i=\ell(x_i)\). Its coefficients contribute at most two to transcendence degree over \(K\). Choose an index \(j\) with \(\ell_j\ne0\). Knowing \(\ell,m_i\) and the two other entries of \(x_i\) recovers its \(j\)-th entry. It follows that
\[
                 \operatorname{trdeg}_K K(m_1,\ldots,m_k)\ge k-2 .
\]

On the \(i\)-th source spoke each representative \(P\) can be written \(P=\alpha_P X_i+\beta_P O\) with rational coefficients; its chart weight is \(\alpha_Pm_i+\beta_P\). For distinct marks these linear polynomials give distinct projective coefficient pairs. If \(C=sA+tD\) is the source relation of a chosen ordered triple with affine source representatives and \(s+t=1\), its projected affine fraction from \(A\) toward \(D\) is \(t\ell(\pi D)/\ell(\pi C)\). This is a nonconstant fractional linear function of \(m_i\); the nonzero determinant follows from distinctness of \(D,C\). Every ordinary directed ratio of differences of the triple is a nonconstant fractional linear transform of this value. Taking absolute values of signed ratios costs only a possible minus sign. Its field, together with \(K\), therefore recovers \(m_i\), even when one of the marks is \(O\). All chosen ratios belonging to \(F_o\) implies \(k-2\le r\).

Take a maximal independent set of accepted spokes modulo \(O\). Every accepted spoke is in their span with \(O\), a source projective flat of dimension at most \(r+2\). In the original affine lattice such a flat contains at most \((2B+1)^{r+2}\) marks by an injective coordinate projection. This bounds the number of accepted carriers through the pin and proves the estimate. For fixed \(r\), at most \(n^{1+o(1)}\) lines qualify even after all pins are used. Thus an \(n^{2-\epsilon}\) threshold, for any fixed \(\epsilon>0\), cannot force these metric coordinates to reveal group labels that the configuration already possesses. For a genuinely fixed proportion of \(n^2\), deriving a common low-rank family or an alternative injective labeling remains open.

Fixed positive density does force a bounded-transcendence-degree coordinate field on a core retaining at least half the designated marks. This core also admits a realization over a number field with the same curve tests up to any prescribed degree. Other fourth-label tests allow rational rules at each pin, or bound the number of lines explained by signed distance products. [What density forces](straightedge-core.md) · [Rational rules](rational-row-labels.md) · [Signed distance products](pinned-powers.md)
