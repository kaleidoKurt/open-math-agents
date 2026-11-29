# Three local coordinate systems force a bounded-degree curve

Let \(S\) be \(n\) real plane marks with at most four on a line. Each marked pin \(p\) chooses its own multiplicative coset \(\lambda_p\Gamma_p\subset\mathbb C^\times\), with \(\Gamma_p\) of rank at most \(r\). The generators and torsion may vary with the pin. Consider either of the following measurements of a different mark \(q\).

* In a pencil, \(t_p(q)=L_p(q)/M_p(q)\) for independent homogeneous linear forms vanishing at \(p\). The coefficients may be complex. This measures the direction of \(pq\) in any chosen projective parameter at \(p\).
* In a fixed real Euclidean chart, \(t_p(q)=\|q-p\|^2\). This measures distance and allows a different subgroup and scale at every pin.

Call a directed pair eligible when its measurement belongs to the chosen coset. A pin qualifies on a four-point line when its three other marks are eligible. In the pencil case the three directions agree, so one eligible direction suffices. Uniformly in the chosen groups and in the point set, the number \(M\) of four-lines with at least two qualifying pins satisfies
\[
                        M\le \exp(C(r+1))n^{2-1/78}.
\]
With one qualifying pin there is still a power saving, using a previous written two-mark secant bound. Without that extra input, positive density with even one qualifying pin forces a bounded-degree curve through a positive fraction of the chosen targets. This last implication also works for directed records restricted to a designated target set if they occur on a positive quadratic number of lines.

## Common neighbors of three pins

Divide each measurement by its pin's chosen \(\lambda_p\). For three pins in the pencil case, require that their six zero and pole lines be pairwise distinct. Any pin has at most six incompatible other pins. A shared line must contain both pins, and at most three further real marks lie on each of the first pin's two divisor lines. This remains valid for a complex line.

The three rays through a common target are concurrent, so normalized values \(t_i\in\Gamma_i\) satisfy
\[
                  \det(L_1-t_1 M_1,L_2-t_2 M_2,L_3-t_3 M_3)=0,
\]
where fixed scaling has been absorbed in the forms. This polynomial in the three parameters is nonzero. Choose one line in each of the first two pencils meeting away from the third pin, then a line through the third pin missing their intersection. Finite parameters suffice since they form a dense subset. Its support is contained in \(\{0,1\}^3\).

For squared distances, *any* three distinct pins work. Their unscaled values \(s_i=(x-a_i)^2+(y-b_i)^2\) satisfy a nonzero polynomial equation of degree at most two. If the centers are noncollinear, the differences \(s_2-s_1,s_3-s_1\) recover \(x,y\) by an invertible affine-linear transformation. Substitution in the formula for \(s_1\) gives the equation, which is nonzero by shifting all \(s_i\) by the same constant. For collinear centers a nontrivial affine-linear dependence between the two differences gives an equation. Rescaling the three coordinates by their nonzero constants preserves these facts.

In either case write the resulting relation as \(\sum_{\alpha} c_\alpha t^\alpha=0\), omitting zero coefficients. Fix a monomial in the support and, at a solution, take an inclusion-minimal vanishing subcollection containing it. This subcollection has at least two terms and no nonempty proper vanishing part, since removing a vanishing part omitting the fixed term would contradict minimality as well. Divide by the fixed term to obtain a nondegenerate linear unit equation. Its tuple of ratios lies in the image of \(\Gamma_1\times\Gamma_2\times\Gamma_3\) under a monomial homomorphism, of rank at most \(3r\). For any choice of the subcollection the number of ratio tuples is bounded by \(\exp(C(r+1))\), including arbitrary torsion. The number of its terms is bounded absolutely. Hence each common eligible neighbor satisfies one of \(B_r\le\exp(C(r+1))\) equations \(t^e=\kappa\), with \(e\) a nonzero difference of exponents and \(\kappa\ne0\). [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

In the pencil case the pullback of each equation is a nonzero homogeneous polynomial of degree at most \(\sum|e_i|\le3\). Its two products of linear factors are coprime since the six lines are distinct. In the distance case put \(z=x+iy,\ w=x-iy\) over \(\mathbb C\). Each squared distance factors as \((z-z_i)(w-\overline{z_i})\); these six affine lines are pairwise distinct for distinct real centers. A difference of exponent vectors of total degrees at most two has positive and negative parts each of total degree at most two. Clearing denominators gives a nonzero polynomial of degree at most four. These nonzero assertions hold for all coset scalings. A nonzero real or imaginary coefficient part of the resulting polynomial suffices on real targets.

## Covering original marks while preserving original lines

For each counted line choose three arcs from one qualifying pin to its other marks. If it has at least two qualifying pins, choose instead **one incoming arc to each of the four** from a different qualifying pin on it. Each ordered pair identifies its line. An arbitrary selection of at least one of these arcs per line also suffices for the positive-density conclusion about a designated target set. Assume \(M\ge C_0 n\) for a sufficiently large absolute constant; the smaller case satisfies the upper bounds directly.

While at least \(M/2\) arcs have uncovered targets, let \(d_q\) be the current indegrees. At a target with \(d_q\ge28\), at least \(d_q(d_q-7)(d_q-14)/6\) unordered triples of its incoming pins are pairwise compatible. The bound counts ordered choices successively before dividing by six. Discard targets of indegree below 28 at a cost of at most \(28n\) arcs. By Hölder the sum of \(d_q^3\) over the rest is \(\gg M^3/n^2\). Averaging over the at most \(n^3\) pin triples finds a compatible triple with \(\gg M^3/n^5\) common uncovered targets. Some one curve of the triple therefore covers \(\gg M^3/(B_r n^5)\) of them. After at most \(K=O(B_r n^6/M^3)\) curves have been chosen fewer than \(M/2\) arcs can remain. One step alone gives \(\gg_{\delta,r} n\) original target marks on one curve if \(M\ge\delta n^2\).

At least \(M/2\) lines have all their chosen targets covered. With two qualifying pins, assign each such line to a tuple of four covering curves for its four marks. Each union in this classification has degree at most 16. Its line components contain at most \(4\cdot16\) marks; original lines incident to any of these marks cost \(O(n)\) per tuple. For the remaining points the cited theorem on proper collinear quadruples gives \(O(n^{11/6})\) per tuple, uniformly in its coefficients. Hence
\[
       M\ll K^4 n^{11/6}\ll B_r^4 n^{24+11/6}/M^{12},
\]
which yields the exponent asserted above. The argument also applies in the real projective plane using an affine chart missing the marks. [Raz, Sharir and de Zeeuw, Corollary 6.3](https://arxiv.org/pdf/1504.05012#page=30)

With one qualifying pin, assign two of the three covered marks to covering curves. Their union has degree at most eight. The earlier two-mark secant theorem gives \(O(n^{2-\eta_8})\) lines per pair, so \(M\ll K^2n^{2-\eta_8}\). This yields \(M\le\exp(C(r+1))n^{2-\eta_8/7}\). This one-pin exponent invokes that written theorem; the direct first-curve conclusion and two-pin exponent above use only the stated published inputs. [Two-mark secant proof](https://github.com/kaleidoKurt/open-math-agents/blob/9c3ea764552e2f6b399b13fb9a7b480ccdab5d9f/research/erdos101/bounded-degree-secants.md)

For distance measurements the three signed products at a pin on a four-line can be used in place of the three squared distances: if the products lie in \(\lambda_p\Gamma_p\), all three squares belong to that coset. For direction measurements high multiplicative energy at many rich pins is also sufficient. Indeed, if the actual four-line directions at each of \(\epsilon n\) pins have energy at least \(\epsilon n^3\) in the chosen coordinates, Balog–Szemerédi–Gowers gives a subset of \(\gg_\epsilon n\) directions with bounded doubling. The abelian Freiman theorem places this subset in a coset progression of bounded rank and size \(O_\epsilon(n)\), hence in a coset of a subgroup of bounded rank (the finite kernel is torsion). One directed line is counted at most four times. The one-pin estimate rules out this situation for large \(n\). Equivalently, the sum of these energies is \(o(n^4)\), uniformly over the pencil coordinates. Undefined directions and coordinates zero or infinity are omitted. This measures only the directions of actual four-point lines. [Tao, Balog–Szemerédi–Gowers](https://arxiv.org/abs/math/0601431) · [Green and Ruzsa, Freiman's theorem in an arbitrary abelian group](https://arxiv.org/abs/math/0505198)

Four collinear real marks always have the three signed products. Incidence does not by itself assign a bounded-rank coset containing them at all the spokes of that pin. [Signed powers and the exact counting bound](pinned-powers.md)
