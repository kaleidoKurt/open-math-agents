# Near-quadratic real configurations obstruct every choice of scalar endpoints

There is a sequence of rational planar sets with \(N\to\infty\), at most four points on any line, and \(L=N^{2-o(1)}\) four-point lines. Give each point \(p\) at most \(H\) arbitrary nonzero real weights, for any fixed \(H\). A line passes if, for **some** three distinct marks \(p,q,d\) on it and weights from the lists at its two endpoints,

\[
                  w_p(x_p-x_d)=w_q(x_q-x_d).
\]

Here \(x\) is any affine coordinate separating the marks. The largest fraction of passing lines tends to zero. The count is over **all** four-point lines of the set. Yet each of those same lines has four distinct marks with injective role labels satisfying \(a+b=c+d\) in a single torsion-free abelian group. For this sequence \(L/N^2\to0\). It tests the endpoint selection route up to the exponent two and leaves the fixed-positive-density problem open. The preceding finite [private-determinant grid](private-bracket-grid.md) motivates the construction.

## A grid with integral interpolation on each line

Fix \(k\ge2\). For digit values \(a=0,1,2,3\) use the four integer vectors

\[
                   v_0=0,\quad v_1=(1,0),\quad v_2=(0,1),\quad v_3=(2,4).
\]

In family \(j\), set \(v_{j,a}=S_jv_a\), with \(S_j\in\mathrm{SL}_2(\mathbb Z)\) to be chosen. For each word \(I\in\{0,1,2,3\}^k\), let \(z_I=Z+\sum_j v_{j,I_j}\), for an integral two-vector \(Z\). A tag is the projective point

\[
   P_I=[z_I:y_1:\cdots:y_{k-1}],\qquad y_i=-\det(v_{i,I_i},z_I).
\]

Fix all but one digit, in family \(j\). The four tags are on a projective line, and projection onto the two coordinates \(z\) gives an isomorphism from its underlying vector plane to \(\mathbb Q^2\). To see this, take \(n_i=e_i\) for \(i<k\) and \(n_k=-\sum_{i<k}e_i\). Put \(c_{i,a}=v_{i,a}\) for \(i<k\), and \(c_{k,a}=Z+v_{k,a}\). Each chosen digit imposes \(\det(c_{i,a},z)+n_i\cdot y=0\). All \(k\) equations hold at the tag because their determinant terms sum to \(\det(z_I,z_I)=0\). On fixing the other \(k-1\) digits, their \(n_i\)'s give an invertible matrix, so \(y\) is linear in \(z\) on the whole carrier. Moreover the four **actual integral representatives** \(z_a\) there generate \(\mathbb Z^2\). Their differences \(z_1-z_0,z_2-z_0\) are the two columns of \(S_j\).

We choose the matrices and \(Z\) so that all the following facts hold together.

1. The \(z_I\) have nonzero first coordinate \(h_I\) and give pairwise distinct projective directions. Every collinear tag triple belongs to a coordinate line.
2. Each unordered pair \(a,d\) on each coordinate line \(B\) has its own odd prime, of valuation one in \(D_{B,ad}=\det(z_a,z_d)\) and zero in all the other listed determinants.

Here are details of the simultaneous choice. For any coordinate line and \(a<d\), the bracket as a polynomial in \(Z\) is

\[
  \det\left(Z+\sum_{i\ne j}v_{i,I_i}+v_{j,a},\ v_{j,d}-v_{j,a}\right).
\]

The six differences of the seed represent six different projective directions. Generically all directions belonging to different families are different as well. Two brackets using the same digit pair and family, but different fixed digits, have unequal constant terms generically. Indeed, choose a changed family \(i\ne j\). Varying \(S_i\) lets the nonzero difference in that family vary over all nonzero real two-vectors. Its determinant against the fixed digit difference is nonconstant. The same argument makes the sums of offsets different for every two different words. These are finitely many nonempty open conditions on the matrices.

For incidence genericity, temporarily set \(Z=t(1,0)\) and dehomogenize by the first coordinate. In affine coordinates use \(t z_2/z_1,y_1/z_1,\ldots,y_{k-1}/z_1\). For \(t\ne0\) this is an invertible change of chart coordinates. As \(t\to\infty\), the first coordinate tends to \(\sum_i (v_{i,I_i})_2\) and the others to \((v_{i,I_i})_2\) for \(i<k\). An invertible linear change gives the full axis grid of the \(k\) digit projections. Generically its only collinear triples are in one coordinate. A repeated value of a varying coordinate in two out of three words prevents collinearity. If three values differ in two coordinates, their division ratios must agree. In each coordinate that ratio is a nonconstant function of the second row of \(S_i\), since its three seed vectors are noncollinear. The rows from two different families vary independently. Distinct digit values, distinct words and absence of all unintended triples thus hold in the limiting grid. A nonzero minor stays nonzero for sufficiently large finite \(t\). Consequently these conditions can be enforced by avoiding finitely many zero sets in \(Z\) after choosing the matrices.

Integral specializations of the matrices satisfying the open conditions exist. For instance the products of an upper, a lower and an upper unipotent matrix, with three integer parameters, are Zariski dense in \(\mathrm{SL}_2\). Over the reals these products cover the open set of matrices with nonzero lower-left entry. Integer tuples are Zariski dense in affine parameter space. This argument also supplies simultaneous genericity for independent families.

For the chosen integer matrices the bracket forms are nonconstant and pairwise nonproportional as affine polynomials in the two variables \(Z\). Assign a distinct sufficiently large odd prime to each. Avoid the finite set of primes that erase a nonzero linear part or make two forms proportional. Modulo its prime, a bracket line contains a point on no other bracket line, since each other line rules out at most one point. Lift to the prime square with valuation precisely one using a nonzero linear coefficient. Chinese remaindering the two coordinates gives an integral residue class of \(Z\) realizing all conditions on valuations. This full-rank lattice translate is Zariski dense. Choose \(Z\) in it preserving the required incidences, all \(h_I\ne0\), and all different directions: each determinant for two different words has a nonzero linear part by distinctness of their offset sums.

There are now \(n_0=4^k\) tags and exactly \(M=k4^{k-1}\) four-point tag lines. Using \(x=z_2/z_1\) on the tag chart, an oriented pair \(p,q\) with third mark \(d\) has gain

\[
             \frac{x_p-x_d}{x_q-x_d}
               =\frac{D_{B,pd}}{D_{B,qd}}\frac{h_q}{h_p}.
\]

Here brackets use the indicated order. If each selected line satisfies the weight equation, choose one successful edge for that carrier between the vertices \((p,w_p),(q,w_q)\) of the list graph. Any simple cycle uses distinct carriers. Its directed weight quotients multiply to one, and its chart factors telescope. The odd prime private to its first numerator occurs nowhere else in its bracket product. This contradicts valuation one. The graph is a forest on at most \(Hn_0\) vertices and has at most \(Hn_0\) selected carriers. Repetition of a physical point on a cycle with a different weight causes no issue.

## A sphere over each tag

Choose a positive definite integral Gram matrix \(R=\left(\begin{smallmatrix}A&B\\ B&C\end{smallmatrix}\right)\) and an ambient dimension \(s\ge2\). Use \(R(z)=Az_1^2+2Bz_1z_2+Cz_2^2\). Over tag \(I\) place all the points

\[
             \left(P_I/h_I,\ w/h_I\right),
         \qquad w\in\mathbb Z^s,\quad \|w\|^2=R(z_I),
\]

where \(P_I/h_I\) denotes the affine representative with first coordinate one. This is a finite rational configuration. Within a single fiber a line meets its sphere at most twice. On a line whose projection to the tags varies, the projection is injective. If it carries four points, its projected line is one of the \(M\) coordinate lines. The cap is therefore four.

On a moving line above any such tag line, the word depends on \(z\) by

\[
                     w=z_1 u+z_2 v
\]

for unique vectors \(u,v\). Indeed \(w/h\) is an affine function of \(z_2/h\) on the line, with \(h=z_1\). If four integer words occur then \(u,v\) are integer vectors: express each standard basis vector as an integral combination of the four \(z\)'s and apply the indicated linear map. The homogeneous binary quadratic \(\|z_1u+z_2v\|^2-R(z)\) vanishes at four distinct projective directions. Already three zeros force it to vanish identically. Thus \((u,v)\) has Gram matrix \(R\). It produces a mark at **every** tag and its copy contains all \(M\) tag carriers. Conversely every integral realization of \(R\) produces just such a copy. Since two different tag directions determine the map, no four-point carrier belongs to two copies. A generic affine rational projection to the plane preserves distinctness and every noncollinear triple of this finite configuration, hence all four-point lines and their affine ratios.

Write \(G\) for the number of integral realizations of \(R\) in dimension \(s\). The exact four-point line count is \(L=GM\). In any copy, each gain is the one from its tag line, since the projection and the graph over the tags are affine on that carrier. Each forest has at most \(Hn_0-1\) edges. Conversely the distinct-carrier forest constructed in the [finite extremal argument](private-bracket-grid.md) attains \(\min(M,Hn_0-1)\) on the same digit grid. Propagate weights along its trees, and use those same tag lists at every physical mark of each tag. Every copy then attains the same bound at once. The exact optimum over all assignments is

\[
               G\min\{M,H4^k-1\}.
\]

In particular the passing fraction is at most \(4H/k\), and the least uniform list size passing every actual carrier is \(\lfloor k/4\rfloor+1\). This accounts for lists shared by several copies. It applies to every separating affine coordinate after the planar projection because division ratios are affine invariant on each carrier.

## How close the line count comes to quadratic

Take \(u,v\in\{1,\ldots,m\}^s\). At most \(m^{s+1}\) ordered pairs are proportional, since fixing \(u\) and the first entry of \(v\) determines a proportional \(v\). There are at most \((sm^2+1)^3\) possible Gram matrices. For \(s,m\ge2\) some positive definite choice has

\[
           G\ \ge\ \frac{m^{2s}}{2(sm^2+1)^3}.
\]

Every word on a sphere has coordinates bounded in absolute value by \(C_k m\sqrt{s}\) for a constant depending on the finite template, by the triangle inequality applied to a realizing pair from the cube. Thus \(N\le n_0(2C_k m\sqrt{s}+1)^s\). Set \(s=k+2\) and let \(m\) grow sufficiently fast with \(k\) that \(\log (n_0 C_k s)=o(\log m)\). The bounds give \(\log L/\log N\to2\).

For each fixed \(k\) one may sharpen this to \(L\ge N^2\exp(-O_k(\sqrt{\log N}))\) for arbitrarily large \(N\). A fiber is in the ball of radius \(C_k m\sqrt{s}\). Weighting lattice points by \(\exp(-\|w\|^2/(C_km)^2)\) gives the ball at most \([e(1+\sqrt\pi C_k m)]^s\) points, using the one-dimensional Gaussian integral to bound its lattice sum. With \(m=\lceil e^s\rceil\), the estimates give \(\log L\ge 2s^2-O_k(s)\) and \(\log N\le s^2+O_k(s)\); the pair count gives \(s=O(\sqrt{\log N})\). Thus for **any** prescribed \(\omega(N)\to\infty\) we can take \(k\to\infty\) by a diagonal choice with \(L\ge N^2\exp(-\omega(N)\sqrt{\log N})\) and still have vanishing optimal passing fraction for each fixed \(H\).

To check the actual density, each of the \(G\) whole copies contributes \(\binom{n_0}{2}\) different physical pairs. No pair belongs to two copies, because their two tag directions are independent. Therefore

\[
       \frac{L}{N(N-1)}\le \frac{M}{n_0(n_0-1)}=\frac{k}{4(4^k-1)}.
\]

## An actual four-label law on every line

Label a physical mark by \(F(I,w)=(v_{1,I_1},\ldots,v_{k,I_k},w)\) in an integer lattice. This is injective. On any native line every fixed family is constant, the variable family satisfies \(5v_{j,0}+v_{j,3}=2v_{j,1}+4v_{j,2}\), and the same identity holds for its four \(z\)'s. Linearity of its integer map gives the identity for the words. Hence \(5F_0+F_3=2F_1+4F_2\) on **every** actual four-point line. Use the indicated four integer multiples as the role maps; each is injective. If disjoint pools are desired, assigning each point one of four colors at random retains at least a \(4^{-4}\) fraction for one coloring. Obtaining three group labels at fixed quadratic density is the open step in the [cubic capture argument](group-table-capture.md). The forest argument concerns scalar lifts and does not bound arbitrary group labels.

## A finite test modulo powers of two

For a nonzero rational gain \(r\), take its signed odd part \(r/2^{v_2(r)}\) modulo \(2^b\). At \(b=1\) every edge admits the same unit weight. For each fixed template there is a finite level \(b(k)\) from which onward even the best list and endpoint choices obey the **same exact forest optimum** as over the reals. Indeed there are only finitely many nonempty closed tag walks with distinct carriers, including all endpoint and exterior choices. Each signed gain product has an odd private prime of valuation one, hence its odd part is different from one in \(\mathbb Q\). Choose \(b(k)\) greater than the valuation at two of each such difference from one. A list cycle would give an odd-unit product equal to one modulo \(2^b\), a contradiction for \(b\ge b(k)\). The forest constructions also integrate unit weights at every modulus. All copies have the same gains. This gives a test of lifting success through successive moduli with genuinely free roles.

The integer certificate enumerates all 19,900 pairs in a 200-mark rational plane example, finding 64 four-point lines and 19,516 ordinary lines. The independent Lean kernel replay checks the quadratic interpolation, integral recovery and four-word identities. A stronger obstruction covers all tag-dependent affine encoders of the words, with arbitrary output dimension. At fixed quadratic density a separate real isometry argument transfers three-role labels from a compatible tag description. [Exact enumeration](check_free_endpoints.py) · [Lean identities](SphereTransport.lean) · [Affine encoders](affine-word-labels.md) · [Four-ray transfer](four-rays-one-frame.md)

The sphere method for constructing near-quadratic families has a classical precedent. Integral two-coordinate interpolation here forces every realized four-point line to extend to the entire tag grid, and the private determinants control freely chosen roles. [Solymosi and Stojaković, *Many collinear k-tuples with no k+1 collinear points*](https://arxiv.org/abs/1107.0327)
