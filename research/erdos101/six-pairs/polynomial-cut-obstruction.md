# What a sublinear number of common cuts can miss

Fix $0<\eta<1$. There are constants $\delta_\eta,\kappa_\eta>0$ and arbitrarily large finite **abstract** families of at least $\delta_\eta n^2$ four-element blocks on $n$ rational planar marks in four ordered slabs with the following properties.

* Two blocks share at most one mark. Four injective integer role labels satisfy $a+b=c+d$ on every block, with the two outer slabs on one side of the equation. In every group, any choice of three injective role labels gives a product $ab=c$ on only $o(n^2)$ blocks. The selected positions and their order can vary by block.
* The physical marks have no three collinear. For every fixed $D$, a nonzero plane curve of degree at most $D$ contains fewer than $\binom{D+2}{2}$ physical marks for all sufficiently large sizes.
* Choose any list of at most $n^{1-\eta}$ nonzero real polynomials in two variables, each of degree at most $n^{\kappa_\eta}$. After dropping $o(n^2)$ blocks, **all** their sign tests on all the participating marks agree with evaluations at specified reference points. The four reference points of each remaining block are distinct and exactly collinear in the required order. The estimate is uniform in the list, even if chosen after inspecting the entire placement and block family.

Multiple physical marks have the same reference point. The reference configuration has long additional lines. This comparison is a statement about sign tests. The designated blocks at the physical marks are virtual. In particular it leaves the real-incidence hypothesis of Erdős 101 essential. For actual four-point lines a common bisector forces a definite pair covariance, and cuts built around individual marked pencils can reject most recombinations of three adjacent edges. [Geometric cut and localization proofs](ordered-carrier-cuts.md)

## Generic projections of boxes

Let $U\subseteq [s]^h$ with $[s]=\{1,\ldots,s\}$. For any fixed integer $D\ge1$, a generic rational linear projection of $U$ into the plane has at most

$$
                           hsD+D^h
$$

points on any nonzero curve of degree at most $D$. The projection can be chosen in any prescribed nonempty real open set of projection maps.

For every subset $T$ of $U$, the condition that its projected points lie on at least one such curve is closed algebraically in the coefficients of the projection. It says the matrix of evaluations of the $\binom{D+2}{2}$ monomials has deficient column rank. Choose the projection outside the finitely many proper exceptional sets, and also separating all points. If $T$ is contained in a curve after that choice, its rank must be deficient for **every** projection.

Choose a single linear form $\ell$ separating $U$. For each $i$ use the projection $(z_i,\ell)$ on $T$. Some nonzero polynomial $P_i(X,Y)$ of degree at most $D$ vanishes on the image. On all but at most $D$ vertical fibers it has at most $D$ distinct zeros. Indeed each exceptional value $t$ makes $X-t$ a polynomial factor. Since $\ell$ separates the points, at most $sD$ marks of $T$ have a nonexceptional $i$-th coordinate. Summing over the $h$ coordinates costs at most $hsD$. The remaining marks belong to a box with at most $D$ choices in each coordinate. This proves the bound, uniformly over the coefficients of the curve. Density of rational points supplies the projection. For $D=1$ a direct grid bound of $s$ also follows by preserving noncollinear triples.

## Straight reference carriers and integer labels

Put $h=\lceil3/\eta\rceil$. Use the four source layers $(i,z)$, $0\le i\le3$, $z\in[4m]^h$. For $p,v\in[m]^h$ designate the reference carrier with points

$$
                        (i,p+iv),\qquad i=0,1,2,3 .
$$

There are $m^{2h}$ distinct carriers. Each meets each layer only once. A fixed reference center belongs to at most $m^h$ designated carriers, by choosing $v$. A pair of centers determines at most one. The grid has many other incidences inside layers.

Set $D_m=\lfloor m^{\eta/2}\rfloor$. Take a generic rational projection to the plane that preserves all noncollinear triples, keeps distinct centers separate, and places the four layers in the four disjoint slabs in order. To see the last clause, first use the layer coordinate as the horizontal projection, then perturb both rows in a small open neighborhood. Require also the preceding box projection bound at degree $D_m$ on every layer. The restriction to $z$ is a generic linear map followed by a translation, so all these choices hold simultaneously. Every designated carrier remains a line with exactly its four reference centers. The number of centers on the zero set of any nonzero polynomial of degree at most $D_m$ is at most

$$
                         H_m=4\bigl(4hmD_m+D_m^h\bigr).
$$

There are pairwise disjoint open disks of a common positive radius about the centers, each in its own slab, such that **every** nonzero polynomial of degree at most $D_m$ has its zero set meet at most $H_m$ disks. Otherwise take radii tending to zero and normalize each witnessing polynomial to have coefficient vector of Euclidean norm one in the monomial basis. A subsequence has the same $H_m+1$ centers and a convergent coefficient vector of norm one. Evaluating at the convergent zeros gives a nonzero polynomial vanishing on all those centers, a contradiction. If $H_m$ exceeds the number of disks the assertion is immediate.

Use the abstract four-partite example with $b$ marks per role, quadratically many blocks and integer labels satisfying its four-term law, in which every three-role group labeling works on only $o(b^2)$ blocks. Take $b\to\infty$ with $b\asymp\log m$; choosing a subsequence of $m$ suffices. Above each layer-$i$ center put $b$ physical marks, one for each name of the corresponding role of this example. Use the first two summand roles at layers zero and three and the other two at layers one and two. On every designated reference carrier use the same abstract family on its four fibers. The placements of the $b$ physical marks in each disk can be rational and generic. For every degree $d$ with $\binom{d+2}{2}\le n$, require independence of the evaluations on every $\binom{d+2}{2}$ marks. These are finitely many nonzero determinant tests, simultaneously achievable in the product of the open disks. For each one, independent polynomials admit an invertible evaluation matrix on freely chosen points, by choosing them successively. This gives the stated curve bound, including the absence of collinear triples. [Four-term abstract example and group bound](dense-four-integer-labels.md)

The number of physical marks is $n=4(4m)^h b$. Blocks over one reference carrier are linear by construction. Two different carriers share at most one center, where a block uses just one mark. The total number of blocks, $m^{2h}\Omega(b^2)$, is at least $\delta_\eta n^2$ for a fixed positive constant. The largest single-role marginal atom under uniform block sampling is $O_\eta(1/n)$: each of at most $m^h$ carriers at a center uses a given physical point at most $b$ times by pair uniqueness. Integer-vector labels consisting of the center word $z$ and the original integer label are injective within each role. They satisfy the four-term law on every block since $p+(p+3v)=(p+v)+(p+2v)$. One generic integer linear functional preserves the four injections on the finite sets. Any proposed three-role group labeling restricts to a proposed labeling on each reference carrier's copy, where at most $o(b^2)$ blocks qualify uniformly over labels and free role choices. Summing gives the assertion.

## Uniform number of blocks missed by the tests

Take $\kappa_\eta=\eta/(4h)$. For large $m$, $n^{\kappa_\eta}\le D_m$. For any given polynomial, at most $H_m m^h$ reference carriers have even one disk meeting its zero set. Each carrier supports the same number of blocks. For a list of $r\le n^{1-\eta}$ polynomials the discarded fraction of all blocks therefore satisfies

$$
       \frac{rH_m}{m^h}
       =O_\eta\!\left((\log m)^{1-\eta}
                     \left(m^{1+\eta/2-h\eta}+m^{-h\eta/2}\right)\right)
         \longrightarrow 0 .
$$

On a remaining carrier the sign of every tested polynomial is constant on each of its four disks, hence agrees at each physical mark and its center. Any test that is a Boolean combination of these signs transfers at the same time. In particular, the four signs occur with at most one switch in the reference order for every tested straight cut. This result allows a growing polynomial degree as well as a growing number of cuts. The stipulated straight incidences at the physical marks remain the missing information.
