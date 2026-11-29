# A forbidden five-by-five table of four-point lines

Take pairwise distinct real projective points \(A_i,B_j\) for \(0\le i,j\le4\), and \(C_s,D_t\) for \(0\le s,t\le8\). Suppose at most four of all the labeled points lie on a line. It is impossible for

\[
 A_i,\ B_j,\ C_{i+j},\ D_{i-j+4}
\]

to lie on a line for all 25 pairs \((i,j)\). The same proof works over any field, after passage to its algebraic closure. Each pair would give a different carrier, since the union of two different four-label sets has at least five elements.

## Cubic propagation

Nine prescribed points lie on some nonzero homogeneous cubic, by the ten coefficients of a ternary cubic. Use as anchors \(A_0,A_1,A_2,A_3,B_0,B_1,B_2,C_1,C_2\). For any three-element subset \(I\) of \(\{0,1,2,3,4\}\) and integer \(d\) with \(I+d\) in the same range, form the nine points

\[
 A_I,\quad B_{I+d},\quad \{C_{i+i'+d}: i,i'\in I,\ i<i'\}.
\]

The two cyclic permutations without fixed points on \(I\) each define three carriers \((i,\sigma(i)+d)\). Within either triple each of the nine labels occurs once. The nine intersections between the two triples are precisely these labels. Different labels give distinct intersections and the cap prevents coincident carriers. A cubic through eight labels therefore contains the ninth.

Here is the elementary nine-point argument. Call the first three lines rows and let \(G\) be the product of the three column equations. On each of the two fully known rows, the restricted cubic is proportional to \(G\), since they vanish at the same three distinct points. The two proportionality constants agree at the intersection of the two rows, where \(G\) is nonzero. Subtracting this multiple of \(G\) leaves a cubic divisible by those two row equations. Its remaining linear factor vanishes at two points of the third row. It vanishes on the entire row, which gives the ninth point.

Repeating this finite rule from the nine anchors gives all five \(A\)'s, all five \(B\)'s and \(C_1,\ldots,C_7\). The independent finite certificate accompanying this note verifies the index sets. Exactly 23 of the 25 carrier lines use one of these seven \(C\)'s.

The cubic is absolutely irreducible. Otherwise write it as a line times a quadratic over the algebraic closure. At most four labeled points lie on the line factor. A nonreal line containing two real points would be their real line. Each label occurs on at most five of the 23 carriers, so at most 20 carriers use one of these four points among their three known cubic marks. Each remaining carrier has three marks on the quadratic, so must be one of its at most two line components. This would give at most 22 carriers.

Now reverse the order of the \(B\)'s. With \(j'=4-j\), the fourth label has index \(i+j'\). The same construction gives a second cubic through all ten \(A,B\) points and \(D_1,\ldots,D_7\). Bézout's theorem and irreducibility make the cubics identical. At \(i=j=2\), that cubic contains all four points on the carrier. A line meeting an irreducible cubic in four distinct points is impossible.

## A density consequence and its limit

Let the indices now run over \(0,\ldots,m-1\), with sums and shifted differences between \(0\) and \(2m-2\). The proportion of pairs satisfying this four-point collinearity rule tends uniformly to zero as \(m\) tends to infinity. A fixed positive density of pairs would contain a translate of a positive integer dilation of the five-by-five square by the multidimensional Szemerédi theorem. Restriction to that square recovers the forbidden table. Unrestricted real four-point lines have no prescribed integer labels with these sum and difference relations. Proving that a dense unrestricted configuration yields such structure requires another theorem. [Furstenberg and Katznelson](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf)

Pair uniqueness and density alone cannot force this particular table. In a random four-uniform hypergraph on \(n\) vertices with edge probability \(c/n^2\), there are \(\Theta(cn^2)\) expected edges. The expected number of distinct edge pairs sharing two or more vertices is \(O(c^2 n^2)\). The expected number of labeled copies of the 28-vertex, 25-edge table is at most \(n^{28}(c/n^2)^{25}\). For fixed sufficiently small \(c>0\), removing one edge from each collision and each table copy leaves some linear hypergraph with positively many edges on the quadratic scale and no table.

In a real projective *pseudoline* arrangement the full grid can occur. In an affine chart take the \(m\) vertical and \(m\) horizontal lattice lines, as well as the \(2m-1\) diagonals of each slope through their intersections. Every one of the \(m^2\) lattice sites is a four-way crossing. Near each of the four direction points at infinity, replace the parallel-class crossing by a wiring diagram that reverses the order of the strands using simple crossings. All pairs of strands in that bundle still cross once. Different bundles meet only at their original finite intersections. The \(6m-2\) resulting pseudolines have \(m^2\) four-way crossings and no five-way crossing. Local rerouting of parallel bundles is also used in the pseudoline-arrangement literature. The five-by-five certificate above detects a projective incidence constraint that such rerouting can violate. [Dumitrescu and Mandal](https://arxiv.org/abs/1809.03619)
