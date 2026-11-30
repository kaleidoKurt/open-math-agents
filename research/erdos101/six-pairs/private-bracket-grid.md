# A rational grid with an endpoint-free obstruction to scalar lifts

For every \(k\ge2\) there is a rational planar configuration of \(N=4^k\) marks with exactly \(L=k4^{k-1}\) four-point lines. All its other spanned lines are ordinary. Give each mark \(p\) any one nonzero real weight \(w_p\), and choose an affine coordinate \(x\) that separates the marks. A carrier passes if it has **some** three distinct marks \(p,q,d\) satisfying

\[
                \frac{w_q}{w_p}
                =g_d(p,q):=\frac{x_p-x_d}{x_q-x_d}.
\]

The exact maximum is \(\min\{L,N-1\}\) carriers. Both endpoints and the exterior \(d\) can be chosen independently on every line after seeing the weights. For \(k\ge4\) the exact maximum fraction is \((4/k)(1-4^{-k})\). With up to \(H\) weights per mark the exact maximum is \(\min\{L,HN-1\}\). All carriers can pass as soon as \(H=\lfloor k/4\rfloor+1\). The same finite configuration admits pointwise-injective additive labels on a choice of original triples on **all** its carriers.

The configuration itself has order \(N\log N\) four-lines. The result here supplies a finite template with an arbitrarily small passing fraction.

## Intersections of hyperplanes

In \(\mathbb P^k(\mathbb Q)\) take \(k\) families of four hyperplanes with row covectors \(h_{j,a}\), indexed by \(1\le j\le k\) and \(a\in\{0,1,2,3\}\). A word \(I=(i_1,\ldots,i_k)\) specifies the intersection of the \(k\) hyperplanes \(h_{j,i_j}\). Its homogeneous representative \(P_I\) is the vector of signed maximal minors of these rows, always ordered by family. For a fixed \(j\) and one choice \(B\) of a row from each other family, the four marks obtained by varying \(a\) lie on the line \(\bigcap_{b\in B}\ker h_b\). Call this a coordinate line.

The following incidence conditions hold on a nonempty rational Zariski open set of the row entries: all the prescribed intersections give distinct points, each coordinate line is a line, and every collinear triple is contained in a coordinate line. To check the last condition, specialize to affine axis hyperplanes \(X_j=\alpha_{j,a}\). Their grid points have these independent scalar coordinates. If two of three values in a varying coordinate agree, that equality alone precludes collinearity of the three distinct points. Otherwise each varying coordinate gives the division ratio of three distinct \(\alpha_{j,a}\)'s. A triple varying in at least two coordinates would require equality of nonconstant rational functions of two disjoint sets of independent variables. Thus no such equality holds generically. Avoiding the finitely many vanishing minors and coincidences proves the open-set assertion. Positive real or rational choices are available.

There are exactly \(k4^{k-1}\) coordinate lines. Distinct ones have at most one common mark. The incidence conditions imply that these are all the lines with at least three marks.

## The private determinants

Keep the chosen rows \(B\) in family order. For different indices \(a,d\) in the remaining family \(j\), write

\[
       \Delta_{B,a,d}=\det(h_b\ (b\in B),\,h_{j,a},\,h_{j,d}).
\]

Up to its sign, this determinant has a row index set that occurs for no other pair on any coordinate line. Its doubled family recovers \(j\), its singleton families recover \(B\), and its two other indices recover \(\{a,d\}\). There are \(6L\) such row index sets.

We can choose the rational hyperplanes so that each index set \(D\) has a distinct private prime \(\pi_D\). At this prime its determinant has valuation one and every other determinant on the list has valuation zero. Here is an explicit system of local residues.

Number all \(4k\) hyperplane rows by \(i=0,\ldots,4k-1\), and set \(s_i=2^i\). Give each \(D\) a different prime larger than \(\sum_i s_i\) and \(k+1\). For its local model put \(t_i=z+s_i\), and use the rows

\[
                    (1,t_i,\ldots,t_i^{k-1},t_i^{k+1}).
\]

For any \(k+1\) distinct row indices \(J\), their determinant in increasing order is

\[
       \prod_{i<i',\ i,i'\in J}(t_{i'}-t_i)
                   \left((k+1)z+\sum_{i\in J}s_i\right).
\]

Indeed the alternating determinant is divisible by the ordinary Vandermonde product. The quotient is symmetric of degree one, and comparison of the highest power in the last parameter gives coefficient one. The Vandermonde factor is a unit at every prime on the list. Choose \(z\) modulo \(\pi_D^2\) so that the second factor for \(J=D\) equals \(\pi_D\) modulo \(\pi_D^2\). For \(J\ne D\), the distinct binary subset sums differ by a nonzero integer of magnitude less than \(\pi_D\), so the second factor is a unit.

Apply the Chinese remainder theorem to the row entries at all the prime squares. The integer arrays with these prescribed residues form a translate of a full-rank lattice in coefficient space and are Zariski dense. For example a polynomial vanishing on a translate of \(m\mathbb Z^s\) vanishes identically by induction in its variables. Choose an array in the incidence open set above. It has all the required real incidences and all the prescribed determinant valuations.

## The gain on a coordinate line

Choose a rational chart denominator \(H\) nonzero at every \(P_I\) and a rational numerator \(Y\) for which \(x_I=Y(P_I)/H(P_I)\) separates the marks. On a fixed coordinate line, write \(P_a=P_{B,a}\). There is a nonzero \(C_B\), independent of \(a,d\), for which

\[
       Y(P_a)H(P_d)-Y(P_d)H(P_a)= C_B\Delta_{B,a,d}.
\]

With \(B\) fixed, the cofactor formula for \(P_a\) is linear in \(h_{j,a}\) and factors through covectors modulo the span of \(B\). Using \(B\) followed by the new row changes the family-order cofactor vector by the same sign for every \(a\). The quotient of the covector space by the span of \(B\) has dimension two. The two sides give alternating bilinear forms there, so they are proportional. The separating coordinate and the nonzero determinants give a nonzero proportionality constant.

The common factor cancels in the directed gain, giving the signed identity

\[
        g_d(p,q)=\frac{\Delta_{B,p,d}}{\Delta_{B,q,d}}
                            \frac{H(P_q)}{H(P_p)}.                 \tag{1}
\]

Here \(p,q,d\) in the determinant subscripts are their varying row indices. Reversing the endpoints inverts both sides. A different chart changes only the vertex factor in this identity. A generic rational affine projection from the chosen chart to the plane preserves distinctness and all noncollinear triples of the finite grid. Its first coordinate can be chosen to separate the marks. Every coordinate-line ratio is preserved by an affine projection that is nonconstant there. This yields the asserted planar configuration.

## Why every passing family is a forest

Choose one passing ordered pair and its exterior on each passing carrier. These pairs give a simple graph on the \(N\) marks, since two physical marks determine their carrier. On an oriented cycle the product of the weight ratios equals one, and the chart factors in (1) also cancel. Choose any edge of a simple cycle and take the private prime of its numerator determinant in the cycle orientation. Its denominator uses a different determinant. Every other edge comes from another carrier and therefore uses two different index sets from this pivot. The valuation of the cycle product is one, a contradiction. The graph is a forest and has at most \(N-1\) edges.

More generally, give the base marks lists of \(M\ge1\) allowed weights in total. Split each mark into one vertex for each of its weights, and draw each carrier's chosen edge between the two entries that witness it. In a cycle the weights and chart factors again telescope, while each carrier still contributes at most one edge. The same private-prime argument makes the graph a forest on \(M\) vertices. At most \(M-1\) carriers pass. In particular a budget of \(HN\) choices gives a passing fraction at most \(4H/k\).

## Attaining the forest bound

Every forest on the weight choices can be satisfied if its endpoint pairs use distinct carriers. Choose any exterior on each edge and propagate nonzero weights from a root in each component. We construct a forest on \(H\) copies of each mark using \(\min\{L,HN-1\}\) different carriers.

Use digits modulo four and temporarily index the coordinates from zero. A word of digit sum \(i\bmod4\) owns precisely its coordinate carriers with varying axis \(a\equiv i\pmod4\). Each carrier has exactly one owner, since changing its varying digit attains each possible sum once. An owner can change the sum from \(i\) to any \(j\ne i\) by adding \((j-i)e_a\) on one of its assigned axes.

If \(k<4H\), assign each carrier to a different copy of its owner. There are at most \(H\) assigned carriers at each word. Words of sum three own only \(\lfloor k/4\rfloor<H\) carriers and each has a spare copy. From every assigned copy of a word with sum different from three, draw its edge to the spare copy of the unique sum-three word on its carrier. From each assigned copy above sum three, draw its edge to any copy of the sum-zero word on its carrier. Every directed path from an assigned copy ends at an unassigned copy within two steps. Each vertex has outdegree at most one, so these edges form a forest using all \(L\) carriers.

If \(k=4H\), each word owns exactly \(H\) carriers. Assign one to each copy. An assigned copy can move along its carrier to any other physical word there and enter any of that word's copies. We show that every copy can reach one fixed copy of the zero word.

First consider moves along the axes \(0,1,2,3\). From sum zero the three walks with successive sums

\[
          (0,1,0),\qquad (0,1,2,1,0),\qquad (0,3,0)
\]

translate the starting word by \(e_0-e_1\), \(e_0-e_2\), and \(-(e_0-e_3)\), respectively. These generate all vectors supported on the first four axes with sum zero. From a word on those axes alone one can thus reach zero, first changing its sum to zero if required.

For a general word, clear each nonzero coordinate \(a\ge4\) in turn. If necessary, move on the axis in \(\{0,1,2,3\}\) corresponding to the current sum to bring the sum to \(a\bmod4\). Then move on axis \(a\) to set its digit to zero. This leaves all other coordinates beyond the first four untouched. These steps specify a path from any physical word to zero, with the copy on arrival chosen to own the next required move. If the initially prescribed copy owns a different axis, take any first move along its own carrier and follow this construction from its target. Choose the designated root copy on reaching zero. From each copy other than the root take an edge decreasing the directed distance to the root. These \(HN-1\) edges form a spanning tree with distinct carriers by ownership.

To pass from dimension \(k\ge4H\) to \(k+1\), take the preceding tree in each of the four last-coordinate slices. Join the successive slices \(0,1,2,3\) with three edges along the last coordinate, using a different fixed word in the first \(k\) coordinates for each join. The result is again a spanning tree with distinct carriers. This proves the exact maximum and the stated threshold on \(H\).

## Additive labels and check

For additive labels, use the integer digit vector \(I\in\{0,1,2,3\}^k\) of a mark. On every coordinate carrier let \(I_0,I_1,I_2\) denote the words with varying coordinate \(0,1,2\). They satisfy \(I_0+I_2=2I_1\). Use the digit vector in each input role and twice the digit vector in the output role. Each label map is injective and each equation uses an original triple, with the fourth mark still on that line. If globally disjoint roles are required, independent coloring retains a constant fraction.

The exact check constructs a rational planar instance with 16 marks. It enumerates all 8 four-lines and 72 ordinary lines, checks all 192 ordered endpoint/exterior flags against all 48 private primes, and tests the weight factor after a second projective chart change. It constructs the extremal single-weight forests in dimensions two through five and checks the two-weight construction in dimensions five and eight. It also verifies the separate modular conditions for all 7,680 determinant indices in dimension five, where 1,280 coordinate carriers share 1,024 marks. [Reproducible check](check_private_brackets.py)
