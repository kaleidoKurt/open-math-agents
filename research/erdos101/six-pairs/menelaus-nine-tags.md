# Near-quadratic four-line sets without balanced mixed triangles

There are finite rational plane sets \(S\), with at most four marks on a line and \(n=|S|\) tending to infinity, with the following properties.

* The number of four-point lines is \(n^{2-o(1)}\), and its fraction of \(n^2\) tends to zero.
* On **every** subfamily of actual four-point lines, designate any one of the four marks on each line as its exterior mark. Join each pair of the other three marks. No triangle using three different supporting lines has gain one.
* One fixed choice of exterior marks gives \(n^{3-o(1)}\) noncollinear triangles in this graph. On a specified family of \(3E=n^{2-o(1)}\) four-lines the maximum fraction simultaneously consistent with one scalar weight per mark is exactly \(2/3\). A different choice of exterior marks makes all \(3E\) lines consistent.

Here “exterior” denotes the mark used as a direction. It can lie between two others. The \(2/3\) concerns the specified family. The absence of balanced mixed triangles holds for the entire point set and every exterior assignment. The construction uses two concentric spheres in higher dimension, as in the near-quadratic lower-bound method of Solymosi and Stojaković. [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327)

## Gains and the geometric test

Choose a linear coordinate \(x\) separating the finite physical marks. With exterior \(d\) on the supporting line of an oriented internal pair \(p,q\), write

\[
        g_d(p,q)=\frac{x_p-x_d}{x_q-x_d}.
\]

This is the same ratio in any nonconstant affine coordinate on the supporting line. A nonzero weighting \(w:S\to\mathbb R^\times\) satisfies a four-line if \(w_p(x_p-x_d)\) is constant across its three internal marks, equivalently \(w_q/w_p=g_d(p,q)\) on its three oriented pairs. Any cycle of satisfied pairs has product one. These are precisely the weights that make the three rescaled homogeneous vectors affinely collinear with direction \([\hat d]\). Indeed, in the two-dimensional linear span of the carrier a linear functional vanishing at \(\hat d\) takes values proportional to \(x_p-x_d\) on the affine representatives \(\hat p=(p,1)\). [Direction criterion](direction-triangles.md)

For a noncollinear triangle \(p,q,r\) let \(d_{pq},d_{qr},d_{rp}\) be the three exterior side marks. Their distinctness follows since two supporting lines share just their triangle corner and this corner is internal on both. Their collinearity is equivalent to

\[
          g_{d_{pq}}(p,q)g_{d_{qr}}(q,r)g_{d_{rp}}(r,p)=1 .
\]

This is signed Menelaus. In the projective frame given by the three vertices the exterior side points are proportional to \((1,-g_{d_{pq}}(p,q),0)\), \((0,1,-g_{d_{qr}}(q,r))\), and \((-g_{d_{rp}}(r,p),0,1)\). Their determinant is one minus the displayed product. Thus balance is invariant under a change of projective chart.

## The point set

Let \(M\ge2\) be even. Use the alphabet \(\{0,\ldots,M-1\}\) and a word length \(D\) divisible by \(M^3\). For the asymptotic construction take \(D=M^4\). A uniform word \(u\) has \(D/M\) occurrences of every symbol. An eligible ordered pair \((u,v)\) has \(D/M^2\) occurrences of every ordered symbol pair in corresponding positions. Its two words are uniform. A uniform triple has \(D/M^3\) occurrences of every ordered symbol triple. Each of its three pairs is eligible.

Take \(A,B,C\) to be the three coordinate unit vectors of \(\mathbb R^3\). They are noncollinear in the affine plane where the sum of coordinates is one. On each oriented side \(I\to J\) of \(A\to B\to C\to A\), add the two auxiliary tags \(2I-J,2J-I\). The resulting nine tags lie on the three side lines, with four tags in four-term arithmetic progression on each. Any other line meets their union in at most three points.

Above each base tag \(I\) put every \((I,u)\) with \(u\) uniform. Above \(2I-J\) put the distinct points

\[
                    (2I-J,\,2u-v),\qquad (u,v)\text{ eligible},
\]

and use the interchanged formula at \(2J-I\). Write \(R=\|u\|^2\) and \(J_0=u\cdot v\) for an eligible pair. Both numbers are fixed by the prescribed histograms. Each base mark has squared norm \(1+R\) and each auxiliary mark has squared norm \(5+5R-4J_0\). These radii differ since \(R-J_0=\|u-v\|^2/2>0\). In particular each individual tag fiber meets any affine line in at most two points.

For each eligible pair on side \(I\to J\), the four original marks over \(2I-J,I,J,2J-I\) lie successively on one four-term arithmetic progression. Its marks over \(I,J\) determine the pair and the line. Call these the designated carriers. More generally, any four-line in the full high-dimensional set projects in the tag coordinates to one of the three side lines and meets every tag of that side exactly once. A line in a single fiber has at most two marks. Every other line projects injectively onto its image, so four marks require four distinct collinear tags.

A generic rational affine projection to \(\mathbb R^2\) preserves all distinct points and all noncollinear triples of this finite set. The exceptional maps lie in a finite union of proper polynomial zero sets. For each noncollinear triple some linear map is injective on the span of its two edge vectors, so its determinant condition is proper. The planar image has the same four-lines and the same affine ratios on each carrier. In the proofs below it is therefore legitimate to read the original tags even after projection.

## Every mixed triangle is unbalanced

Assign one exterior mark on every chosen carrier. A triangle using three different carriers is noncollinear, since the line through any two corners is unique. Classify its three carriers by their tag side lines.

**Exactly two side types.** The carrier of the singleton type would meet the other two at distinct corners over the same intersection tag of the two template sides. A carrier meets a tag only once.

**Three side types.** The three corners have tags \(A,B,C\). The exterior on each side must be one of its two auxiliary marks. In the affine parameter with oriented base tags at \(0,1\), the exterior is at \(-1\) or \(2\). The directed gain is \(1/2\) or \(2\). Around \(A\to B\to C\to A\), three such factors give an odd power of two.

**One side type.** Each pair of corners lies on a carrier projecting injectively to this side. The three corner tags \(a,b,c\) are therefore distinct among the four arithmetic-progression positions. Let \(u\) denote the unused position. On side \(ab\) the exterior tag is \(c\) or \(u\), and the other two sides have the cyclic choices.

* If at least two exteriors have tag \(u\), these are distinct physical marks by the side-intersection observation above. Their line is contained in the \(u\)-fiber before projection. If the third exterior has another tag, it is off that line. If all have tag \(u\), that fiber has at most two marks on the line. The planar projection preserves this noncollinearity in both cases. In particular choosing \(u\) three times gives a formal tag product of one, but the required physical triangle cannot occur.
* If no exterior uses \(u\), the gain product is

\[
   \frac{a-c}{b-c}\frac{b-a}{c-a}\frac{c-b}{a-b}=-1.
\]

* If exactly one exterior uses \(u\), replacing the corresponding factor above multiplies the product by a cross-ratio of the four distinct tag positions. The full reordered list for \((-1,0,1,2)\) is \(4/3,3/4,4,1/4,-3,-1/3\). No replacement changes the product to one.

This proves the assertion for all actual carriers, all deletions, and all choices of the exterior marks.

## Counts and maximum consistency

The number of designated pairs per side and the number of uniform base triangles are respectively

\[
 E=\frac{D!}{((D/M^2)!)^{M^2}},\qquad
 T=\frac{D!}{((D/M^3)!)^{M^3}}.
\]

Place the exterior at \(2I-J\) on all carriers of the oriented type \(I\to J\). Every uniform base triple now supplies a noncollinear graph triangle with vertices over \(A,B,C\). Each edge belongs to exactly one original four-line. Each designated carrier appears in exactly

\[
 k=\left(\frac{(D/M^2)!}{((D/M^3)!)^M}\right)^{M^2}=T/E
\]

of these triangles. Indeed in the positions of each base symbol pair one can distribute the \(M\) symbols of the third word with equal counts, independently across the \(M^2\) classes. This holds for each of the three sides.

Each of the \(T\) triangles is unbalanced, so any weighting must miss at least one of its carriers. Double counting gives at least \(T/k=E\) missed carriers out of \(3E\). This bound is attained. Give the base fibers at \(A,B,C\) constant weights \(1,1/2,1/4\), respectively. On \(A\to B\) and \(B\to C\), give the internal auxiliary at position \(2\) one third the weight at the tail. The three products of weight times distance from \(-1\) are then equal. These two complete side types give \(2E\) satisfied lines. All weights at unused marks can be any nonzero values.

If each oriented carrier instead uses its base mark at the tail as exterior, all \(3E\) are simultaneously satisfied. Use weight one on all base marks. The two auxiliaries at positions \(-1,2\) receive weights \(-1,1/2\), respectively, and the remaining base mark is at position one. Each auxiliary tag belongs to just one side. The same choice works on every additional four-line of those types.

## Size and density

All word coordinates of auxiliary marks have fewer than \(3M\) possibilities, so \(n\le 9(3M)^D\). Stirling's formula gives \(\log E=2D\log M+O(M^2\log(D+1))\) and \(\log T=3D\log M+O(M^3\log(D+1))\). At \(D=M^4\) these estimates give \(E=n^{2-o(1)}\) and \(T=n^{3-o(1)}\).

For the upper density bound, consider the digit distribution of \(2U-V\) for independent uniform symbols \(U,V\). A fixed digit has at most \(M/2\) preimages when \(M\) is even, since \(V=2U-\text{digit}\) ranges over an interval of length \(M\). Thus its largest atom is at most \(1/(2M)\), and its entropy is at least \(\log(2M)\). Each sequence with the resulting digit histogram occurs in the auxiliary fiber. Within the positions of each digit, assign each of its pair preimages precisely \(D/M^2\) times. The resulting two underlying words form an eligible pair and recover the sequence. The multinomial formula and Stirling's bounds now give

\[
                       n\ge (2M)^D\exp(-O(M\log(D+1))).
\]

Even the full set of physical four-lines contains at most \(3M^{2D}\) lines, since every such line is determined by one pair of base marks over a template side. Consequently their density tends to zero. The example settles the behavior at the exponent \(2-o(1)\). Whether fixed positive density permits a linear-size pool of lifts remains open.

For \(M=2,D=8\), the exact check finds 15,330 marks, 7,560 four-lines, and 40,320 uniform base triangles. A fixed exterior choice admits exactly 5,040 satisfied carriers. The check enumerates the tag cases and the binary pairs, verifies the fixed fiber norms and uniform triangle multiplicity, and checks an attaining weighting. [Exact check](check_nine_tags.py)
