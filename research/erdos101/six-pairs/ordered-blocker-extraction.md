# Dropping a fourth point by counting the marks on crossing segments

Consider $s$ input marks $a_1,\ldots,a_s$ and $t$ input marks $c_1,\ldots,c_t$ in separated vertical slabs, with $s,t\ge2$. Each of $M$ selected pairs $(i,j)$ has a four-point line with one further mark $b$ strictly between $a_i,c_j$ and a distinct further mark $d$ outside the closed segment. Use disjoint physical roles and assume the ambient cap of four. Suppose segments with distinct endpoints cross in their interiors exactly when the two input indices are oppositely ordered.

This last condition holds for mutually avoiding separated input sets. This means each line through two marks of either input set has all marks of the other in the same strict half-plane. Viewed from any $a$, the order of the slopes to the $c$'s is independent of $a$, since crossing a line through two $c$'s is the only way to reverse their order. Use increasing slope for the $c$ order. Viewed from any $c$, use decreasing slope to order the $a$'s. All $a$'s are on the left. For two segments, the orientation tests against their supporting lines now give a strict crossing precisely for opposite index orders. The assertion below only needs this crossing test on the segments under consideration.

Here is a condition under which three injective integer labels work on a fixed positive fraction of the original lines. Use the ordinary product order of the $s$-by-$t$ index array for the middle mark $b$. For the exterior mark $d$, reverse the column order. In either order let $q$ be the largest number of **unselected** cells on a chain. A chain consists of distinct cells with both indices nondecreasing in that order; the empty collection has height zero. Let $v$ be the number of different physical marks used in that output role, and put

$$
                  H=s+t-1,\qquad k=v+q-H.
$$

The integer $k$ is always nonnegative. For the chosen role there are labels in $(\mathbb Z,+)$, injective within each of the three roles, on at least

$$
                 \frac{M^2}{\min(s,t)\,[H+k(s+t-3)]}                 \tag{1}
$$

of the actual four-point lines. One may take the stronger of the two bounds, computed separately from the two roles. The input labels for the middle role are $i,j$; those for the exterior role can be taken to be $i,-j$. Only the output label needs to be selected. In particular, if $M\ge\alpha st$ and $k\le K$ in either order, the fraction of selected lines retained is at least $\alpha/(2(K+1))$. If the original family also has $M\ge\delta n^2$, this gives the fixed positive quadratic count required for the [three-label cubic proof](group-table-capture.md). The fourth-mark estimate on that cubic then excludes such a family at large $n$. [Fourth marks on the cubic carriers](fourth-on-cubic.md)

## The two choices of output

Two different segments having the same interior mark meet in their interiors, so their cells are incomparable in the ordinary coordinate order. Two different segments having the same exterior mark cannot cross in their interiors, since their supporting lines already intersect outside. Their cells are therefore incomparable in the reversed-column order. In either case cells sharing a row or column must have different marks in the output role; a fixed pair of physical marks determines its only carrier. Thus every output color is an antichain, a set with no two comparable cells. This part uses the actual position of the fourth point and allows the exterior side to vary with the carrier.

Fill each vacant cell with a fresh color equal to the maximum length of a chain of vacancies ending there. The colors for this filling are disjoint from all physical colors. Strictly comparable vacant cells have different colors, so the resulting complete array has at most $v+q$ colors, each an antichain. Every monotone lattice path from $(1,1)$ to $(s,t)$ takes unit horizontal and vertical steps and visits exactly $H$ cells of distinct colors. This proves $k\ge0$.

## Consecutive cells of equal rank

Call a unit square based at $(i,j)$ bad when its two intermediate cells $(i+1,j)$ and $(i,j+1)$ have different colors. Fix one diagonal of square bases with $i-j$ constant. Choose a maximal monotone path that visits the lower and upper corners of every square on this diagonal, using the same choice of intermediate turn on each. Consecutive squares may share a corner. Swapping the turn on a single square still gives a maximal path. Its alternative intermediate cell is comparable with every cell of the original path other than the replaced cell. Hence on a bad square its color is absent from the original path. All alternative intermediate cells on this diagonal are comparable with each other, so their colors are distinct. At most $k$ squares on this diagonal are bad.

There are $s+t-3$ diagonals of square bases. For each rank $r=i+j$, list the cells of that rank in increasing row order. Consecutive cells differ in color exactly at a bad square. Across all ranks the number of monochromatic consecutive runs is at most $H+k(s+t-3)$. The number of distinct (physical output color, rank) pairs used on the original cells is at most this run count, including when a color repeats in separated runs or there are holes.

For each physical color and rank let $w$ count their occupied cells. Regard the nonzero counts as edges in a bipartite graph with those two vertex classes. The sum of incident weights at every vertex is at most $m=\min(s,t)$: a color is an antichain and a rank has at most $m$ cells. There is a matching of total weight at least $\sum w^2/m$. Indeed replace an edge by $w$ parallel copies. Pad the two vertex sets to equal sizes and join unused degree slots to make the multigraph $m$-regular. Hall's theorem gives a perfect matching; removing one repeatedly partitions all copies into $m$ matchings. A given color-rank pair appears in exactly $w$ of them. Averaging its original weight over these matchings gives $w^2/m$. By Cauchy–Schwarz and the run count, the total is bounded below by (1).

Assign each selected color its matched rank as the integer output label. The matching gives both uniqueness for each physical mark and injectivity across the selected marks. For the exterior orientation, rank $i+(t+1-j)$ differs from $i-j$ by one fixed constant, which can be subtracted from all selected output labels. This proves the three-role identity with the stated inputs.

In a complete rectangle every output role has at least $s+t-1$ different marks under the crossing hypothesis. At equality every rank is monochromatic by the turn swap, and different ranks have different colors because a maximal path visits them all. All $st$ original lines then carry three consistent labels. With bounded surplus, (1) allows the families in consecutive ranks to vary and permits missing cells with the specified chain bound.

## An incidence test with arbitrary input orders

Fix any two input orders and either output role, without any crossing assumption. For each used physical output $b$, let $\ell_b$ be the maximum length of a chain consisting of its occupied cells alone. The proof of (1) works with

$$
                         k=\sum_b\ell_b+q-H .
$$

Temporarily split each physical color by the longest same-color chain ending at a cell. Its $\ell_b$ shades are antichains. Use the same vacancy colors and run the square argument. Merge the shades of each real mark before building the matching. This can only decrease the number of (color, rank) pairs. The total weight of a physical color is still at most $\min(s,t)$ because no two of its cells share an input row or column. Thus the matched labels are injective on the actual marks. The orders and output role may be chosen from the data.

One geometric situation with $\ell_b=1$ is that the selected middle marks lie in one open cell of the arrangement of lines through pairs of $A$ marks and lines through pairs of $C$ marks. Seen from these middle marks, the two radial orders within $A$ and within $C$ are then fixed. Each input class lies entirely to one side horizontally, so the order of the slopes is linear. At each middle mark the two slopes of a matched pair agree. Taking opposite slope orders on the two inputs gives an antichain at every such mark. This condition places no requirement on either input set lying on an oval or on a single curve.

The dependence on $k$ has the correct order for the prescribed input indices. On a complete $m$-by-$m$ array with $1\le i,j\le m$, color $(i,j)$ by $i+j+\lfloor(k+1)(i-1)/m\rfloor$ for $0\le k<m$. The colors strictly increase on comparable cells and their range has $2m-1+k$ values. Every fixed color and rank agree on at most $\lceil m/(k+1)\rceil$ cells, since the floor value fixes a row interval of at most that length. An injective matching to the usual ranks retains at most $(2m-1)\lceil m/(k+1)\rceil$ cells. This abstract coloring has different additive input labels on every cell, obtained by adding the floor term to the row label. Thus the example tests the use of the original indices in (1).

## An output lower bound without consistent crossing orders

Suppose every pair of two endpoint classes in separated slabs is present and the middle marks lie between them. The middle output still needs at least $s+t-1$ distinct marks, even without the crossing-order hypothesis. Choose a noncrossing bichromatic spanning tree on the $s+t$ endpoints, using edges only between the two classes. Such a tree exists for point sets in general position. Here no mixed triple of endpoints can be collinear, since every mixed pair's line already uses both output roles. Perturb the endpoints into general position, preserving the signs of all mixed triple determinants. Crossings of nonincident bichromatic edges are decided by these signs. Thus the resulting tree gives the same noncrossing edge set for the original points. Its $s+t-1$ open segments are disjoint, so they require that many different middle marks. [Akitaya, Biniaz, Demaine, Kleist and Tóth, Lemma 2](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2024.4)

The same bound applies separately to the exterior output. Send a vertical line in the gap between the two input slabs to the line at infinity, choosing it to avoid every mark. Its intersection with each complete carrier is in the old open segment between the two inputs. In the new affine chart the finite input segment is the other projective arc between them, so it contains the exterior mark. The same tree argument applies. A spanning-tree bound alone does not give the turn exchanges used to construct the integer labels.

For a finite real example take $i=0,1$ and $j=0,1,2$. Use points $(0,6i)$ and $(3,3j)$ as inputs. Their joining line contains the middle mark $(2,2(i+j))$ and exterior mark $(6,6(j-i))$. The entire 13-point set has exactly eight four-point lines and no five collinear. All six joining lines have both integer labelings. The checker also exhausts 877 partial two-by-three arrays with arbitrary physical colors, and 2,444 partial three-by-three arrays with antichain colors. It checks the matching estimate on the tables satisfying within-row and within-column uniqueness. Lean verifies the distinct-color budget on alternative turns, elongation of a vacant chain, and subtraction of the constant in the exterior labels. [Finite verification](check_blocker_extraction.py) · [Lean lemmas](BlockerRanks.lean)

For general fixed-density families, the exact missing assertion in this approach is that some quadratic subfamily admits input orders with bounded effective $k$ in at least one output role, or that the labels from smaller rectangles can be made consistent without losing density.
