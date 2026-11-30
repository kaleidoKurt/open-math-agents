# Complete ordered four-term tables can resist every three-role group

There are four disjoint sets of $n$ names in total, with a family of $\Omega(n^2)$ four-element blocks, one for **every** pair of input names. Distinct blocks share at most one name. All four roles have injective integer labels with a four-term additive identity. The first output is strictly increasing in both inputs. The second is strictly increasing in the first input and strictly decreasing in the second. Nevertheless any group, any injective labels within its three roles, and any free choices of those roles on the blocks give $ab=c$ on at most

$$
                       O\!\left(n^{11/6}(\log n)^{1/3}\right)
$$

blocks. These tables are abstract. Real straight lines already exclude a fixed finite part of each table. The reason uses both outputs locally and requires no agreement of labels between different parts.

The order rules are stronger than the antichain conditions obeyed by interior and exterior marks in the [geometric extraction theorem](ordered-blocker-extraction.md). That theorem requires control of the number of colors. A complete input rectangle and the two indicated orders alone do not supply three-role extraction.

## A bound on patterns of multiplication in any group

Take three lists of at most $n$ names each, assigned group elements injectively within each list. The true equations have form $a_i b_j=c_k$. There is a subset of $O(n^{3/2})$ true equations whose formal group consequences include **all** of them. The same conclusion holds for a prescribed subset of the true equations if only that subset is to be generated. In particular there are at most $\exp(O(n^{3/2}\log(2n)))$ different truth patterns, uniformly over all groups and injective assignments, including groups that depend on $n$.

Treat the three named lists as disjoint formal generator lists, even when a particular assignment gives some names in different roles the same value. Represent an equation by the relator $a_i b_j c_k^{-1}$. Among the true equations in the domain being considered, choose an inclusion-minimal subset generating their normal closure in the free group. No member is a formal group consequence of the others. Conversely, the intersection of the possible relators with that normal closure gives exactly the true equations on the chosen domain: any normal consequence is valid in the original assignment.

Write $e$ for the number of equations in this minimal family and $d_i$ for its row degrees. Split the column names into two parts $J_0,J_1$. Some split separates at least half of $\sum_i\binom{d_i}{2}$ unordered pairs of entries in the same row, by averaging over independent fair colors. Join the ordered column pair $(j,k)\in J_0\times J_1$ to the ordered symbol pair $(s,t)$ whenever the selected family contains $a_i b_j=c_s$ and $a_i b_k=c_t$ in a row $i$. This is a simple bipartite graph because $b_j,c_s$ recover the row uniquely.

In the witnessing group every vertex of a component has the same quotient $g=b_j^{-1}b_k=c_s^{-1}c_t$. Each original equation occurs on at most one edge of that component. Indeed its column specifies which end it occupies. Its partner then has the unique column value $b_j g$ in the forward direction or $b_k g^{-1}$ in the backward direction. Within a row this fixes the partner equation. Thus every cycle would use pairwise disjoint pairs of original equations. After removing one edge, the path around the rest of the cycle formally equates its two quotient words. That equality and the first original equation of the removed edge imply its second original equation. This contradicts minimality, so the graph is a forest.

The two sides have at most $n^2/4$ and $n(n-1)$ vertices, respectively. Consequently $e^2/(4n)-e/4\le\frac12\sum_i\binom{d_i}{2}\le5n^2/4$ and $e=O(n^{3/2})$. Choosing this subset from at most $n^3$ possible relators proves the pattern bound. Partial injective labelings can be extended using fresh free generators. The estimate also applies when only certain named triples are eligible. [Lean verification of the group identities](GroupRectangleBasis.lean)

This also gives an explicit upper bound in the [earlier random block example](group-table-capture.md). Sample each four-subset independently with probability $a/n^2$ for a sufficiently small fixed $a>0$. For any one group pattern, at most $n^3$ four-subsets contain an accepted ordered triple, and the expected count is at most $an$. The binomial upper tail at $K n^{3/2}$ is at most $\exp(-(K/2+o(1))n^{3/2}\log n)$. The pattern bound and a large fixed $K$ make this simultaneous for all groups with probability tending to one. The total number of sampled blocks concentrates above $a n^2/30$ for large $n$. With probability at least one half the number of pairs sharing at least two marks is $O(a^2n^2)$ by Markov's inequality. Removing one block per offending pair leaves $\Omega(n^2)$ pairwise-linear blocks with at most $O(n^{3/2})$ accepted by any group, even with free roles.

## Independent integer shifts

Choose positive integers $b,t$ and put $m=bt$. The two ordered input lists have the same coordinate set

$$
                 I=2tu+i,\quad J=2tv+j,\qquad
           0\le u,v<b,\quad 0\le i,j<t .
$$

They are distinct physical roles. For each of the $b^2$ tiles $(u,v)$ choose an independent uniformly random integer $S_{uv}$ from $0$ through $t-1$. Give the cell $(I,J)$ the output names with integer coordinates

$$
                  B=I+J+S_{uv},\qquad D=I-2J-S_{uv}.
$$

Use as the fixed output name sets integer intervals containing all possible output values; $2m\le n\le16m$ suffices for the total across all four roles. Within a tile both outputs are strictly monotone in the stated senses. Across tiles a step between successive used coordinates spans at least $t+1$, absorbing any change of shift. Coordinatewise strict monotonicity follows. Two cells agreeing in both outputs must be identical: comparable cells in the ordinary order have different $B$, and cells with opposite index orders have different $D$. With equal row or column, both outputs are distinct. This proves pair uniqueness. The four injective integer labels satisfy $B+D=2I-J$.

A possible ordered triple of distinct static roles has probability precisely $1/t$ of occurring. Its three integer labels determine the fourth by the identity, and in particular they determine $I,J$ and the only possible shift in that tile. Ineligible triples have probability zero. A proposed labeling for three possibly varying roles is encoded by one group truth pattern on three copies of all $n$ physical names. It has at most $n^2$ true ordered triples, since two inputs determine at most one output. Thus the expected number $X$ of cells it can label, using any ordering and omitting any one mark, is at most $n^2/t$.

For that fixed pattern $X$ is the sum of independent tile counts, each between zero and $t^2$. Write $Y=X/t^2$. For $0\le z\le1$, $e^z\le1+(e-1)z$, so by independence

$$
         \mathbb E e^Y\le \exp((e-1)n^2/t^3),\qquad
         \Pr[X\ge4n^2/t]\le \exp(-(5-e)n^2/t^3).
$$

Take $m=t^{6}\lceil A\log(2t)\rceil^2$, with a sufficiently large fixed constant $A$, and $b=m/t$. Then $n^{1/2}/(t^3\log(2n))$ exceeds any required fixed constant for sufficiently large $A$ and $t$. A union bound over the group patterns shows that some choice of shifts has $X<4n^2/t$ for **all** groups and labels. Along this sequence $n^2/t=O(n^{11/6}(\log n)^{1/3})$. Every tile individually admits integer product-table labels after interpreting addition as the group operation. The obstruction concerns their alignment across the full table.

## A finite obstruction using actual straight lines

Even one full tile of side $t\ge19$ cannot occur in a cap-four real configuration. Use fine row and column indices within that tile. The constants contributed by its coarse coordinates and its shift do not affect equalities of names. Rows $0,\ldots,9$ and columns $0,\ldots,9$ give the complete addition table for the $B$ output. The ten-by-ten cubic seed puts its ten rows, ten columns and output indices $1,\ldots,17$ on one absolutely irreducible cubic. Now use the even rows $0,2,\ldots,18$ and the **same columns in reverse order**. In these indices $i-2j=2(i/2+(9-j))-18$, giving another full addition table for $D$. Its cubic contains all ten identical column marks and hence is the first cubic, by Bézout. In cell $(2,1)$ the two sum indices are $3$ and $9$, both captured. This carrier has its two endpoint marks and both its output marks on the same irreducible cubic, which is impossible. [Cubic seed, including the exact captured index range](group-table-capture.md)

For any cap-four real placement of these names, even the fraction of cells it can realize tends to zero as $t\to\infty$. Inside one tile the two inputs and both output sets use fewer than $7t$ names. Its realized cells already have three injective integer labels from $I+J=B-S_{uv}$. The group-cubic and exterior-fourth bounds give $o(t^2)$ realized cells uniformly in the tile and the placement. Summing yields $o(m^2)$ in the whole table. [Exterior-fourth estimate](fourth-on-cubic.md)

More generally, it is enough to force one sufficiently large ordered index window having two local arithmetic rules. Suppose on at least $\delta L^2$ cells of $[L]^2$, two further marks have injective integer labels $p i+q j+e$ and $r i+s j+f$, respectively. Here $p,q,r,s$ are nonzero integers of bounded absolute value, and the two errors belong to fixed-size menus on the window. The numerical menus and point labels need not be shared outside it. Use disjoint physical roles. Some choice of the pair of errors retains a positive quadratic number of cells. By finite multidimensional Szemerédi it contains a translated common dilate of a full square of any required fixed side length once $L$ is large enough. In that square take a common column stride $P=\mathrm{lcm}(|p|,|r|)$. Two ten-by-ten tables share those ten columns and one row; use signed row strides $qP/p$ and $sP/r$ from that row, placing it far enough from the boundary. The two output indices on either table become a constant plus a nonzero multiple of the sum of its row and column indices. At first row and second column the sum index is one on both tables. The same two-cubic contradiction follows. Bounded output multiplicities can also be thinned to one by independently selecting one physical representative per value in each role before selecting the errors. [Multidimensional Szemerédi theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v166-n3-p07.pdf)

This leaves a local geometric question for Erdős 101. Do fixed positive density and the exact straight-line intersections force even one such pair of compatible cubic seeds, possibly with local labels that vary elsewhere? Common order alone allows the abstract examples above. [Exact checks of the shifts, rectangle implications and cubic indices](check_monotone_tables.py)
