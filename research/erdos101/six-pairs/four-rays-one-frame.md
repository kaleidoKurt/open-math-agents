# When four real directions force three consistent labels at fixed density

Let \(S\) have \(n\) points. A family of four-point lines in a real plane set with no five collinear is one instance of the following hypothesis: each selected block has four different points and two different blocks share at most one point. Attach to each point one ray \([z_p]\) in a real Euclidean two-dimensional vector space and one ray \([w_p]\) in a real inner product space of any dimension. Here a ray is an unoriented projective point. Choose arbitrary unit representatives.

Call a block compatible if its four source rays are distinct and all six **absolute** inner products agree between the source and target. If at least \(\delta n^2\) blocks are compatible, one real linear isometric embedding \(F\) of the same two-dimensional source satisfies

\[
                         [w_p]=[Fz_p]
\]

at all four points on at least \(c(\delta)n^2\) original blocks. No orientation, local map or bound on the target dimension is assumed. A marked row chosen beforehand on every block is retained in these blocks. The local four-direction step is specific to positive definite real geometry.

## Why the fourth direction matters

Order the four distinct source rays around the real projective line, a circle of circumference \(\pi\) in angular units. The two arcs spanning opposite consecutive triples have lengths summing to \(\pi\). Applying this observation to both opposite pairs gives two different consecutive triples, each contained in a closed arc of length at most \(\pi/2\). Each triple has unit representatives whose three mutual inner products are nonnegative.

For three such source vectors with pairwise products \(a,b,c\), the determinant of their Gram matrix is \(1-a^2-b^2-c^2+2abc=0\). The target Gram determinant has the same expression with the last term either \(+2abc\) or \(-2abc\). If \(abc>0\), the smaller possibility is strictly negative and violates positive semidefiniteness. If \(abc=0\), both determinants are zero. Thus in either case the target triple lies in a vector two-plane. Two different good triples share two independent target rays because their corresponding source rays are distinct and the absolute inner products agree. Hence all four target rays lie in the **same** two-plane.

Choose a nonorthogonal pair of source rays, necessarily spanning their plane. Send this pair to its target pair by a linear isometry of the two planes, after choosing representative signs for the same signed inner product. In a real Euclidean plane, a third ray is determined by its absolute inner products against this pair. In coordinates where the reference angles are \(0,\phi\), squaring the two measurements determines \(\cos 2\theta\) and \(\cos(2\theta-2\phi)\). Since \(\sin 2\phi\ne0\), the latter also determines \(\sin 2\theta\). This identifies \(\theta\) modulo \(\pi\). The isometry therefore carries all four rays.

Three arbitrary rays do admit a failure. Source angles \(0,\pi/3,2\pi/3\) have all three absolute inner products \(1/2\). Three real unit vectors with **signed** mutual products all \(+1/2\) are linearly independent: their Gram matrix has eigenvalues \(2,1/2,1/2\). The same six diagonal and absolute off-diagonal measurements on this triple admit two different ranks.

## Getting one map for many original blocks

First consider oriented unit vectors. Assume each qualifying block has a possibly different linear isometric embedding carrying every source vector on it to its target vector. Choose a triple on each, including its prescribed first mark if one was given. Make a graph from the three edges of each chosen triple. All selected triangles are edge-disjoint. Each graph edge determines a unique linear map \(F\), since its source vectors span the two-dimensional domain. This map is the block's isometry.

Every graph triangle, including a triangle made of edges from different blocks, has the same source and target Gram matrices. If \(z_3=a z_1+b z_2\), expansion using these six entries gives \(\|w_3-a w_1-b w_2\|^2=0\). All three edge maps are consequently equal. This argument also works for vectors of different lengths when each block initially has a local linear isometry.

At least \(\epsilon n^2\) edge-disjoint chosen triangles force at least \(c_0(\epsilon)n^3\) graph triangles, by the triangle removal lemma. Write \(e_F\) for the number of graph edges whose map is \(F\). A graph on \(e\) edges has at most \((2e)^{3/2}/6\) triangles, since the trace of the cube of its adjacency matrix is at most the sum of the cubes of the absolute eigenvalues, bounded by the three-halves power of the sum of their squares. All graph triangles are monochromatic in these maps. Hence

\[
      6c_0(\epsilon)n^3
           \le \sum_F(2e_F)^{3/2}
           \le 2\sqrt{2\max_F e_F}\sum_F e_F.
\]

Since \(\sum_F e_F\le n^2/2\), one map has \(\gg_\epsilon n^2\) edges. Its edge count is exactly three times the number of original selected blocks with that map, so the original fourth marks and row choices also survive. This use of removal follows the triangle extraction used by @Masselorc and @barislabs on the registered Erdős 101 route. [Fox, graph removal lemma](https://arxiv.org/abs/1006.1300)

For the unoriented formulation, choose the signs of the target representatives independently. Each initially compatible block has a projective isometry by the four-ray argument. The independent choices agree with that map, or its negative, on all its points with probability at least \(2/16\). Some simultaneous orientation therefore preserves \(\epsilon n^2\) blocks with \(\epsilon=\delta/8\). Apply the oriented result and then forget signs.

## Consequences for the fourth mark

Suppose physical marks are encoded by a tag \(t\) and a projective word \([w]\), the pair giving an injection, and \([z]\) is a fixed function of the tag. Suppose also that on each selected block three preselected tags have group labels \(a(t_1)b(t_2)=c(t_3)\), injective within the three tag roles. If the absolute Gram conditions hold on \(\delta n^2\) blocks, a single \(F\) retains a positive quadratic number. A tag then fixes its word \([Fz(t)]\), so the physical marks on this family inject back to their tags. Their three group labels transfer with the same row choices. The fourth point has supplied the rigidity that allows its label to be dropped. The oriented result gives the corresponding assertion for vector words and tags. For real four-lines this feeds the [cubic capture proof](group-table-capture.md). The general planar conjecture would still require obtaining such a tag description from its incidence hypotheses.

There is also a concrete obstruction in the actual plane. Give real projective plane marks their usual homogeneous unit rays in \(\mathbb R^3\), after any chosen projective change of coordinates, and attach arbitrary circle rays to them. The preceding theorem makes the number of four-lines matching all six absolute inner products \(o(n^2)\): otherwise the image of a single source plane would contain a linear number of distinct physical directions. Its projectivization is one line.

In this specific physical labeling even **one matching pair per counted line** gives a power saving. More generally, let both sides of a bipartite graph be at most \(n\) projective plane marks with cap four on each side. Choose arbitrary nonzero homogeneous representatives \(u_p,v_q\), an invertible real three-by-three matrix \(J\), and arbitrary two-vectors \(a_p,b_q\) on the respective sides. Only \(O(n^{5/3})\) pairs can have

\[
                         |u_p^{\mathsf T}Jv_q|=|a_p^{\mathsf T}b_q|.
\]

For any three linearly independent row representatives, give each equation one of its two possible signs. The three linear equations recover \(v_q\) as a fixed linear map of \(b_q\), since the three rows \(u_p^{\mathsf T}J\) are independent. For each of eight sign patterns its possible physical points are in one vector subspace of dimension at most two. That contains at most four column marks by the projective cap, so the triple has at most 32 common neighbors. Among \(t\) neighbors of any column, the number of dependent unordered triples is at most \(2\binom t2/3\): each pair has at most two other neighbors on its line. Thus for \(t\ge8\) a constant times \(t^3\) independent triples are available. Counting them with their columns and applying Hölder gives \(\sum_q t_q=O(n^{5/3})\). Unit representatives and \(J=I\) give the claimed angle application, since a pair of distinct physical marks specifies its unique four-line. The two label lists may even be chosen independently on the two sides. Consequently a rank-two description of a single physical pair on every selected line at fixed density would itself contradict the conjectured counterexample.

In the [sphere amplification](free-endpoint-amplification.md), the input metric is the fixed Gram form \(R\) and the words on a carrier come from one isometric frame. The graph containing all six edges per actual four-line has no triangle from three different carriers. The Gram argument puts any such triangle in one frame. In its grid of tags, three pairwise adjacent words are on one coordinate carrier: a change in one digit and then in a different digit changes two digits. The original three marks therefore lie on the same carrier. In particular the number of four-lines is uniformly \(o(n^2)\) over **arbitrary point and line restrictions** of these examples, with any number of axes and any allowed word dimensions, even without integrality or fullness of the fibers. This also explains why exponentially many incompatible frames cannot give fixed positive density in that model.

The finite check enumerates every possible sign pattern for the pairwise products of rational four-ray inputs and checks positive semidefiniteness by all principal minors. It includes orthogonal pairs and separately verifies the genuine three-ray exception. [Exact sign-pattern check](check_four_ray_frames.py)
