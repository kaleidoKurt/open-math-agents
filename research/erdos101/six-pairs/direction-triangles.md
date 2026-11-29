# Three affine marks and a fourth mark used only as a direction

Suppose a finite real affine point set $X$ has $n$ points and at most $\nu$ points on any line, with $\nu$ fixed. Its ambient dimension is arbitrary. Let $\mathcal D$ be a set of projective directions. Count distinct affine lines with at least three points of $X$ and direction in $\mathcal D$. If this count is at least $\delta n^2$, some projective line contains at least

$$
        c_{\delta,\nu}\frac{n^2}{|\mathcal D|^2}
             \exp\!\big(c_\nu(\log(2n))^{1/7}\big)
$$

members of $\mathcal D$ for sufficiently large $n$. A projective line here represents the directions in a single two-dimensional linear subspace. In particular, $O(n)$ directions with at most four on any projective line cannot support that many three-point affine lines.

For Erdős 101, give each original mark $p$ a nonzero homogeneous representative $\hat p=(p_x,p_y,1)$. On every counted four-point line, choose one original mark $d$ as the direction. For each of the other three marks choose a nonzero scalar $w_i$ so that the three vectors $w_i\hat p_i$ are affinely collinear with direction $[\hat d]$. Each *individual* four-point line allows this. Its four vectors live in one two-dimensional linear space. Intersect that space with a level set $L=1$ of a linear functional whose kernel in that space is spanned by $\hat d$.

**Only the three finite lifts have to be shared.** If across the whole configuration all choices of these lifts come from a pool of at most $Hn$ vectors, the number of such original lines is $o_H(n^2)$ at every fixed $H$. The fourth mark requires no lift or scalar shared between lines. Indeed, at a supposed density $\delta$, marks having more than $K$ lifts occur on at most $Hn^2/K$ lines, by the pair bound through one physical mark. Choose $K$ large enough and discard these marks' lines. The remaining finite lifts have at most $4K$ on an affine line, because their projective directions lie on a projective line or coincide. Their number is $O_H(n)$ and is $\Omega_\delta(n)$ on a dense family by pair uniqueness. Different original lines give distinct affine carriers: the projective images of their three finite points recover the physical line. The allowed directions $[\hat d]$ retain the original four-point cap. The stated theorem now applies. This argument bypasses a prescribed group product. [Earlier result requiring a shared additive representation](projective-lift-bypass.md)

## Counting pairs of homothetic triangles

Two ordered noncollinear affine triangles are homothetic if $x\mapsto ax+b$ sends the three vertices of one to those of the other in order, for some real $a\ne0$. Translations are included. Put $s=(\log(2n))^{1/7}$. In a set with fixed line cap $\nu$, the number of ordered pairs of such triangles is

$$
                            O_\nu(n^4\exp(-c_\nu s)).
$$

A generic linear projection to the plane preserves the distinctness of the finite marks and all their noncollinear triples, while carrying every homothetic pair to a homothetic pair. It is injective on the labeled vertex tuples. Thus it suffices to count in the plane.

Write $m_g=|X\cap g^{-1}X|$ and $H(t)=\#\{g:m_g\ge t\}$. For $t$ above an absolute constant, Aiger and Sharir's incidence estimate gives

$$
                    H(t)\ll n^3/t^2+n^2\nu^2/t^3 .
$$

For small $t\ge2$, use $H(2)\le\nu n^3$. Choose two source points and the image of the first. The image of the second must be on the parallel line through the first image and determines the map. At any $0<\rho<1$ with $\rho n$ sufficiently large, a dyadic sum shows that maps with $3\le m_g<\rho n$ contribute $O_\nu(\rho n^4+n^3+n^2\log n)$ to the third moment. Each ordered pair of homothetic triangles is counted by this moment or by its high-multiplicity part. [Aiger and Sharir, Theorem 2.1, formula (3)](https://arxiv.org/pdf/1709.02933#page=4)

For qualitative $o(n^4)$ it already suffices that at any *fixed* $\rho$ the number of maps with $m_g\ge \rho n$ is $o_\rho(n)$, by first taking $n$ large and then $\rho$ small. The team's rich-homothety argument gives this. Here are the details for the stated quantitative bound. [Rich homotheties](https://github.com/kaleidoKurt/open-math-agents/blob/72ef81cda24748e9fc41bcc723e4321ef3014522/research/erdos101/rich-homotheties.md)

Take $h=H(\rho n)$. The additive energy $E_+(X)$ is $O_\nu(n^3 e^{-c_\nu s})$ by the progression argument for sets with bounded line occupancy. Its slicing step uses only the fixed cap. At a specified multiplier $a\ne0$ the number of rich translations $b$ is at most $m=E_+(X)/(\rho n)^2$, by Cauchy–Schwarz on the difference representation functions of $aX$ and $X$. Enlarging this bound to one if necessary is harmless. [Additive energy estimate with its proof](ordered-fourth-label.md)

Use a generic scalar projection $\pi$ that separates the marks and the parameter points $(a,\pi b)$ of these finitely many maps. Also choose it to reflect collinearity in the scalar parameter plane for triples with different multipliers. Precisely, avoid the finitely many hyperplanes perpendicular to a nonzero vector $(a_j-a_i)(b_k-b_i)-(a_k-a_i)(b_j-b_i)$. Then on any nonvertical parameter line, the original translations have $b=w+a u$ for fixed vectors $w,u$. For a source point $x\ne-u$ the resulting distinct images $w+a(x+u)$ lie on one line and at most $\nu$ belong to $X$. The exceptional source accounts for at most one success per map. Counting shows that such a line has at most $2\nu/\rho$ rich maps for $\rho n\ge2$. Thus the maximum occupancy of a parameter line is $M=O_\nu(m+\rho^{-1})$.

The domains of the rich maps have at least $\rho^2 n h^2$ intersections counted with multiplicity over ordered pairs. At least $\rho^2h^2/2$ pairs have overlap at least $\rho^2n/2$. Every corresponding quotient after projection maps this many elements of $\pi X$ into $\pi X$. Szemerédi–Trotter on the scalar Cartesian grid gives $O(\rho^{-6}n)$ possible quotients if $\rho^2n$ is sufficiently large. Hence the multiplicative energy of the affine parameter set is $\gg \rho^{10}h^4/n$. The affine energy theorem bounds it by $O(m^{1/2}h^{5/2}+Mh^2)$, with $m$ bounding the occupancy of vertical parameter lines. Consequently

$$
           h\ll \rho^{-20/3} n^{2/3}m^{1/3}
                        +\rho^{-5}(nM)^{1/2}.
$$

Taking $\rho=\exp(-a_\nu s)$ for a sufficiently small fixed $a_\nu>0$ gives $h=O_\nu(n\exp(-a_\nu s))$. The rich maps contribute at most $hn^3$ to the third moment. Together with the dyadic bound this proves the triangle estimate. [Szemerédi and Trotter](https://doi.org/10.1007/BF02579194) · [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.1](https://arxiv.org/pdf/1911.03401#page=4)

## Why the fourth direction matters

Choose three points on each counted affine line. Make the three edges of their triangle in a simple graph on $X$. These triangles are edge-disjoint since two affine points determine their line. The graph triangle removal lemma gives at least $c_\delta n^3$ graph triangles. Only $O_\nu(n^2)$ geometric triples can be collinear, by counting a pair and a third point on its line. The other graph triangles have three distinct directions from $\mathcal D$. [Fox, graph removal lemma](https://arxiv.org/abs/1006.1300)

For a noncollinear triangle with ordered vertices, its three ordered side directions determine its shape up to homothety. Indeed the two independent edge vectors from its first vertex fix the two possible scalings between corresponding sides, and the direction of their difference forces the scalings to agree. Furthermore its three directions belong to a single projective line. If $J$ is the largest number of allowed directions on such a line, there are at most $|\mathcal D|^2J$ ordered direction triples. Cauchy–Schwarz therefore gives at least $c'_\delta n^6/(|\mathcal D|^2J)$ ordered pairs of homothetic triangles. The upper bound proves the result.

The remaining requirement for an arbitrary four-line configuration is a linear-size pool of the three finite lifts, or another way of controlling the shapes of its graph triangles. Existence of the three lifts on one line gives no bound on their total number over many pins. Bounded-degree motions of clusters supply the pool in a separate application. [Application to moving configurations](cluster-motions.md)
