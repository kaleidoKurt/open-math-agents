# A cut that measures dependence between the four marks

Suppose four disjoint point classes $A,B,C,D$ occupy four disjoint vertical slabs in that order. The ambient set has $n$ points and at most four on a line. Choose any family of $M$ lines with one point in each class. Each of the four tables of occurring pairs $AB,CB,CD,AD$ has exactly $M$ entries. A pair determines its line.

If each class has $m$ points, then

$$
                         M\le \tfrac23 m^2+\tfrac83 m .
$$

There is also a conclusion for arbitrary sizes, at every fixed positive density. Give the chosen lines any probability distribution with largest single-point marginal mass $u$ in the two roles $A,C$. One common half-plane cut makes the absolute covariance of the two side signs at least $1/2-4u$ in one of the four original pair tables. For uniform line weights and $M\ge\delta n^2$, one has $u\le 1/(\delta n)$. In particular even a family using a small fixed fraction of the pairs has a pair table detectably different from independent samples of its two roles. The covariance threshold $1/2$ is sharp for the underlying sign identity.

The slab hypothesis applies to a positive fraction of any hypothetical counterexample to Erdős 101. Choose a linear coordinate separating all $n$ marks and split them into $K$ consecutive groups of nearly equal size. Lines with any two marks in the same group number at most the sum of the within-group pair counts, at most $n^2/(2K)+O_K(n)$. Choose $K>2/\delta$. Some four distinct groups carry at least $c_\delta n^2$ original lines in order. If each line has one predesignated marked point, a further choice of its position costs at most a factor four.

## Four signs and four pair counts

Write $s_A,s_B,s_C,s_D$ for side signs taking values $-1,1$. For any line cut avoiding the marks, the sign changes at most once along an ordered carrier. Thus the indicator of a separation at $AD$ equals the sum of the separation indicators at $AB,BC,CD$. Equivalently,

$$
                s_A s_B+s_C s_B+s_C s_D-s_A s_D=2.                 \tag{1}
$$

A common bisector of the two given marginals at $A,C$ exists directly in the slab geometry. At slope $t$ take the lower weighted median of $y-tx$ in each class. Each median is continuous, since moving all the numbers by at most $\varepsilon$ moves their quantile by at most $\varepsilon$. The horizontal gap between the two classes makes the difference of the medians take opposite signs as $t\to\pm\infty$. At equality take the common median as the intercept. Each open side has mass at most $1/2$ in each class. Perturb the intercept to miss all marks while preserving signs away from the bisector. The largest of the two absolute sign means is now at most $8u$, since at most four original marks were on the bisector.

Put $\mu_i=\mathbb E s_i$. The signed sum of the four products of marginal means is

$$
       \mu_A(\mu_B-\mu_D)+\mu_C(\mu_B+\mu_D).
$$

Its absolute value is at most $2\max(|\mu_A|,|\mu_C|)$, since $|b-d|+|b+d|=2\max(|b|,|d|)$. Subtract it from the expectation of (1). At least one absolute covariance is $1/2-4u$ or larger. For sharpness of the scalar estimate, independently flip all signs of a random four-sign word. Give the four alternatives of no switch, or a single switch in any of the three gaps, equal probability. All means then vanish, the three adjacent correlations are $1/2$ and the outer correlation is $-1/2$. This establishes sharpness of the sign calculation.

For the count with $m$ points per class, bisect the uniform point measures in $A,C$. Each of these two *unweighted sums* of signs has magnitude at most eight. Summing the four products over their entire pair tables, including unused pairs, gives a signed total of magnitude at most $16m$ by the same calculation. The used pairs give $2M$ by (1). Each of the four tables has $m^2-M$ unused entries, each of magnitude one. Thus $2M\le 16m+4(m^2-M)$. In particular the coefficient $2/3$ is an upper bound for balanced ordered point classes. Attainment by real capped configurations is open in this argument.

One can test any weighted abstract table proposed for a real ordered realization. On each of the four pairs form its joint distribution and the product of its two marginals. If the product distribution dominates $\lambda$ times the joint distribution on every entry, write the product as this multiple of the joint plus a positive remainder of mass $1-\lambda$. At exact bisection in $A,C$, the product expectation of each of the four sign products is zero. Equation (1) gives $\lambda\le2/3$ for a common domination factor. More generally the calculation with boundary mass gives $2\lambda\le4(1-\lambda)+16u$. Alternatively, if all four conditional expectation operators on centered, variance-one functions have norm less than $1/2-4u$, the table has no such ordered realization. The cut signs have variance at most one. [Lean checks of the sign, capacity and covariance steps](OrderedCarrierCuts.lean)

## Cuts through the marks of a real carrier

Take uniform weights and write $M=\delta n^2$. Repeatedly remove marks of current degree less than $M/(4n)$, deleting incident carriers. At most $M/4$ carriers are lost. In the remaining family list the distinct carrier slopes at each mark in increasing order. No carrier is vertical. Remove from consideration as a base cut any carrier appearing among the first or last $t=\lfloor M/(8n)\rfloor$ at any mark. At most $2tn\le M/4$ more carriers are excluded. On each of at least $M/2$ surviving base lines, through each of its four marks there are at least $t$ carriers of smaller slope and $t$ of larger slope in the pruned family.

Fix one such line as a cut and any target role. Choose a base mark of a different role. The strictly left-to-right order of the slabs puts the $t$ target marks from one fan strictly on one side and the $t$ from the other fan strictly on the other. Within either fan they are distinct. Each has original marginal weight at least $1/(4n)$ by pruning. Thus each of these actual carrier cuts simultaneously gives both open half-planes mass at least $\delta/32-1/(4n)$ in **every** original role. The four boundary marks do not enter this estimate.

The same pencil order bounds the population of cells made by random original carriers. Use the pruned family of size $M'$ as the cuts. For the sign at a point on a cut assign it consistently to one side by a tiny parallel displacement. Let $d(p,p')$ be the fraction of these cuts separating the two marks. This Hamming distance is a pseudometric. In one role take a $t$-point subset $X$. For a fixed other role and pin $q$ let $k_q$ count marks of $X$ reached by pruned carriers through $q$. Every choice of three neighbors in increasing slope order gives a cut through $q$ and the middle neighbor that strictly separates the two outside neighbors. The neighbors are all in the same slab on one side of the pin. The pair and cut recover $q$ from its role on the cut, and recover the middle neighbor, so the charges are distinct. Consequently

$$
      \sum_{\{p,p'\}\subset X} d(p,p')
          \ \ge\ (M')^{-1}\sum_q {k_q\choose3}
          \ \ge\ c\delta^2 t^3/n\qquad (t\ge C/\delta).
$$

Indeed $\sum_q k_q\ge t M/(4n)$ and there are at most $n$ pins. Discarding pins with $k_q<3$ costs at most $2n$ in the sum of degrees. For the others $\binom{k_q}{3}\ge k_q^3/27$, and convexity gives the bound with absolute constants. A ball of radius $v$ has diameter at most $2v$, hence contains $O(\delta^{-1}+v n/\delta^2)$ marks of any one role to which the argument applies. For $r$ independent uniformly sampled cuts the probability a pair stays in one cell is $(1-d)^r\le e^{-rd}$. Integrating the ball estimate against $r e^{-rv}\,dv$ for $v\ge0$ shows that the expected number of same-role marks in a fixed mark's cell is $O(\delta^{-1}+n/(\delta^2r))$. These conclusions are relative to the original incidence family and apply again to any subfamily with its own density.

## Recovering the native coupling and testing recombinations

Give the original lines any probability law. Among **all** joint laws on $A,B,C,D$ with the same three adjacent pair marginals $AB,BC,CD$, the original law uniquely maximizes $\mathbb E\|A-D\|$ in the Euclidean norm. The sum of the three expected adjacent lengths is fixed. It attains the upper bound for the terminal distance on the original law. Equality requires every positive-mass path to be straight and ordered, by the equality condition in the Euclidean triangle inequality. Its first pair already determines all four marks by the cap, and its probability is fixed by that pair marginal.

There is an explicit family of tests for the paths made by independently joining occurring edges at $B,C$. Fix an integer $k\ge1$. At each used $b$ divide its neighboring carrier slopes into at most $k$ consecutive bins of size at most $\lceil d_b/k\rceil$, where $d_b$ is its degree. Select one line through $b$ of slope strictly in each bin gap. Choose it to miss all other marks. Use two nearby parallel translates, one on either side of $b$, preserving the signs at all other marks. Do the same at $C$. This uses at most $2(k-1)(|B|+|C|)$ common line cuts. Every original carrier passes the one-switch test on every cut.

For a middle edge $bc$, consider a four-mark path $abcd$ with all three adjacent edges present. If the slopes of $ab$ and $bc$ lie in different bins at $b$, one gap line puts $a,c$ on the same strict side, since $a,c$ are in opposite directions in the horizontal coordinate from $b$. One translate puts $b$ on the other side. That path fails the test. The same argument applies at $c$. Thus at most $\lceil d_b/k\rceil\lceil d_c/k\rceil$ of the $d_b d_c$ paths at this fixed middle edge pass every cut. This includes the unique original carrier. The inference uses the slopes of the actual lines at the tested marks. To drop the fourth group label, one would still have to assign a single group value to each mark within its role on a fixed fraction of the original lines. Agreement on cut signs leaves that step open. [Abstract systems passing many common polynomial cuts](polynomial-cut-obstruction.md)

In an integer fixture with 112 points, exhaustive pair enumeration gave exactly 48 four-point lines. With three slope bins, 64 shared cuts kept every original and rejected 1,604 of the 1,728 recombined paths. A half-plane bisecting all four marginals gave the four correlations $11/12,0,11/12,-1/6$ in adjacent-then-outer order. [Exact check](check_ordered_carrier_cuts.py) · [A separate sufficient crossing-order condition that does produce integer group labels](ordered-blocker-extraction.md)
