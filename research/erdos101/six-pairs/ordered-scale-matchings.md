# Sparse ordered matchings across separated geometric scales

Consider two ordered rooted trees with at most $n$ leaves each. They have the same list of levels, with unary steps inserted wherever necessary. Suppose $M$ different leaf pairs are colored using at most $n$ colors. In each color the pairs form a matching. Assume that the matching preserves the level of first disagreement of any two of its pairs and preserves leaf order or reverses it throughout. The two ambient trees can be different. At a given pair of corresponding prefixes, count the distinct next children used **by that color**.

**Theorem.** If every count is at most a fixed $Q$, then $M\le 2n^{2-\epsilon_Q}$ for a constant $\epsilon_Q>0$. The depths, all ambient branching degrees and the proportions of leaves below individual children are unrestricted.

There is a stronger form. At each pair of prefixes one may identify colors that use the same ordered partial map, or that have a common increasing injective extension on their used children. Form its table of distinct triples (input child, local map, output child). If each triple can be assigned to one of its three vertices with at most $Q$ assignments per vertex, the same power saving holds. In particular, a dense family must encounter, at one pair of prefixes, a subtable in which **every input child, every distinct local map, and every output child has more than $Q$ actual incidences**. This also gives an obstruction to counting repeated copies of a single map as new evidence of branching.

This gives an alternative to the scalar separation in the [transverse endpoint theorem](transverse-endpoint-capture.md). In a transverse patch, projection from a third point gives a monotone map from the first input arc to the second, with uniformly bounded metric distortion. If the endpoint distance scales have large gaps, such a map must preserve the scale at which a pair of inputs first separates. In this regime a bounded number of separated choices along every individual pencil already rules out a quadratic count, even if limiting projections identify many physical points. Here the fourth point can be discarded entirely. There is no claim that an arbitrary planar configuration admits these trees.

## The entropy of one ordered matching

Use natural logarithms. Let $J,K$ be finite ordered random variables, and let $R$ be a row variable. Conditional on each row, the support of $(J,K)$ is an increasing partial bijection. A row may be a common local map shared by several colors. Assume the three-vertex assignment property just stated; the special case of at most $Q$ children per row assigns everything to its row. Write $E=H(J,K)$ and $d=I(J;R)+I(K;R)$. For every $\eta>0$ there is a finite $C_{\eta,Q}$, independent of the sizes of the three alphabets, such that

$$ H(K\mid J)\le\eta E+C_{\eta,Q}d. $$

Let $Z$ be the type of the vertex assigned a sampled triple. The following estimate holds also after conditioning the whole distribution on any event. With $B_Q=\log Q+2\log 3$,

$$ H(K\mid J)\le B_Q+I(K;R). $$

In the input-assigned class $J$ leaves at most $Q$ possible values of $K$. In the row-assigned class $H(K\mid R,Z)\le\log Q$. In the output-assigned class $H(J\mid K,Z)\le\log Q$; moreover $H(K\mid R,Z)=H(J\mid R,Z)$ by the row bijections. Thus in each class $H(K\mid J,Z=z)\le\log Q+I(K;R\mid Z=z)$. Averaging costs at most $H(Z)$ for the mutual information conditioned on $Z$ and at most $H(Z)$ to forget $Z$. The support restrictions survive conditioning.

It suffices to prove $H(K\mid J)=o(E)$ whenever $E>0$ and $d/E\to0$. For larger $d/E$ use $H(K\mid J)\le E$. If $E\to\infty$ the estimate just proved suffices. Pass to a subsequence where $E$ has a finite limit.

If this limit is positive, $d\to0$. Write $p,q$ for the ordered marginals of $J,K$ and $p^r,q^r$ for the marginals at row $r$. Predict $K$ from $J=j$ by taking the midpoint of the probability interval of $j$ in the ordered distribution $p$ and reading the letter covering it in $q$. Fix $\beta>0$. If $p_j\ge\beta$ and the sum of the total variation distances of the row marginals from $p,q$ is less than $\beta/2$, the prediction is correct. For a matched $j,k$, the row cumulative probability strictly before $j$ equals that strictly before $k$, and the two cumulative probabilities through the letters likewise agree. Each endpoint of the original probability interval therefore changes by less than $\beta/2$. By Pinsker's inequality and Markov's inequality the probability of a row outside this bound is $O(d/\beta^2)$. The total probability of letters with $p_j<\beta$ is at most $H(J)/\log(1/\beta)$. Since $E$ is bounded, the failure probability $f$ tends to zero by taking $d\to0$ and then $\beta\to0$. On success $K$ is determined by $J$. On failure use the conditional bound $B_Q+I(K;R\mid\mathrm{failure})$. The entropy cost of the failure indicator is $h(f)$, and conditioning on this indicator increases the average mutual information by at most $h(f)$. Hence $H(K\mid J)\le 2h(f)+fB_Q+d\to0$.

If $E\to0$, let $(j_0,k_0)$ be a most probable pair and $e=1-\Pr(J=j_0,K=k_0)$. Then $e\to0$, since entropy bounds minus the logarithm of the largest atom. Also $E\ge h(e)$.

Let $p$ be the mass of rows whose support misses $(j_0,k_0)$. On each such row at least one coordinate is nonmodal on every outcome. Binary relative entropy for the two marginals gives $d\ge p(\log(1/e)-2\log 2)$. Since $p\le e$, writing $p\log(1/p)=p\log(1/e)+p\log(e/p)$ gives $h(p)\le d+O(e)$. On every other row injectivity gives $J=j_0$ exactly when $K=k_0$. Thus the entropy of the indicator of $K\ne k_0$ given $J$ is at most $h(p)$ for sufficiently small $p$. Conditional on $K\ne k_0$ use the bound $B_Q+I(K;R\mid K\ne k_0)$. The indicator is a function of $K$, so its conditional mutual informations average to at most $I(K;R)$. It follows that $H(K\mid J)\le h(p)+eB_Q+d=o(E)$.

## Add the contributions of all levels

Restrict to an orientation with at least half of the pairs and read the target children in reverse order if necessary. In this paragraph $M$ denotes the number of pairs in this orientation. Choose a uniform pair. Write $X,Y$ for the two leaves and $R$ for its color. Their joint and pair entropies satisfy

$$ H(X,Y)=H(X,R)=H(Y,R)=\log M. $$

This uses pair uniqueness and the matching condition. At level $k$ write $P=(X_{<k},Y_{<k})$ for the pair of prefixes and $J=X_k,K=Y_k$ for the child ranks. Given a row and its first prefix the second prefix is determined, and conversely, by preservation of the first-disagreement level. The row induces an increasing partial bijection between the children at $P$. The entropy chain rule and conditioning give

$$
 \sum_k I(J;R\mid P)\le I(X;R),
 \qquad \sum_k I(K;R\mid P)\le I(Y;R).
$$

For the first inequality the conditional entropy $H(J\mid P)$ is at most $H(J\mid X_{<k})$, while $H(J\mid P,R)=H(J\mid X_{<k},R)$. Apply the one-level inequality conditional on each value of $P$ and sum. Since $H(Y\mid X)\le\sum_k H(K\mid J,P)$, the result is

$$ \log(M/n)\le\eta\log M+2C_{\eta,Q}\log(n^2/M). $$

Take $\eta=1/4$, giving $\epsilon_Q=2/(3+8C_{1/4,Q})$. Restoring both orientations proves the theorem.

At a prefix its chosen row map is a function of the original color, so data processing bounds the two local mutual informations by the quantities used in this sum. If every nonempty subtable of a prefix has a vertex incident to at most $Q$ of its triples, repeatedly assign those triples to that vertex and remove it. This proves the asserted orientation condition. Hence its failure yields a subtable of minimum degree greater than $Q$ in all three roles. Moreover, for a fixed family of chosen common local maps, delete all original records that pass through any exceptional prefix pair whose table contains such a subtable. Every remaining local table inherits the assignment bound, so at most $2n^{2-\epsilon_Q}$ records can avoid all exceptional prefix pairs.

## Application to real point sets

The geometric conditions can be imposed directly on a finite patch. Suppose that for each third mark, radial projection on the two input sets induces a monotone partial matching as above and satisfies $L^{-1}|s-s'|\le|t-t'|\le L|s-s'|$ between its paired endpoint parameters. For instance this holds uniformly on a small transverse patch of two regular $C^1$ arcs when the third mark is separated from the endpoints. It follows by solving the collinearity equation for $t$ as a function of $s$ and of the third mark. Suppose the two sets have nested interval partitions, and distances of any two distinct parameters whose branches first split at level $k$ lie in $[r_k,Cr_k]$ in both roles. If $r_k/r_{k+1}>CL$, a matched pair of distances must belong to the same level. The theorem applies whenever each individual third mark uses at most $Q$ children at each visited prefix pair. An explicit class consists of strings in bounded digits with rapidly decreasing place values and the same scales on the two sides. Their empirical samples can have unbounded concentration in bins of width $1/n$.

For a fixed-size endpoint block tending to a transverse support chord, one can also sort all nonzero input differences by their asymptotic size after passing to a subsequence. Two sizes lie in the same class if their ratio has a finite positive limit. Inside each old cluster the child clusters are its classes at strictly smaller distance; the triangle inequality makes these equivalence relations, compatible with the real order. Insert levels from both input lists. Any uniformly bi-Lipschitz pencil matching preserves these levels. Thus for every fixed $Q$ a sufficiently large block having quadratic native density and only linearly many third marks must contain some actual pencil mapping more than $Q$ distinct children to distinct children at a common scale. This conclusion gives one rich pencil. Obtaining sufficiently many compatible rich pencils on the same sets of children also requires control of their finer fibers. For exact samples on transverse arcs the [multiscale cubic argument](unspaced-transverse-pencils.md) supplies this control.
