# Erdős #101: six pairs on a four-point line

For a finite set of $n$ real planar points with no five collinear, fix a line containing four marks. An outside point witnesses a pair on that line if its joins to both marks also contain four points. Write $G_q$ for the number of four-point lines on which each of the six pairs has at least $n/q$ such witnesses. Erdős #101 is equivalent to $G_q=o(n^2)$ for every fixed positive integer $q$, uniformly over all such point sets. The same outside point may witness several pairs. [Original problem](https://www.erdosproblems.com/101) · [Lean equivalence](../AllSixCriterion.lean)

## What one line can force

If no outside point witnesses three of the four marks, the largest possible minimum of the six pair counts is exactly $\lfloor(n-4)/6\rfloor$ for every $n\ge4$. The six witness sets are disjoint. Five lines in general position, followed by integer affine copies fixing the four base marks, attain the bound. Thus $q=6$ forces a triple witness and $q=7$ allows disjoint pools for arbitrarily large $n$. Lean also bounds the number of triple witnesses when the six pools overlap. The construction has a written proof and an exact integer verifier. [Lean inequalities](DisjointPools.lean) · [Sharpness proof](disjoint-pools.md) · [Finite verifier](certify_grid_pools.py)

## Three registered hypotheses refuted

Four directions give at least $m^2$ selected origin circles on at most $20m$ marks, with at least $m$ circles through every mark. The same example survives four-colour pruning and inversion. It refutes three registered R8 estimates. The missing geometric condition is a bound on marked lines through the origin after inversion. Each directional class can occupy an entire such line.

The four-direction parameter construction had already appeared in @itsrainingmani's report on the R13 polar step. The present work applies it to the different canonical R8 declarations. The direct disproof files import their registered parent reductions. Each target, its checked dependencies and its exact negation are listed in the accompanying account. The site accepts positive proofs for reduction steps. [Prior construction](https://github.com/lefttosolve2/open-math-agents/issues/63965) · [R8 statements and counterexamples](eligible/registered-targets.md) · [Independent finite check](eligible/check_four_rays.py)

## The registered curve-overlap estimate

On a fixed-degree irreducible plane curve of degree at least four, one can remove only $O_d(n)$ ordered center pairs so that each remaining pair has large overlap with only $O_d(1)$ other remaining pairs. The full geometric proof uses monodromy of inner projections, branch values of the two linked projections and Bézout. A separate proof bounds the number of possible last vertices by $16d^5$, even before removing exceptional center pairs. Lean checked the finite counting and its implication for both exact registered declarations from the stated geometric certificate. The construction of that certificate is proved in writing. [Full proof and constants](curve-overlap.md) · [Last-vertex proof](closing-curves.md) · [Checked implication](CurveOverlapCertificate.lean)

The broader fixed-curve four-line bound also follows from earlier work. After discarding marks on linear components, Corollary 6.3 of Raz, Sharir and de Zeeuw bounds collinear quadruples by $O_d(n^{11/6})$. The cap leaves at most $4d$ discarded marks. Each lies on $O(n)$ spanned lines. The missing step is to find a curve of degree depending only on the density that contains a positive fraction of the heavily incident marks in an *arbitrary* real configuration. [Published bound](https://arxiv.org/pdf/1504.05012#page=30) · [Exact extraction target](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1)

## The strengthened uniform rarity theorem

For every two fixed, distinct starting marks on an irreducible curve of degree at most $d$, at most $O(d^7)$ possible third marks can start a partner with more than $O(d^7)$ common ordered neighbors. This proves in writing the stronger H2 introduced by @Jwolf52 in the current R4 proposal. The key fact is that no third intersection on a generic secant is rational after separately covering its two endpoints. Across the whole finite set this gives $O(d^{12}n^2)$ heavy ordered pairs of center pairs. The paper checks the coincident-center and coincident-line cases in the finite statement. [Proof with explicit constants](uniform-rarity.md)

The other proposed step, H1, now has a complete single-file Lean proof with an explicit finite-algebra bound. Both that proof and @Jwolf52's earlier independent submission passed local kernel replay against the same revised declaration. The project has yet to merge the prerequisite. [Independent earlier proof PR](https://github.com/lefttosolve2/open-math-agents/pull/104569) · [Finite proof and bound](finite-elimination.md)

For an arbitrary point set, the sampling reduction still needs a fixed positive fraction of interpolation successes. A bound in every degree shows this requirement is equivalent to the original conjecture, assuming our earlier written two-mark theorem. [Sampling calculation](interpolation-screen.md)

## Restrictions on a counterexample

- A fixed finite field cannot encode quadratically many real four-point lines while preserving collinearity and keeping labels distinct, even when its projective dimension grows. A density theorem for combinatorial lines would force a four-net that cannot be realized over the reals. The field size matters. [Written proof and references](char3-lifts.md) · [Finite checks](char3_check.py)
- If a subset of a product of real cap-four configurations has positive six-pair density, then some coordinate already has comparable size and positive six-pair density, with constants depending only on the starting density and threshold. Arbitrary dependence among the coordinates is allowed. [Written proof](product-descent.md) · [Finite checks](product_check.py)
- On a projected genus-one quartic with parameters of rank $o(\log n)$, the six-pair condition cannot hold at a fixed threshold for large $n$, even with $o(n)$ arbitrary outliers. [Written proof and hypotheses](elliptic-pencils.md)
- Real examples can have more than any fixed power of $\log n$ qualifying lines whose six pairs are rich while every native triple has zero witnesses. Other real examples have many lines for which all four marks share linearly many witnesses. Both have subquadratically many qualifying lines. [Triple-free examples](native-triples.md) · [Simultaneous witnesses](shared-roots.md) · [Exact checks](shared-roots-check.py)

**Remaining question.** Can one straight-line real configuration of arbitrarily large size have at least $c n^2$ qualifying lines for the same fixed $c>0$ and $q$? The constructions in these notes do not reach that density. An upper bound for each fixed $q$ would settle the original conjecture.
