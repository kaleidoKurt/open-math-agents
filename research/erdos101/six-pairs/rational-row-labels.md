# Removing the fourth label by a rational rule at each marked point

Let \(S\) consist of \(n\) real projective plane points, at most four on any line. Give the source and target points scalar labels \(x_u,y_v\) in the complex projective line. Each label may occur at most \(b\) times within its role. Coordinates of a real pencil are an example with \(b=4\). Fix \(D,b\) and \(\delta>0\).

**Theorem.** Suppose at least \(\delta n^2\) distinct four-point lines admit three distinct role marks \(r,u,v\) with \(y_v=f_r(x_u)\). Each \(f_r\) is a rational map of degree at most \(D\). The maps may differ at every row and have several inverse branches. For all sufficiently large \(n\), on at least \(c(\delta,b,D)n^2\) of these *original lines* there are labels \(a_r,b_u,c_v\), injective within each role, satisfying \(a_r+b_u=c_v\) in \(\mathbb C\), or \(a_r b_u=c_v\) in \(\mathbb C^\times\). The same alternative holds throughout the retained family. The fourth mark may be used to select any ordered pair \(u,v\) of the three marks other than \(r\).

The earlier cubic argument now excludes a positive density of such four-lines. With two matches on different triples of each original four, the two-cubic Bézout argument also gives a contradiction. [Cubic capture](group-table-capture.md) · [Exterior fourth marks](fourth-on-cubic.md) · [Two different triples on each carrier](pencil-frame-capture.md)

## Retaining original matches through the inverse theorem

Choose one assignment per carrier. Color the marks independently with three colors and keep the assigned roles in their respective colors. In the two scalar roles keep a random representative of each label. Some choice keeps \(\beta n^2\) assigned carriers, with \(\beta\ge\delta/(27b^2)\). This makes the three point pools disjoint and both scalar label maps injective.

Each row gives a matching between its sources and targets, since two physical marks determine at most one selected carrier. Discard rows with fewer than \(\beta n/2\) matches. A constant map explains at most one match per row, so all surviving maps are nonconstant for large \(n\). For a fixed map \(f\), a source \(u\) can be matched with only one \(v\) across all rows using \(f\). Their physical carrier was assigned only once. Thus at most \(n\) original records use \(f\), and at most \(2/\beta\) surviving rows use it. Keep a largest row for each map. A fixed positive quadratic number of records remains, in distinct rows each with at least \(\beta n/2\) original matches.

Change projective charts to make the finitely many scalar labels finite and pad both coordinate sets to size \(n\). There are at least \(c_0n\) distinct functions, each with at least \(c_0n\) original matches, for some \(c_0=c_0(\beta)>0\). The Elekes–Rónyai rich rational functions theorem gives a subfamily of at least \(c_1(c_0,D)n\) functions and fixed nonconstant rational maps \(F,G\) for which one of the following descriptions holds throughout:
\[
 f_r(x)=F(G(x)+s_r),\qquad f_r(x)=F(s_rG(x)).
\]
Distinct functions have distinct chosen parameters. In the second case these parameters are nonzero. The degrees of \(F,G\) are at most \(D\) by multiplicativity. Every chosen row was rich in its own original matches, so at least \(c_1\beta n^2/2\) original records survive. The authors' theorem supplies the common form. [Elekes and Rónyai, original paper](https://doi.org/10.1006/jcta.1999.2976) · [Elekes, Theorem 2.26](https://people.math.sc.edu/laszlo/Elekessurvey.pdf#page=23)

Discard sources at poles of \(G\), and also at its zeros in the multiplicative case. There are at most \(2D\) such sources, each costing at most \(n\) records. Choose one source per value of \(G(x_u)\) uniformly among its at most \(D\) representatives. Independently, for each target \(v\), choose one of the at most \(D\) distinct elements of \(F^{-1}(y_v)\) uniformly. A surviving edge already has \(G(x_u)+s_r\), or \(s_rG(x_u)\), in this fiber. It survives both choices with probability at least \(D^{-2}\). Fibers belonging to different targets are disjoint. Every chosen preimage on a retained incidence is finite and is nonzero in the multiplicative case. Thus \(a_r=s_r,\ b_u=G(x_u)\), and the chosen \(c_v\) give injective labels in the three roles. A fixed menu per row also works by keeping a most productive function in each row.

## A straight-line test with three common centers

Fix noncollinear centers \(A,B,C\). Count an original line when three distinct marks \(u,v,w\) on it have concurrent rays \(Au,Bv,Cw\), with defined rays. Choose coordinates sending the centers to the three coordinate points. At a common intersection off the three sides, pencil coordinates give
\[
                 (y_u/z_u)(z_v/x_v)=y_w/x_w .
\]
If the concurrency point lies on a side or is a vertex, at least one defined ray is a side, so its physical mark lies there. The sides contain at most twelve marks. These exceptions cost \(O(n)\) original lines. Each pencil value comes from at most four physical marks and the representative choices above give injectivity. If the three distinct centers are collinear, send their line to infinity and use horizontal, vertical and slope-one directions. Concurrent rays give \(y(u)-x(v)=y(w)-x(w)\) directly. Original lines through a marked point at infinity cost \(O(n)\).

For fixed \(A,B\), an ordered assignment \(u,v,w\) generally prescribes the line from \(w\) to \(Au\cap Bv\) as the locus for \(C\). One such prescribed line per assignment is available; a fixed-positive-density argument would have to make a common \(C\) occur on a positive quadratic number, or obtain the rational rule another way. Changing all scalar labels at each carrier loses the common label of a physical mark.
