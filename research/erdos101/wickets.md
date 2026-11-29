# What a wicket forces on four-point lines

Solymosi's Theorem 2.1 proves that every linear triple system with a fixed positive quadratic edge density contains a wicket, formed by the three rows and two columns of a nine-point array. The dense grid-free construction in arXiv:2010.14469 is by Lior Gishboliner and Asaf Shapira. Their result concerns abstract linear triple systems. [Solymosi](https://arxiv.org/abs/2305.01193), [Gishboliner–Shapira](https://arxiv.org/abs/2010.14469)

## A fourteen-point counterexample to local completion

At heights \(y=0,1\) put the four points with abscissae \(0,1,3,4\). At \(y=2\) use \(0,1,9,10\). Add \((0,5),(1,5)\). The only lines with at least three points are the three rows and the two columns \(x=0,1\), with exactly four points on each. This can be checked without enumerating 91 pairs. A nonhorizontal line through three occupied heights is either vertical or has abscissae affine-linear in the height. For levels \(0,1,2\) the value at 2 must be \(2b-a\) with \(a,b\in\{0,1,3,4\}\); the maximum is 8, and when the result is 0 or 1 the only allowed cases are \(a=b=0\) and \(a=b=1\). For levels \(0,1,5\) or \(0,2,5\) the respective tests are \(5b-4a\in\{0,1\}\) and \(5b-3a\in\{0,2\}\), and for levels \(1,2,5\) it is \(4b-3a\in\{0,1\}\). The listed abscissae in each pair of levels give only the two constant solutions in each case. Independently, exact integer pair enumeration returned those same five lines.

The five carriers realize a wicket, for example with the three missing-column cells \(P_1=(3,0),P_2=(4,1),P_3=(9,2)\). These are noncollinear. A full \(3\times3\) grid in a cap-four set requires six distinct carriers, regardless of how triples are marked. Distinct disjoint rows or columns on the same carrier would put six points on it, and a coincident row and column would put five on it. This set therefore fails every possible completion obtained by changing any of the five choices of three out of four.

## Arbitrarily many common roots and pinned copies

Pick \(r\) new roots generically, avoiding every base secant and avoiding unintended collinear triples with any base or earlier roots. On every root-to-base line add two private points. They can be chosen successively to avoid all other prescribed lines and every other line already spanned by two points. The resulting \(14+29r\) points have cap four. Every base vertex has a four-point spoke to every root. All fourteen base vertices form one common radial transversal, and all thirty pairs from the original five carriers are eligible marks. Yet there is still no \(3\times3\) grid anywhere. Each spoke contains only two points that can occur on another triple carrier, whereas a grid carrier needs three such points.

One can also pin the *same* noncollinear missing triple \(P_1,P_2,P_3\) in arbitrarily many wickets without any complete grid. Take \(m\) generic projective copies of the fourteen-point example that fix these three points, obtaining \(3+11m\) points. For detail, use the three fixed points as coordinate vertices of the projective plane. All other points lie off their three connecting lines, since none of those lines is a triple carrier. Diagonal projectivities fixing the three vertices act transitively on the points off the three connecting lines. Consequently the next copy can avoid all non-forced coincidences and cross-copy collinearities. With two old points and one nonfixed new point the latter has a two-dimensional orbit. With two new points and one nonfixed old point apply the inverse projectivity to the old point. Incidences involving a fixed point and two points of one copy are its existing incidences. A finite union of the resulting proper exceptional algebraic sets, including affine chart exceptions, can be avoided.

A column carrier of any copy must meet the three opposite grid carriers at its three nonprivate row intersection points. Those opposite carriers can only be the three rows of that same copy. Only that copy's two columns meet all three at distinct marked points. A row belonging to another copy can meet at most one of them at its fixed \(P_i\). A grid made exclusively of row carriers is also impossible, since every row meets all other row carriers only at its single fixed \(P_i\), if at all. Thus the same noncollinear triple is the missing column in at least \(m=\Theta(n)\) wickets, without forming any grid. The same spoke-padding procedure can attach arbitrarily many common roots to all base points in these \(m\) copies. The density of four-point lines in these examples tends to zero.

## Positive density forces many wickets

A direct consequence of the counting part of Solymosi's second proof is the following supersaturation statement. Any linear triple system on \(n\) points with at least \(\delta n^2\) edges contains \(\gg_\delta n^4\) distinct wickets, for \(n\) large in terms of \(\delta\). Hence this applies to **every** marking of one triple on each of \(\delta n^2\) four-point lines. The following verifies the counting inference from the paper rather than assuming a supersaturation strengthening of its theorem statement. [Solymosi, §2.2](https://arxiv.org/pdf/2305.01193#page=5)

Pass to the positive-density tripartite and role-separated subfamily used by the paper. Write \(F(x,z)=y\) for the partial completion of an \(XZ\) pair to an original hyperedge, with \(X\) and \(Z\) each split into low- and high-degree-role subparts in a loose triangle. Write \(Y_0,Y_1\) for the disjoint subsets holding the degree-two and degree-one \(Y\) vertices respectively. A native four-tuple \((a,b,c,d)\), in four separate parts \(X_0,X_1,Z_0,Z_1\), records a loose triangle by

\[
 F(b,c)=F(a,d)=e\in Y_0,\qquad F(b,d)=f\in Y_1.
\]

The graph-removal step produces \(\gg_\delta n^3\) native four-tuples. Any three of their entries determine the fourth, by linearity of the original hypergraph. Each native four-tuple therefore yields an edge-disjoint tetrahedron in the 4-partite 3-graph formed by their 3-faces. Hypergraph removal gives \(\gg_\delta n^4\) tetrahedra. Omit the \(O(n^3)\) native ones.

In a remaining tetrahedron \((a,b,c,d)\), the two colors \(e_1=F(b,c)\) and \(e_2=F(a,d)\) in \(Y_0\) differ, since \(F(b,d)=f\in Y_1\) exists. Each required value is supplied by a native face. From the face \(abc\) obtain \(d'\ne d\) with \(F(a,d')=e_1\), and from \(acd\) obtain \(b'\ne b\) with \(F(b',c)=e_2\). The original three row edges

\[
 (b,f,d),\qquad (b',e_2,c),\qquad (a,e_1,d')
\]

are disjoint. The two column edges \((b,e_1,c)\) and \((a,e_2,d)\) each take one point from each row and are disjoint. These five edges form a wicket on nine distinct vertices. It contains all four original core vertices \(a,b,c,d\); a fixed wicket can arise from at most \(9^4\) tetrahedra. This proves the asserted count.

There are at most \(\binom n3\) unordered triples of missing-column points, so at least one is missing from \(\gg_\delta n\) wickets. If no complete collinear \(3\times3\) grid exists anywhere, that triple must be noncollinear. The pinned example shows that this last conclusion alone is compatible with arbitrarily large grid-free cap-four sets and arbitrary prescribed root counts. It does not address the full \(\gg_\delta n^4\) supply of wickets in one positive-density configuration.

## Positive-density pairs of columns and three fixed directions

An ordered pair of four-point column carriers supports at most \(\binom43^2 3!2^3=768\) wickets with those columns. Choose their three column marks, a matching between them, and a third mark on each of the three row carriers. Each row has at most two choices for that mark. The wicket count therefore gives \(\gg_\delta n^4\) ordered pairs of distinct four-point columns that work. There are \(O(n^2)\) four-point lines in total, so \(\gg_\delta n^2\) first columns \(L\) each have \(\gg_\delta n^2\) second columns \(M\). On each such \(L\) fix the same ordered three points \(a_1,a_2,a_3\) by finite pigeonhole. Each of \(\gg_\delta n^2\) second columns then has three distinct points \(b_1,b_2,b_3\) with all three \(a_ib_i\) on four-point row carriers in the original family.

At most \(4(n-1)/3\) second carriers meet \(L\) at a point of the original set. Discard them and send \(L\) to the line at infinity. Each of the remaining \(\gg_\delta n^2\) target lines has its full four finite points. Three have a three-point finite row in the respective fixed direction \(a_i\), since the fourth point on each of those rows is its point at infinity. The conclusion is a positive-density family for the same three directions, with one direction assigned to each of three different marked points. It leaves open whether any missing column is collinear.
