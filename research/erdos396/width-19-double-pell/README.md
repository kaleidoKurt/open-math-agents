# A two-Pell search for a 19-term central-binomial divisor

All **236,980** distinct endpoints in this search fail even the 18-term divisibility. Consequently none supplies a 19-term descending witness for Erdős #396. These exclusions also rule out a width-19 factorial-square witness for #727 at any corresponding index n−19, since such a witness would imply the descending divisibility at n. Other endpoints remain open. [Erdős #396](https://www.erdosproblems.com/396) · [Erdős #727](https://www.erdosproblems.com/727) · [Factorial-square implication](../square-windows/SquareFourteen.lean)

## What was searched

Take two nonproportional integer polynomials P(t)=At+B and Q(t)=Ct+D, with positive slopes at most 3,000 and AC nonsquare. The gcd of the two coefficients of each polynomial must be squarefree, to normalize common square factors. Each polynomial must take square values at four or more of the 19 offsets from 0 through 18. Count an offset i when P(i), Q(i), or P(i)Q(i) is an integer square, including zero. The third test gives a linear factorization since Q(i)/P(i)=r² implies Q(n)−r²P(n) is a nonzero constant times n−i.

The core contains every integer 19≤n≤10³² at which both polynomials take squares, for every such pair counting at least eleven offsets. The extended search includes every endpoint at least 19 within 18 integers of a core endpoint. Core and extended endpoints are deduplicated. The earlier norm-164 study overlaps a portion of this search. [Earlier norm-164 search](../witness18/pell19/README.md)

| Counted offsets | Pairs of polynomials | Pairs excluded by congruences | Pairs with core endpoints |
| ---: | ---: | ---: | ---: |
| 11 | 1,445 | 1,015 | 412 |
| 12 | 99 | 81 | 18 |
| 13 | 10 | 10 | 0 |

Across all 1,414 eligible single polynomials, the table is exhaustive. Every 13-offset pair is already impossible modulo 25 or 49. The 430 pairs in the last column produce 11,759 distinct core endpoints.

## Why the enumeration is complete

For fixed slope A, the largest of four distinct nonnegative square roots in a 19-position window is at most (18A+9)/6. The extreme roots differ by at least three, while their squares differ by at most 18A. Grouping all squares up to this root bound by their residue modulo A, then placing each four-element block in every possible position in the window, covers every intercept B. There is no separate intercept cutoff.

For a pair, write g=gcd(A,C), h=A/g, k=C/g and K=hD−kB. The simultaneous squares at n satisfy h y²−k x²=K. The least positive unit ε=u+v√(hk) sends (x,y) to (ux+hv y, kv x+uy). The matrix and its inverse have integer entries. Write z=h y+x√(hk), which has norm hK. Change overall sign and multiply by a suitable integer power of ε so that

    √|hK| / √ε ≤ z ≤ √|hK| √ε.

Since x=(z−hK/z)/(2√(hk)), this gives x²≤|K|(u+1)/(2k). The verifier enumerates this full initial range, allows either sign of x and follows both directions of the unit. An overall change of sign allows y to be nonnegative in the initial range. Once |x| exceeds the limit for n≤10³² and the ray increases its magnitude, no later index qualifies. Divisibility of x²−B by A is tested along each ray, so its initial point need not itself give an integral n.

## Replay

From this folder run `python3 -S -B verify.py`. The verifier uses the standard library and writes no files. It regenerates all polynomials and Pell endpoints, all their neighboring windows, and checks a hash of the ordered endpoint list. The compressed certificate assigns an obstruction prime to each endpoint. It contains recursive Lucas primality certificates, with trial division at the leaves. For each of the 236,980 endpoints the verifier independently counts base-p carries in n+n and divides all 18 terms by p to verify the strict deficit. There are **15,930** distinct obstruction primes.

The discovery pass used factorial floor sums for the deficits, positive Pell rays with a larger inverse bound, and a generalized Pell solver for 16 of the pairs. Replay uses the two-sided bound above. Salofe retains credit for the existing 18-term witness. [Salofe’s merged certificate](https://github.com/lefttosolve2/open-math-agents/pull/58665) · [Registered induction step](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H3)
