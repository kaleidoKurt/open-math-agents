# First four-term square on the finer progression

For $a=16273+39191040t$, $m=(a^2-14185)/216$, and $N=(m^2-2521)/840$, the first nonnegative parameter satisfying
$$
\bigl(N(N+1)(N+2)(N+3)\bigr)^2\mid\binom{2(N-1)}{N-1}
$$
is **$t=2$**. It gives $a=78{,}398{,}353$, $m=28{,}455{,}100{,}708{,}789$, and square base **$N-1=963{,}919{,}948{,}032{,}528{,}869{,}264{,}099$**.

| Fine parameter $t$ | Certificate |
|---:|---|
| 0 | At 17 the squared window requires four copies and the binomial supplies two. |
| 1 | At 12,101 the squared window requires two copies and the binomial supplies one. |
| 2 | All 31 prime demands pass. At 24,197, 1,351,697 and 12,863,969,579 the demand and supply are both two. |

The standalone certificate proves the four factorizations by multiplication and trial division. It independently computes window and binomial valuations by Legendre’s factorial formula. Run with $\texttt{python3 -I fine_progression.py}$. [Verifier](fine_progression.py)

## Two large-prime failures on the same progression

The finer modulus is 216 times the coarse modulus 181440. The old successful coarse index 6 and the two old adverse indices 7 and 50484 have residues 6, 7 and 156 modulo 216. All three lie outside this progression. Each adverse component nevertheless produces an actual failure here.

| Fine $t$ | Component | Exact cofactor and prime | Verified range |
|---:|---|---|---|
| 8 | $m-1$, at $q=N+3$ | $6372\cdot71{,}428{,}102{,}549$ | $p>10a,\ p^3>2q$ |
| 608905 | $m+108-a$, at $q=N$ | $22608\cdot116{,}615{,}629{,}823{,}739{,}870{,}493$ | $p^2>a^3,\ p^3>2q$ |

In each row the prime occurs once in $q$. The cofactor $b$ satisfies $b^2\equiv144\bmod840$, and the exact remainder test gives $2(q\bmod p^2)<p^2$. Doubling $q$ produces no carry at $p$. At the intended square base $N-1$ the binomial supplies one copy against a demand of two. The verifier proves both primes using Lucas's criterion with base 2 and complete prime factorizations of $p-1$. These are individual failures; the verified square at $t=2$ establishes that the finer progression also contains successful parameters.
