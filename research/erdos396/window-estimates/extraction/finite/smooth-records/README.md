# Testing published consecutive-factor records at width 19

On 29 November 2026 I checked 24 previously untested endpoints arising from seven published runs and ruled out every endpoint. The data include all 150 distinct integers in their windows, complete prime factorizations and recursive primality certificates. The checks compare every prime power in the entire product, including demands shared among several sites.

## Runs of 19 through 24 nonsquarefree integers

Erick Bryce Wong prescribed small prime squares in successive integers, varied the assignments and sieved over the remaining sites. Louis Marmet gives the six exact starts and credits Wong in §2.3. They are upper bounds on the first occurrences. Every site has a verified square prime divisor. The number of width-19 subwindows is $1+2+3+4+5+6=21$. [Marmet, §2.3, printed p. 2](https://arxiv.org/pdf/1210.3829#page=2)

The pair $(u,p)$ in each row certifies all subwindows of its run. Write $a$ for Wong's start. The integer $a+u$ belongs to every subwindow and contains a single copy of the proven prime $p$. For each endpoint $n$, $0\le n-(a+u)\le18<p/2$ and $p^2>2n$. Thus doubling $n$ in base $p$ produces zero carries.

| Run length | $a$ | $u$ | $p$ | Sites per window with $P^+(n-j)>\sqrt{2n}$ | Most individual sites dividing $\binom{2n}{n}$ |
|---:|---:|---:|---:|---:|---:|
| 19 | 31310794237768728712 | 9 | 11993152021 | 9 | 6 |
| 20 | 148372453443663297638331 | 11 | 880789615397 | 12–13 | 2 |
| 21 | 321362101382225854472 | 17 | 140319866327699 | 8–9 | 2 |
| 22 | 213922449434979698424416 | 9 | 1975061550127 | 11–12 | 3 |
| 23 | 687445369966391012821156868 | 15 | 38546817730847 | 14–16 | 3 |
| 24 | 28548715276566524078226797585011 | 8 | 19500383477890121 | 11–12 | 4 |

## Square-root-smooth integers

Amiram Eldar's OEIS A355434 records the first maximal runs of exactly $k$ consecutive integers $m$ satisfying $P^+(m)^2\le m$. The entry supplies starts through $k=17$. The last start is $a=38{,}882{,}519{,}234$. All three width-19 intervals containing that run fail internally at $a+3=227\cdot1063\cdot161137$. To see why, take the first possible endpoint $n=a+16$. Its residues modulo $1063,1063^2,1063^3$ are $13,285960,445493746$, respectively. Each remains below half its modulus when increased by 1 or 2. Also $1063^4>2(n+2)$. All three endpoints supply zero copies of 1063. Individually, seven, seven and eight of the nineteen sites divide their respective binomial coefficients. [Eldar, A355434](https://oeis.org/A355434) · [OEIS primary record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A355/A355434.seq)

## Other source limits

- For an absolute smoothness cutoff of 268, Filip Najman's Theorem 1 gives $f(268)=16$. Every 16-term string starting above 268 contains a prime larger than 268. This rules out 19-term runs in that fixed-prime database at large heights. The variable bound $\sqrt{2n}$ in the present divisibility problem can be much larger. [Najman, *Large strings of consecutive smooth integers*](https://web.math.pmf.unizg.hr/~fnajman/cs.pdf)
- For interval products with few distinct primes, Onno M. Cain reports starting value 374 at width 19, checked only through $10^6$. It ends at 392 and requires 22 powers of 2 while the binomial supplies three. The related Selmer record for $\binom{n}{19}$ with fewer than 19 distinct primes is $n=2099$, which requires 16 and supplies five. [Cain, A325480](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A325/A325480.seq) · [Selmer and T. D. Noe, A005735](https://oeis.org/A005735)
- Jarosław Wróblewski's record table for factorizations exceeding 300 digits has a single run attaining 19 or longer. Batalov's 21- and 22-term entries extend the same 20-term Broadhurst run. The project already certified obstructions there. Jens Kruse Andersen's table at 500 digits or more ends at length 13. [Wróblewski](https://www.math.uni.wroc.pl/~jwr/cons-fac/) · [Andersen](https://primerecords.dk/consecutive_factorizations.htm)
- Balog and Wooley prove arbitrarily long strings with every prime factor at most $n^\epsilon$, using simultaneous cyclotomic factorizations. The theorem gives no published factor table or Kummer certificate for a concrete width-19 endpoint. [Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

## Replay

Run `python3 -I -S -B verify.py` in this directory. It checks all prime labels with elementary Lucas primality certificates and trial division at the leaves. It verifies every site's factorization, Wong's square conditions and Eldar's maximal smooth run. The verifier obtains each valuation of the full window by both the individual factor tables and Legendre's formula, and each binomial valuation by both Kummer carries and Legendre's formula. The final columns give $W/\gcd(W,\binom{2n}{n})$ and its full prime-power decomposition for $W=n(n-1)\cdots(n-18)$. `build.py` optionally regenerates the factor data with SymPy.
