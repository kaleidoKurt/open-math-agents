# A certified four-site witness and two moving-prime failures

The second positive CRT representative on the [193 pullback](./IteratedSplits.md) gives four consecutive self-dividing sites, a descending product, and a squared rising product. Each adjacent site fails at its own prime, so the run has length exactly four. Two other representatives give distinct moving-prime failures at the quartic factor from 193 and the remaining octic factor from 97.

## The sample

Write $D=72502724$, $K=1177191677$, $T=(193v^2-K)/D$, $a=(73T^2-7093)/180$, $m=(a^2-109)/12$, $N=(m^2-73)/24$, and $C(x)=\binom{2x}{x}$. For each requested residue $r$, solve $193v^2\equiv K+Dr\pmod P$, with $P=51840D=3758541212160$. Exhaustive local square roots and the Chinese remainder theorem give the following counts.

| $r$ | Roots modulo $P$ | Pairs $\{v,-v\}$ |
|---:|---:|---:|
| 12709 | 256 | 128 |
| 13211 | 0 | 0 |
| 38629 | 256 | 128 |
| 39131 | 0 | 0 |

For the missing classes, the required square is 2 modulo 5. For either surviving class, modulo $81,5,7,73,79,449$ respectively the roots are $\pm26,\pm1,\pm1,\pm10,\pm33,\pm137$. The roots modulo 512 are $87,169,343,425$ for 12709 and $41,215,297,471$ for 38629. The sign-deduplicated list contains 256 entries in increasing order. Each surviving class alone has least period $P/2$. Their union has least period $P/4$, with 64 representatives after reflection in that smaller period. The ranks below agree under both conventions because the reported $v$ are less than $P/8$. The checker tests all possible prime-divisor reductions of each claimed period. [Full root table, including each reflected representative](./representatives193.csv)

## The positive witness

For $v=17604435241$, $T=824987141860069$ and

$$
N=1679597131414573813851295386982540383627104293065461386892629451826459382504633745121158449737372911281344676515648 .
$$

Put $W=N(N+1)(N+2)(N+3)$. All four $N+i$ divide $C(N+i)$, $W$ divides $C(N+3)$, and $W^2$ divides $C(N-1)$. The four factorizations have 53 distinct primes. For every one the verifier checks both the product and the appropriate Legendre valuation of $C$. [Complete factorization and primality certificates](./sample193-cert.json)

At the left border the prime $5841091478276462910882388688334648224310602073571410154239198775621304697747375079947413$ divides $N-1$. At the right border the prime $211474386620939745095432777305020681033113354416248518360119175401743876907$ divides $N+4$. Both have $p^2>2(N+4)$ and occur only once in the adjoining window. Each border has zero carries at its prime. Both descending width-five extensions have zero carries at the relevant prime and both squared width-five extensions have just one against a demand of two. [Border primality certificates](./border193-cert.json)

## Exact deficient factors

| Rank | $v$ | Site | Factor containing the deficient prime | Prime |
|---:|---:|---:|---|---:|
| 1 | 862402519 | $N+2$ | $a-7$ | 1846793556196595089 |
| 1 | 862402519 | $N+3$ | $a-11$ | 643170232470286579 |
| 4 | 24399255511 | $N+1$ | $H(v)$ dividing a constant times $m-7$ | 3041692522544350924144823 |
| 45 | 328921416361 | $N+3$ | $m+1=(a^2-97)/12$ | 3529834207022986282131542206543 |

Each listed prime divides its site exactly once and contributes zero carries. At rank 1 the two primes are the only defects in the descending and squared products, and the first two individual sites pass every prime. At rank 4, the prime divides both the new 193 factor $H(v)$ and $m-7$. At rank 45 the residual octic gives $m+1=p\cdot26712486217829619518360873395347075564$. Both ranks 4 and 45 have four available levels and zero marks at every level. At 45, $v<p<a/1000$. This is a failure inside the moving range left after the small-prime and upper-prime theorems. The bounded search for this specific defect stopped on certification at rank 45. Partial factorizations at earlier ranks do not assert minimality. [Moving-prime certificates](./residual193-cert.json)

The [standard-library replay](./replay193.py) regenerates the CRT roots, checks the companion CSV against them, proves primality recursively and uses factorial valuations independently of the discovery digit tests. Its elliptic certificates use an affine point of prime order $q>(n^{1/4}+1)^2$ modulo every prime divisor of the candidate $n$, together with Hasse's bound. Its other certificates use Pocklington and trial division. Run `python3 -B replay193.py` in this directory.
