# Wall's number is unique in this family up to a 1,048-digit threshold

Wall's number, $146361946186458562560000$, is the unique unitary perfect number at most $10^{1047}$ in which 5 is the only repeated odd prime. The exact theorem holds below a larger number beginning $2.615097621797763\times10^{1047}$. It includes the proof that Wall's number belongs to the family. Here a prime is repeated when its square divides the number. [Original-number theorem](Family1048.lean) · [Independent check of the statement and its axioms](Family1048Audit.lean)

## Where the cutoff comes from

Let $a$ and $e$ be the exponents of 2 and 5. The case $e=2$ is impossible. The case $e=4$ gives Wall's number. The remaining case that sets the cutoff is $e>4$ with $e\equiv4\pmod8$. Prime divisors forced by $2^a+1$ and their successors exclude the entire interval $42\le a\le420$ for this family. Together with the earlier lower bound of 43 in this exponent class, this gives $a\ge421$. The exponent of 5 is either 556 or at least 628. [Exponent two](FiveSquareFinish.lean) · [Merged exponent-four proof](https://github.com/lefttosolve2/open-math-agents/pull/49216) · [Binary gap](FourBinaryBeyond.lean) · [Branch corollary](FourBinaryFloor421.lean)

At $e=556$, consider the 386-digit integer $Z=(5^{556}+1)/626$. The order of 5 and the unitary divisor equation restrict every prime divisor of $Z$ to 1 modulo 3336. Counting residues requires some of their successors to contribute an extra factor of at least $10^{13}$ to the number, in addition to both prime-power components and the forced primes 157 and 79. Two finite calculations have ordinary Lean kernel certificates. [Proof using the cofactor](Primitive556.md) · [Final multiplier theorem](Primitive556Refined.lean)

For $a\ge421$ the binary contribution is smallest at $a=422$. Inserting that bound yields the following exact threshold. The proof does not require the exponents to be attainable together. [Binary calculation](BinaryFloorMagnitude.lean)

$$
2^{422}\frac{2^{422}+1}{5}\;5^{556}\frac{1+5^{556}}2\;12403\cdot10^{13}.
$$

## Bounds for the other cases

| Exponent of five | Minimum digits of a different member |
| --- | ---: |
| Odd | 2,067 |
| Greater than two and equal to two modulo four | 1,431 |
| Equal to four modulo eight and at least 628 | 1,136 |
| Divisible by eight | 5,863,386 |

The twice-odd bound uses $a\ge421$ and $e\ge842$. The high-power bound uses the registered restriction on the number of factors of two in $e$. [Odd case](OddFiveSizeComplete.lean) · [Twice-odd case](TwiceOddMagnitude.lean) · [Above 556](BinaryFloorMagnitude.lean) · [High powers](HighFiveMagnitude.lean)

At $e=556$ an independent chain argument forces either four distinct simple primes $p$ with $5\mid p+1$ or $a\ge642$. It uses $626\mid 5^{556}+1$ to identify which of the two starting factors can supply a large power of 5. When $a$ is odd and $e>4$ is four modulo eight, another proof forces an additional factor of at least 7,713,979 beyond the two starting factors and 12,403. The general upper bounds on the exponents remain open. [Four suppliers or a larger exponent](Five556Count.lean) · [Chain identity](FiveMirror.lean) · [Additional odd-exponent divisor](OddFourDivisor.lean)

For the fixed-supplier bounds, the smallest admissible split of the two components forces a terminal prime in $\{19,79,199,499,1249,1279,1999\}$. Four explicit disjoint integer sequences meet both exact limiting products when intermediate vertices may be composite. The first composite is 21. This identifies a further use of primality needed to bound all the exponents. The path estimates and arithmetic margins are kernel-checked. The limiting argument and the counterexample are written proofs. [Argument and obstruction](TerminalSpan.md) · [Lean estimates](TerminalSpan.lean)

## Reproduction

Use the pinned dependencies and earlier build steps in the [directory guide](README.md). Compile the two numerical tables, `Primitive556Sieve` and `Primitive556SecondSieve`. Then compile `Primitive556Release`, `Primitive556Refined`, `FourBinaryBeyond`, `FourBinaryFloor421`, `BinaryFloorMagnitude`, `FamilyOtherCases`, `Family1048` and `Family1048Audit`. The single combined proof uses the full odd-exponent sieve in `OddFivePrimeFactors`, which includes the original multiplicative-order lemma. The independent readback checks the literal family, the integer threshold and the three standard axioms.

For the supplementary theorems, check `TwiceOddMagnitude` separately after `SmallBinaryExclusion` and `FiveAdjacent`. Check `FiveMirror`, `Five556Supplier` and `Five556Count` in order. For the odd binary exponent, compile `FourModEight` and `OddFourDivisor`. Earlier arguments and numerical divisors are credited in their source files. They include @adammcarter’s unitary divisor product, the registered work of @PianothShaveck and @b-ionut-r, Graham's prime-chain estimates, and the Cunningham Project's factor tables. [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/) · [Graham's paper](https://doi.org/10.1080/00150517.1989.12429544)
