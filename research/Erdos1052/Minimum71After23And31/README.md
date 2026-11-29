# The minimum-71 bound after 23 and 31 in Erdős 1052

This proves the exponent bound with A = 261 in the normalized minimum-71 equation of PR 82796. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H2.R1.H3.R1.H3)

CBaquero separated the least remaining primes 61, 71 and 73. Since 72 uses two of the four factors of three, two residual primes each receive one. The complete finite forest contains 94,704 states. An independent integer replay checks every branch and cutoff. [PR 55301](https://github.com/lefttosolve2/open-math-agents/pull/55301) · [PR 82796](https://github.com/lefttosolve2/open-math-agents/pull/82796) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114) · [PR 106837](https://github.com/lefttosolve2/open-math-agents/pull/106837)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `Pair71Checked.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
