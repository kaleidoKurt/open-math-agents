# The middle residual of Erdős 1052 outside minimum 383

This proves the listed prime-index bound in the 61, 73, 127 configuration whenever the smallest ordinary prime differs from 383. The minimum-383 bound is a separate hypothesis. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H3.R1.H3)

RGerhardt-Pressmind classified the fourteen possible minima in PR 76219, and narrowed the list to 191, 281 and 383 in later research. This independent calculation treats all thirteen other listed minima, using the dyadic-row technique of PR 67114. [PR 76219](https://github.com/lefttosolve2/open-math-agents/pull/76219) · [PR 96225](https://github.com/lefttosolve2/open-math-agents/pull/96225) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `MiddleOutsideSolution.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
