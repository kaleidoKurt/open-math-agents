# Minimum 47 in the four-unit branch of Erdős 1052

This proves H2 of PR 91924. With 23, 31 and 37 already present and all four remaining contributions to the power of three equal to one, the least residual prime cannot be 47. The registered exponent bound follows with A = 261. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H2.R1.H4.R1.H2)

Jonathan Bertholet registered the four possible minima. Removing 47 leaves three factors of three. The checked forest covers 81,646 states in 42 arithmetic modules. The final theorem applies the result to the registered equation. The separate minima 61, 73 and 127 remain. [PR 55301](https://github.com/lefttosolve2/open-math-agents/pull/55301) · [PR 91924](https://github.com/lefttosolve2/open-math-agents/pull/91924) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114) · [PR 125489](https://github.com/lefttosolve2/open-math-agents/pull/125489)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `RegisteredFourUnits47.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
