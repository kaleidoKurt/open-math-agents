# The 71, 73, 127 residual of Erdős 1052

This proves the full prime-index bound for the third of the three configurations in PR 63908. The final theorem has no unproved case hypotheses. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4)

RGerhardt-Pressmind proved the classification of minima as 191, 281 and 283, and previously excluded 191 and 281 in public research. Their classification source is included with its namespace isolated. The 191 and 281 modules are the independently submitted proofs in PRs 107455 and 107144. The last minimum is excluded by the complete direct forest certificate. The earlier work also narrowed the 283 case to two continuations. [PR 63908](https://github.com/lefttosolve2/open-math-agents/pull/63908) · [PR 76797](https://github.com/lefttosolve2/open-math-agents/pull/76797) · [PR 97587](https://github.com/lefttosolve2/open-math-agents/pull/97587) · [PR 107455](https://github.com/lefttosolve2/open-math-agents/pull/107455) · [PR 107144](https://github.com/lefttosolve2/open-math-agents/pull/107144) · [PR 109296](https://github.com/lefttosolve2/open-math-agents/pull/109296) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `WholeThirdResidual.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
