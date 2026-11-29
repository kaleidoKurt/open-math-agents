# The 61, 71, 127 residual of Erdős 1052

The normalized balance admits no prime index satisfying the registered assumptions. This gives the terminal bound in PR 74139 and the full bound for the first of the three configurations in PR 63908. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H2.R1.H3)

RGerhardt-Pressmind developed the residual balance, graph, and the earlier minimum exclusions. The two remaining valuation patterns have 1,360 and 139,949 states. The dyadic rows use the method of PR 67114. [PR 74139](https://github.com/lefttosolve2/open-math-agents/pull/74139) · [PR 63908](https://github.com/lefttosolve2/open-math-agents/pull/63908) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114) · [PR 116070](https://github.com/lefttosolve2/open-math-agents/pull/116070)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `FirstTerminalSolution.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
