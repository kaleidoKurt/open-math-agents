# The two-one-one case after 23 and 31 in Erdős 1052

This proves the full exponent bound for the case where one successor has two factors of three and two successors have one each, after cancelling 23 and 31. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H2.R1.H3)

CBaquero registered the reduction to three possible least primes. The classification is drdedge’s proof from PR 117913. The minimum-61 proof is kaleidoKurt’s PR 106837. The minimum-71 and minimum-73 proofs exclude 94,704 and 271,716 arithmetic states respectively. The final theorem applies the registered reduction to all four proofs. [PR 55301](https://github.com/lefttosolve2/open-math-agents/pull/55301) · [PR 82796](https://github.com/lefttosolve2/open-math-agents/pull/82796) · [PR 117913](https://github.com/lefttosolve2/open-math-agents/pull/117913) · [PR 106837](https://github.com/lefttosolve2/open-math-agents/pull/106837) · [PR 67114](https://github.com/lefttosolve2/open-math-agents/pull/67114)

This is a research proof on the author’s fork. Official credit is recorded separately by Left to Solve. The entry point is `Pair23And31.lean`. The source files passed Lean 4.33.1, with the three axioms in the manifest.

To reproduce the check, use the pinned formal-conjectures environment with the registered reduction imports built, as in the project checker. Run `lake env python3 /path/to/check.py /path/to/build` from that environment. The script checks the source digests and compiles all modules in dependency order.
