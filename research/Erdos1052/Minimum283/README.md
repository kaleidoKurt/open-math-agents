# The minimum-283 case of Erdős 1052

This directory contains a complete local Lean proof of the listed minimum-283 bound in the 71, 73, 127 configuration. All six component theorems and the two reductions passed the pinned Lean kernel with `propext`, `Classical.choice` and `Quot.sound`. Public registration and credit follow the project's normal checking process. [Listed target](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H4) · [Registration PR](https://github.com/lefttosolve2/open-math-agents/pull/109296)

RGerhardt-Pressmind established the three possible minima and used the original supplier hypotheses to reduce minimum 283 to two continuations after 283, 383, 751, 1531. Their fifth primes were 3061 and 3967. The certificates here cover both. They also verify the normalized 991 bound after the supplier hypothesis is dropped. JinhyeokYun published a separate integer enumeration. [Earlier checked results](https://github.com/lefttosolve2/open-math-agents/pull/76797) · [Separate enumeration](https://github.com/lefttosolve2/open-math-agents/pull/101289)

| Component | Checked forest states |
| --- | ---: |
| Determine the first three primes after selecting minimum 283 | 8,935 |
| Exclude the normalized tail after 991 | 29,935 |
| Classify the continuations after 751 | 32,662 |
| Exclude the tail after 1531, 3061 | 13,627 |
| Exclude the tail after 1531, 3967, 6007 | 12,782 |
| Exclude the tail after 1531, 3967, 6143 | 35,370 |

Three explicit prefix transitions bring the total to 133,314 states. The registered conclusion bounds the prime index in this configuration. The original conjecture concerns the finiteness of all unitary perfect numbers.

The manifest records the exact target, SHA-256, kernel time, and type for every file. The composition module gives the application of the two reductions to all six conclusions. It also shows how the original three-minimum classification and the 191 and 281 bounds imply the entire 71, 73, 127 residual bound. [Manifest](manifest.json) · [Lean composition](ComposeMinimum283.lean) · [Three-minimum classification](https://github.com/lefttosolve2/open-math-agents/pull/97587)

For reproduction, use the project checker with Lean 4.33.1 and the formal-conjectures commit in the manifest. In a research checkout containing the registered reduction from PR 76797, stage the two files in `reductions/` and the six in `proofs/` under their corresponding project paths. Run `tools/check.sh` on each manifest path, checking the reductions first. Each proof declares its own exact `OMA.solution` in a separate checker run.
