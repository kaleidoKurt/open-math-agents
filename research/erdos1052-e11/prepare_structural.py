"""Prepare the structural proof from PR 47574 for use alongside the census checker."""
import argparse
from hashlib import sha256
from pathlib import Path
import re


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("structural_proof", type=Path,
                    help="The exact proof file submitted in Left to Solve PR 47574.")
parser.add_argument("build_directory", type=Path)
args = parser.parse_args()
source = args.structural_proof.read_bytes()
if sha256(source).hexdigest() != "7529338a93a25909344a7ebfaeedccda8552c54b38b1e3ba72e7e20f1473610e":
    parser.error("The source differs from the proof checked in PR 47574.")
text = source.decode()
# The two independently usable files give overlapping names to inherited helpers.
for before, after in [("Core243Event", "Structural243Event"), ("Core243Large", "Structural243Large")]:
    text = re.sub(r"\b"+before+r"\b", after, text)
text += "\n#print axioms OMA.solution\n"
output = args.build_directory.resolve() / "CensusStructuralEvidence.lean"
if output.exists() and output.read_text() != text:
    parser.error("Unrelated contents at "+str(output))
output.parent.mkdir(exist_ok=True, parents=True)
output.write_text(text)
print(output)
