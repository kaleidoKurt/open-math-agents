#!/usr/bin/env python3
"""Reproduce the odd congruent-number Coates–Wiles step with Lean 4.33.1.

Run with Python 3, the event's existing built formal-conjectures checkout at
9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its pinned Mathlib cache:
  python3 BSDOddCoatesWilesReplay.py --formal-conjectures /path/to/formal-conjectures
Supply --lean /path/to/lean if it is outside PATH. The script restores checked
sources by immutable Git blob, compiles the original arguments and prints both
axiom audits. The first run writes a reusable proof cache. --sources-only
verifies and materializes the sources without starting any Lean compilation.

The even Kummer and class-field work is by @ysanatomic, @b-ionut-r,
@fullstackzach, @wezn, Naganori Yamaguchi and the cited contributors. Both
manifests record individual PR credits. Full license and source notices remain
inside the original Lean files. The odd analytic and algebraic comparison is
by @kaleidoKurt, with the upstream sources attributed in those proofs. This is
a supporting artifact for PR 128527, outside the competition's one-file PR format.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from urllib.request import Request, urlopen

INDEPENDENT_SOURCES = {'odd-reduction.lean': ('lefttosolve2',
                        'f0cb75eba301edd06f2819f448c291effb0969d8',
                        'reductions/CongruentNumber.Tunnell_odd.R2.lean',
                        '40c74044b5a0f8ae35251406d733e11f3acfe16a'),
 'odd-period-reduction.lean': ('kaleidoKurt',
                               '6da3f9f637fbacca0f1739024c50564ed5cf9482',
                               'reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean',
                               '6eedae810011f265de2494782212f6151a2ce18c'),
 'odd-universal-units.lean': ('kaleidoKurt',
                              '76f6948cffdcf5550c291c943d887327a8bea834',
                              'support/BSDOddCMUniversalUnits.lean',
                              '3ebeea86d2bc936f5b52549f5f83ea2b2341b307'),
 'odd-child-1.lean': ('kaleidoKurt',
                      'cd939dd75d8eba92da950069543bb1b8be8b8591',
                      'proofs/CongruentNumber.Tunnell_odd.R2.H1.R1.H1.lean',
                      'a5bd17a5274e9879e4cb74d88d4cb3f4c43291e3'),
 'odd-child-2.lean': ('kaleidoKurt',
                      'bea7d78270567b6ae95fb51ecbe44bec2aa25cf1',
                      'proofs/CongruentNumber.Tunnell_odd.R2.H1.R1.H2.lean',
                      'bf380f4b2470f72b537528f926257df3b5cea9a5')}

LOCAL_SOURCES = {
'BSDOddCMAnalyticTypes': r"""module
public import Mathlib
public import FormalConjectures.Wikipedia.CongruentNumber
public import FormalConjectures.Wikipedia.HasseWeil

@[expose] public section
namespace BSDOddCMAnalyticTypes
open Complex Set MeasureTheory
open scoped ComplexConjugate Classical
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n →
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  ∃ L : ℂ→ℂ, (∀ s, AnalyticAt ℂ L s) ∧ (∀ s : ℂ, 2<s.re → L s=E.LSeries s) ∧
    ∃ z:ℤ, 4*L 1=(z:ℂ)*(((∫ x in Set.Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ)

/-- The actual registered series evaluates the Gaussian zeta trace, with
bad Euler factors included in the comparison with the quadratic twist. -/
def H2 : Prop :=
  ∀ (n:ℕ) (hn:0<n), Squarefree n → Odd n →
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  let E : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
  ∀ L:ℂ→ℂ, (∀ s, AnalyticAt ℂ L s) → (∀ s : ℂ, 2<s.re → L s=E.LSeries s) →
    (a^2-a)*L 1=U

end BSDOddCMAnalyticTypes
""",
'BSDOddCMPortableStitch': r"""import BSDKumStatement
import BSDCFStatement
import BSDOddCMUniversalUnits
import OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H1_R1

/-! An infinite-order point rules out the nonzero rational period coefficient
for every odd squarefree index greater than one. This bridge uses the original
Kummer-depth and one-prime reciprocity statements of @ysanatomic's even
Tunnell reduction, followed by the odd elliptic-unit and residue calculations. -/
namespace BSDOddCMPortableStitch

set_option maxHeartbeats 1800000 in
theorem exclude : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 → OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 → BSDOddCMProduction.Tower.H2 := by
  intro geometric reciprocity
  refine fun n hn M h₁ h₂ P hP => ?_
  obtain ⟨B,hB⟩:=geometric n hn M h₁ h₂ P hP
  refine ⟨B,?_⟩
  intro p hp hb hm hg q hq witness
  obtain ⟨hT,w,z,hz,he,a,b,⟨u,u₀,hu,h₀,hspan⟩,upper⟩:=witness
  obtain ⟨r,h,hd,v,N,hfield,hN,g,fd,ab,complex,unramified,obstruct⟩:=
    hB p hp hb hm hg q hq hT w z hz he
  obtain ⟨h',x,hx⟩:=upper r
  exact obstruct x b u u₀ (hx ▸ hu) h₀ hspan (@reciprocity _ N _ hd hfield hN g fd ab v complex unramified x)

set_option maxHeartbeats 1800000 in
theorem obstruction (geometric : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1) (reciprocity : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2) : OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H3 := by
  intro n hn hs ho _
  exact BSDOddCMProduction.rational_period_obstruction (exclude geometric reciprocity)
    n (by omega) ⟨hs,ho,hn⟩

theorem odd_coates (period : OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H1) (trace : OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H2)
    (geometric : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1) (reciprocity : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2) : OMA.R_CongruentNumber_Tunnell_odd_R2.H1 :=
  OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.main period trace (obstruction geometric reciprocity)

end BSDOddCMPortableStitch
#print axioms BSDOddCMPortableStitch.odd_coates
""",
'BSDOddCoatesWiles': r"""import BSDEllipticKummerDepth
import BSDGlobalClassFieldUnits
import BSDOddCMCheckedPeriod
import BSDOddCMCheckedTrace
import BSDOddCMPortableStitch

/-! For every odd squarefree n congruent to one or three modulo eight, if the
congruent-number elliptic curve has a rational point of infinite order, its
registered Hasse–Weil L-series has an analytic continuation vanishing at one.
The Gaussian Kummer and class-field arguments use the attributed merged
even-Tunnell tree. The odd trace, period, and elliptic-unit comparison are
proved in the companion sources. -/
namespace BSDOddCoatesWiles

theorem rational_trace_obstruction : OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H3 :=
  BSDOddCMPortableStitch.obstruction BSDEllipticKummerDepth.kummer_depth
    BSDGlobalClassFieldUnits.one_prime_norm

theorem odd_registered : OMA.R_CongruentNumber_Tunnell_odd_R2.H1 :=
  OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.main BSDOddCMCheckedPeriod.proved
    BSDOddCMCheckedTrace.proved rational_trace_obstruction

end BSDOddCoatesWiles
#print axioms BSDOddCoatesWiles.rational_trace_obstruction
#print axioms BSDOddCoatesWiles.odd_registered
""",
}

RECIPES = {
'replay_class_field.py': r'''"""Replay the immutable, published class-field proof on the shared mathematical pin.

The public manifest is in prerequisite-first mathematical order, but a leaf's
Lean source imports the reduction that defines its goal. Build those statement
modules first, replay the leaves, and then apply the reduction theorems.
Use --fetch once if the original source cache needs restoring. Use no argument
for an offline, restartable pinned check, or --generate for just the source.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

source = Path(os.environ["LTS_REPLAY_SOURCES"])
output = Path(os.environ["LTS_CLASSFIELD_CACHE"])
output.mkdir(exist_ok=True)
manifest = json.loads(Path(__file__).with_name("BSDGlobalClassFieldManifest.json").read_text())
base = manifest["root"]
rows = manifest["order"]

def git_blob(contents):
    return hashlib.sha1(b"blob "+str(len(contents)).encode()+b"\x00"+contents).hexdigest()


if "--fetch" in sys.argv:
    from urllib.request import Request, urlopen
    source.mkdir(parents=True,exist_ok=True)
    origin = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + manifest["main"] + "/"
    def restore(row):
        target = source / Path(row["path"]).name
        if target.exists():
            assert git_blob(target.read_bytes()) == row["blob"], str(target)
        else:
            rq = Request(origin+row["path"], headers={"User-Agent":"OpenAI File Downloader, XaiImageApiFetch/1.0"})
            with urlopen(rq,timeout=45) as resp:
                contents = resp.read()
            assert git_blob(contents) == row["blob"], row["path"]
            target.write_bytes(contents)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(restore,rows+[manifest["root_definition"]]))
    print("51 original upstream Git objects verified.")
    sys.exit(0)
modules = {}
prerequisites = {}
decl = {}
texts = {}
proof_copies = {}
legacy_modules = set()


def emit(module, contents, dependencies):
    contents = contents.rstrip() + "\n"
    destination = output / (module + ".lean")
    if not destination.exists() or destination.read_text() != contents:
        destination.write_text(contents)
    prerequisites[module] = dependencies
    texts[module] = contents


def lean_namespace(identifier):
    return "OMA.R_" + identifier.replace(".", "_")


def upstream(row):
    contents = (source / Path(row["path"]).name).read_bytes()
    assert git_blob(contents) == row["blob"]
    return re.sub(r"^import .*$", "", contents.decode(), flags=re.M).lstrip()


stmt = base.rsplit(".", 1)[0]
original = (source / (stmt + ".lean")).read_text()
assert git_blob(original.encode()) == manifest["root_definition"]["blob"]
start = original.index("def H2 : Prop")
end = original.index("theorem main", start)
body = original[start:end].split("set_option")[0].rstrip()
root_declaration = lean_namespace(stmt) + ".H2"
emit("BSDCFStatement", "module\npublic import Mathlib\n\n@[expose] public section\nnamespace " + lean_namespace(stmt)
     + "\nopen NumberField IsDedekindDomain\nopen scoped Classical NumberField\n"
     + body + "\nend " + lean_namespace(stmt), [])
modules[stmt] = "BSDCFStatement"

# The original authors copy several earlier helper libraries verbatim across
# submissions. Each file's own namespace retains all internal references.
for row in sorted(rows, key=lambda row: len(Path(row["path"]).stem)):
    identifier = Path(row["path"]).stem
    reduction = row["path"].startswith("reductions/")
    owner = identifier.rsplit(".", 1)[0] if not reduction else identifier.rsplit(".", 2)[0]
    dependency = modules[owner]
    suffix = identifier[len(base):].replace(".", "")
    module = "BSDCF" + suffix
    modules[identifier] = module
    text = upstream(row)
    owner_path = lean_namespace(owner)
    # Outside references into the parent reduction keep their original types.
    if dependency != "BSDCFStatement":
        text = re.sub(r'(?<![\w.])' + re.escape(owner_path) + r'(?=\.|\s|$)',
                      "_root_." + dependency + "." + owner_path, text)
    statement = owner_path + "." + identifier.rsplit(".", 1)[-1]
    if dependency != "BSDCFStatement":
        statement = "_root_." + dependency + "." + statement
    imports = [dependency]
    if not reduction:
        # A repeated proof of an identical proposition reaches the kernel as
        # an ordinary exact application, independently checking definitional equality.
        key = hashlib.sha256(text.replace(statement, "LEAFTYPE").encode()).hexdigest()
        if key in proof_copies:
            previous = proof_copies[key]
            imports.append(previous)
            text = "theorem OMA.solution : " + statement + " := " + previous + ".OMA.solution"
        else:
            proof_copies[key] = module
    header = "\n".join("import " + name for name in imports)
    credit = "/- Upstream " + row["path"] + ", blob " + row["blob"] + ". -/"
    if reduction:
        header = "\n".join("public import " + name for name in imports)
        emit(module, "module\n" + header + "\n\n@[expose] public section\n" + credit + "\nnamespace " + module + "\n" + text
             + "\nend " + module, imports)
    else:
        # Module-private copied libraries preserve original root-qualified names.
        # Only the shell theorem is exported, with its own unique public name.
        # This also supports upstream files with implicit EOF-closing sections.
        if ("structure Representative (T : FrobeniusFixedFieldTower D) where" in text
                or legacy_modules.intersection(imports)):
            # The original #48288 source defines dependent structures whose
            # runtime types require the original (legacy) compilation mode.
            # Its only consumer before the final theorem is a one-line alias.
            legacy_modules.add(module)
            text = text.replace("theorem OMA.solution", "theorem " + module + ".OMA.solution")
            emit(module, header + "\n\n" + credit + "\n" + text, imports)
            continue
        text = text.replace("theorem OMA.solution", "public theorem " + module + ".OMA.solution")
        if "DiscreteNthRootsSubgroup.instTopologicalSpaceSubtypeUnitsMemSubgroup" in text:
            for cls in ("TopologicalSpace", "DiscreteTopology"):
                text = text.replace("instance : " + cls + " (DiscreteNthRootsSubgroup L n)",
                                    "instance inst" + cls + "SubtypeUnitsMemSubgroup : " + cls
                                    + " (DiscreteNthRootsSubgroup L n)")
        if "principalUnitsCorrectionProduct_div_sub_one_mem" in text:
            text = text.replace("simp [div_eq_mul_inv, mul_assoc, mul_comm]\n      rw [hEq]",
                                "simp only [div_eq_mul_inv]; ac_rfl\n      rw [hEq]")
        header = "\n".join("public import " + name for name in imports)
        emit(module, "module\n" + header + "\n\n" + credit + "\n" + text, imports)

last = "BSDGlobalClassFieldUnits"
leaf_modules = [modules[Path(r["path"]).stem] for r in rows if r["path"].startswith("proofs/")]
tree = ["import " + leaf for leaf in leaf_modules]
tree += ["", "/-! Unconditional one-prime norm theorem, by composing published reductions and proofs.",
         "Proofs and reductions by @ysanatomic, @b-ionut-r, @fullstackzach and @wezn.",
         "The original sources credit Naganori Yamaguchi and retain the Apache 2.0 notices",
         "of the ClassFieldTheory library. The accompanying BSDGlobalClassFieldManifest.json",
         "records all 50 source paths, immutable Git objects, and pull request credits. -/",
         "namespace BSDGlobalClassFieldUnits"]
for row in rows:
    identifier = Path(row["path"]).stem
    module = modules[identifier]
    if row["path"].startswith("proofs/"):
        decl[identifier] = module + ".OMA.solution"
        continue
    parent = identifier.rsplit(".", 1)[0]
    args = [decl[identifier + ".H" + str(i)] for i in range(1, 10)
            if identifier + ".H" + str(i) in decl]
    assert args
    proof = module + "." + lean_namespace(identifier) + ".main " + " ".join(args)
    if parent == base:
        tree += ["theorem one_prime_norm : " + root_declaration + " := " + proof]
    else:
        owner, child = parent.rsplit(".",1)
        ty = modules[owner] + "." + lean_namespace(owner) + "." + child
        tree += ["private theorem x" + module + " : " + ty + " := " + proof]
    decl[parent] = "x" + module
tree += ["end BSDGlobalClassFieldUnits", "#print axioms BSDGlobalClassFieldUnits.one_prime_norm"]
emit(last, "\n".join(tree), leaf_modules)

if "--generate" in sys.argv:
    print(f"{len(prerequisites)} modules, {len(leaf_modules)} leaf theorems, {len(proof_copies)} different proofs")
    sys.exit(0)

env = dict(os.environ, LEAN_PATH=str(output)+os.pathsep+os.environ["LTS_REPLAY_PIN_PATH"])
exe = os.environ["LTS_REPLAY_LEAN"]
done, running, failed = set(), {}, set()
keys = {}


def check(module):
    log = output / (module + ".log")
    sig = hashlib.sha256((texts[module] + repr([keys[d] for d in prerequisites[module]])).encode()).hexdigest()
    keys[module] = sig
    marker = output / (module + ".success")
    obj = output / (module + ".olean")
    if marker.is_file() and marker.read_text() == sig and obj.is_file():
        return True
    print("checking", module, flush=True)
    start = time.monotonic()
    with log.open("w") as handle:
        ret = subprocess.run([exe, "-o", obj.name, module + ".lean"], cwd=output, env=env,
                             stdout=handle, stderr=subprocess.STDOUT).returncode
    if ret == 0:
        marker.write_text(sig)
    print("passed" if ret == 0 else "FAILED", module, round(time.monotonic()-start), flush=True)
    return ret == 0


with ThreadPoolExecutor(max_workers=2) as pool:
    while True:
        for module, deps in prerequisites.items():
            if len(running) >= 2:
                break
            if module not in done | failed | set(running.values()) and all(d in done for d in deps):
                running[pool.submit(check, module)] = module
        if not running:
            break
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for job in finished:
            module = running.pop(job)
            (done if job.result() else failed).add(module)
print("successful", len(done), "failed", sorted(failed), flush=True)
if last in done:
    print((output / (last + ".log")).read_text())
sys.exit(last not in done)
''',
'BSDGlobalClassFieldManifest.json': r"""{
 "main": "f0cb75eba301edd06f2819f448c291effb0969d8",
 "root": "CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2",
 "order": [
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean",
   "size": 8352,
   "blob": "146dfa2c8285fec0848fc03125347968ffa8b595",
   "end": [
    "  \u00b7 intro x",
    "    rw [nrm_apply, nrm_apply, map_prod]",
    "    simp only [hj]"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44209,
     "author": "fullstackzach"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.lean",
   "size": 407483,
   "blob": "3d4f0e7adf26eff071dc40413b13fe0e09ddd2b8",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44320,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean",
   "size": 457021,
   "blob": "7bb7f71caf80f6418cfb4dac1a418fcb94c9c121",
   "end": [
    "end TunnellFiniteSupport",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := TunnellFiniteSupport.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44327,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.lean",
   "size": 465902,
   "blob": "4fc79736b9e781170ae4ec74f89eb3ba6a3e685c",
   "end": [
    "end TunnellDirectIntegralLocal",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := TunnellDirectIntegralLocal.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48249,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H2.lean",
   "size": 453476,
   "blob": "f56f9d84fe2da2a0f92acd59d878b7b9f5dab947",
   "end": [
    "end TunnellRestrictedAssembly",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := TunnellRestrictedAssembly.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48258,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H3.lean",
   "size": 474395,
   "blob": "137036ec952447d87a2dbcbd386b88d7c682dda6",
   "end": [
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by",
    "  intro F _ _ _ _ Y _ _ _ _ _",
    "  exact TunnellLocalCyclicNormIndex.result F F Y"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48269,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.lean",
   "size": 492450,
   "blob": "433082c642df975ade0cf31fbde1f6b9d18db30a",
   "end": [
    "end TunnellFieldNormPlaces",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := TunnellFieldNormPlaces.places"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48282,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.R1.lean",
   "size": 17682,
   "blob": "daf6dbe10bbbbc48afd8e5f52050d68a2b00ef20",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.deriveSupportedNormLocalDegrees (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.deriveUnramifiedTensorAssembly v1 v2) (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.deriveSupportedCompletionNormIndex v3 v4))",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44334,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean",
   "size": 28594,
   "blob": "dfb616ab2a765e4c4ca0ef9d3b861ec61627d8d5",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.deriveSupportedIdeleClasses v2.1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.deriveSupportedIdeleHerbrand v1 v2.2 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.deriveSupportedClassLocalFactors v3 v4)))",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37130,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean",
   "size": 461239,
   "blob": "d507f29c2a42624fd7f077cc9d043cde9b0b0867",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result, TunnellGroupedPart3.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37135,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.lean",
   "size": 515425,
   "blob": "0003fd35edbbb740b2e41d378fa91d4feeb58ee1",
   "end": [
    "end",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 :=",
    "  (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.main TunnellCompactLeaf.p1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.main (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.main TunnellCompactLeaf.p4 TunnellCompactLeaf.p5) TunnellCompactLeaf.p6))"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44339,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.lean",
   "size": 146789,
   "blob": "926f04fa3253bc09c9db64da23325e6f70852686",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44348,
     "author": "ysanatomic"
    },
    {
     "pr": 63931,
     "author": "wezn"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.lean",
   "size": 494592,
   "blob": "4c53195a4645578f2a3fa86ca281bf31e4317336",
   "end": [
    "end TunnellDetectNorms",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := TunnellDetectNorms.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44353,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean",
   "size": 518119,
   "blob": "5896c96d4fb1717dc7c9725eefb8dc579afc8021",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44360,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean",
   "size": 25805,
   "blob": "ae6bd3d02f565ee70fa9f51501ab15ec488278a3",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.deriveAuxiliarySplitPrimes v2.1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.deriveLocalUnitApproximation (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.deriveCyclicRadicalLocalization v1 v2.2) (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.deriveKummerLocalRootDetection v4.1 v3)) v4.2)",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37140,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.lean",
   "size": 486740,
   "blob": "8e21b3ce30038924919dc1a7c223b65ef450ec6e",
   "end": [
    "end TunnellKummerLocal",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := TunnellKummerLocal.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37203,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean",
   "size": 46521,
   "blob": "df98ac67e5b5bcada8269397d8e7535b440a0e49",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.deriveCyclicClassFormation v1 v2.1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.deriveKummerPrimeNorm (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.deriveKummerSUnitPowerIndex v2.2.1 v2.2.2 v3) v4))",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32552,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.lean",
   "size": 473238,
   "blob": "6edbe95a49b90d0381c93a7dc4f2b6136cad88d5",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result, TunnellGroupedPart3.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44371,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.lean",
   "size": 517572,
   "blob": "ab9dcf0956ade1c75c1a6b43de353aae1b9d6937",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44382,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.lean",
   "size": 309193,
   "blob": "5b582fc5045e50349aac6f13429ac63fcf43a285",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result, TunnellGroupedPart3.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44392,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.lean",
   "size": 26237,
   "blob": "887f40c0c1bbba8b6e4938a846d14ce836b413c7",
   "end": [
    "  fun v1 v2 v3 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.deriveRationalRayNormComparison (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.deriveRationalPrimeNormImages v3.1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.deriveRationalIdelicPrimeRange v3.2.1 v2.1 v1.1 v1.2.1) v1.2.2 v2.2) v3.2.2)",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37209,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean",
   "size": 146549,
   "blob": "7e10f51eadc9457ab87cf37a718f14c1101a1e01",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := TunnellPositiveLiftActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48278,
     "author": "b-ionut-r"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean",
   "size": 365825,
   "blob": "d6198c494f70a75f21a20f2d7b712bf6a2f3d226",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := TunnellPositiveCorrectionActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48283,
     "author": "b-ionut-r"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean",
   "size": 514324,
   "blob": "044a58b7df19a01682ab613f7218280480cf7c11",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := TunnellFiniteCoboundaryActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48288,
     "author": "b-ionut-r"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
   "size": 6907,
   "blob": "cbf18b70d8c198e7d89812111365990f1edff28d",
   "end": [
    "  exact hr s x \u27e8n,F,b,a,de,sh,tb,va,th\u27e9",
    "",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44400,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.lean",
   "size": 516405,
   "blob": "d3ca1cee31861eff2264a75e4edeee476eecd078",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := TunnellFrobeniusCyclic.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44410,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean",
   "size": 299120,
   "blob": "cd3d093e9aeb0c87de0e7896807255f200ecc80c",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := TunnellCoreConditional.receiver"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44421,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean",
   "size": 9643,
   "blob": "ba33ffadca0749a40ef0e991eab0f9a894cc839a",
   "end": [
    "  exact good p comm",
    "",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37212,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.lean",
   "size": 507981,
   "blob": "09f69897233101ce2e7853fbb9cf44aea1766cb8",
   "end": [
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 :=",
    "  TunnellTensorClassRealization.of_tate TunnellAdeleScalarExtension.actual",
    "    (TunnellTensorTateReceiver.actual TunnellAdeleScalarExtension.actual)"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37149,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.lean",
   "size": 33769,
   "blob": "02de6b39f237d66786dda673986e64f0bb1cb872",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37154,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean",
   "size": 30779,
   "blob": "f7ef258a091641c7c538e4c8b661ecf10592ca7a",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.deriveRationalProcyclicNorms v1 (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.deriveGlobalCompatibleNorms v2 v3 v4.1 v4.2))",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32560,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.lean",
   "size": 412127,
   "blob": "565ee453d5a277393547573d9fa2aa131a9f74d2",
   "end": [
    "end TunnellInjectionValuation",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := TunnellInjectionValuation.law"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44429,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.lean",
   "size": 514519,
   "blob": "eaf1636ea060b32e28924ba0b355bed1da3b7ead",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := TunnellCandidatePrime.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44438,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H3.lean",
   "size": 495143,
   "blob": "7731b3d4eac27f07ea142eb8066d6fee4d3ae1a7",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := TunnellCandidateDescent.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44445,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.lean",
   "size": 4872,
   "blob": "93b965208ac568e8df373879d61f20433ca80643",
   "end": [
    "  exact (lattice D N).1",
    "",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37158,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.lean",
   "size": 517951,
   "blob": "170a4eadcfe68f0ea91884e78d2dd733d1cc2a7e",
   "end": [
    "  refine \u27e8TunnellCompletionTate.actual,?_\u27e9",
    "  intro F _ _ w k Y _ _ _ _ _",
    "  exact TunnellLocalCyclicNormIndex.result k k Y"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44454,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1.lean",
   "size": 146549,
   "blob": "8ae35340e991bff0cd8834c492a215979ac07ebb",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := TunnellPositiveLiftActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48359,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.lean",
   "size": 365825,
   "blob": "be94e700dbc59fae4b7aa7f4fb3a47b6afc37c91",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := TunnellPositiveCorrectionActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48374,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H3.lean",
   "size": 514324,
   "blob": "c6b7ed798d9e719fe8a48a5b0e3cf77f9a85cedc",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := TunnellFiniteCoboundaryActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 48391,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H4.lean",
   "size": 516423,
   "blob": "f2356e80a086ffd272cb3b09b4dc70834d0c1ef4",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := TunnellFrobeniusCyclic.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 49404,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.lean",
   "size": 24618,
   "blob": "2cfcf75e42fa49ecc856542e77db60906f46e9b2",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.deriveCompletionNormalizedFamily (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.deriveCompletionPositiveEvaluation v1 v2 v3) v4)",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44461,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.lean",
   "size": 304966,
   "blob": "8034ced44409ca0696080fe064783ac8278f2d8c",
   "end": [
    "end",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := TunnellLocalNormalizedCriterionActual.actual"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44467,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H4.lean",
   "size": 400192,
   "blob": "3d10730c22e4c7c0b2bbb45c903efc89320eb194",
   "end": [
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 :=",
    "  \u27e8TunnellGroupedPart1.result, TunnellGroupedPart2.result\u27e9"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44475,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean",
   "size": 19379,
   "blob": "632af71562cccb2400a90d7230ecba3ba362c44b",
   "end": [
    "  fun v1 v2 v3 v4 =>",
    "    (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.deriveCyclicNormWitness (OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.deriveCompletionNormWitness v4.1 v1 v2 v3) v4.2)",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37164,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.lean",
   "size": 91428,
   "blob": "da14271aa15f5ff6d0c95811c5fd07f636e23b96",
   "end": [
    "",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := TunnellKernelJoin.kernel"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37170,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean",
   "size": 4906,
   "blob": "0527e611d6e11e540073870d39614f7607d2fbed",
   "end": [
    "theorem main : H1 \u2192 H2 \u2192 H3 \u2192 OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := fun makeCyclic detect assemble lattice rational => assemble (makeCyclic lattice rational detect.2) detect.1",
    "",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32570,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.lean",
   "size": 487204,
   "blob": "3c3d1086d5fc275e9055b810287d40a48f923b76",
   "end": [
    "end TunnellPrincipalProduct",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := TunnellPrincipalProduct.result"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32574,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean",
   "size": 11036,
   "blob": "f056f118ca2f4f5ebdfc282d9845be5b1d4bf4f2",
   "end": [
    "",
    "theorem main : H1 \u2192 H2 \u2192 H3 \u2192 H4 \u2192 OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun a b c d => fromProduct a (product b c d)",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 28654,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean",
   "size": 401757,
   "blob": "12fd0be9c79e2e3862d447727fd9a150c3a5a596",
   "end": [
    "end TunnellCompletionUnits",
    "",
    "theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := TunnellCompletionUnits.direct"
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8922,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean",
   "size": 2766,
   "blob": "603e073ec76e791b9bb9d2ce9aeb78e30d1aa212",
   "end": [
    "",
    "end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1",
    ""
   ],
   "untrusted": [],
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8498,
     "author": "ysanatomic"
    }
   ]
  }
 ],
 "root_definition": {
  "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean",
  "blob": "2ee072f69e7fbf1f1b5ea32ba57b6663ef90c7a6",
  "size": 4056,
  "merged_pr_credits": [
   {
    "pr": 8497,
    "author": "ysanatomic"
   }
  ]
 }
}
""",
'replay_kummer.py': r'''"""Replay the immutable, published elliptic Kummer-depth proof on the shared mathematical pin.

The public manifest is in prerequisite-first mathematical order, but a leaf's
Lean source imports the reduction that defines its goal. Build those statement
modules first, replay the leaves, and then apply the reduction theorems.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

source = Path(os.environ["LTS_REPLAY_SOURCES"])
output = Path(os.environ["LTS_KUMMER_CACHE"])
output.mkdir(exist_ok=True)
manifest = json.loads(Path(__file__).with_name("BSDEllipticKummerManifest.json").read_text())
base = manifest["root"]
rows = manifest["order"]
def git_blob(contents):
    return hashlib.sha1(b"blob "+str(len(contents)).encode()+b"\x00"+contents).hexdigest()


if "--fetch" in sys.argv:
    from urllib.request import Request, urlopen
    source.mkdir(parents=True,exist_ok=True)
    origin = "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/" + manifest["main"] + "/"
    def restore(row):
        target = source / Path(row["path"]).name
        if target.exists():
            assert git_blob(target.read_bytes()) == row["blob"], str(target)
        else:
            rq = Request(origin+row["path"], headers={"User-Agent":"OpenAI File Downloader, XaiImageApiFetch/1.0"})
            with urlopen(rq,timeout=45) as resp:
                contents = resp.read()
            assert git_blob(contents) == row["blob"], row["path"]
            target.write_bytes(contents)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(restore,rows+[manifest["root_definition"],manifest["auxiliary_arithmetic"]]))
    print(len(rows)+2, "original upstream Git objects verified.")
    sys.exit(0)
modules = {}
prerequisites = {}
decl = {}
texts = {}
proof_copies = {}
legacy_modules = set()


def emit(module, contents, dependencies):
    contents = contents.rstrip() + "\n"
    destination = output / (module + ".lean")
    if not destination.exists() or destination.read_text() != contents:
        destination.write_text(contents)
    prerequisites[module] = dependencies
    texts[module] = contents


def lean_namespace(identifier):
    return "OMA.R_" + identifier.replace(".", "_")


def upstream(row):
    contents = (source / Path(row["path"]).name).read_bytes()
    header = b"blob " + str(len(contents)).encode() + b"\x00"
    assert hashlib.sha1(header + contents).hexdigest() == row["blob"]
    return re.sub(r"^import .*$", "", contents.decode(), flags=re.M).lstrip()


stmt = base.rsplit(".", 1)[0]
original = (source / (stmt + ".lean")).read_text()
start = original.index("def H1 : Prop")
end = original.index("def H2 : Prop", start)
body = original[start:end].split("set_option")[0].rstrip()
root_declaration = lean_namespace(stmt) + ".H1"
emit("BSDKumStatement", "module\npublic import Mathlib\n\n@[expose] public section\nnamespace " + lean_namespace(stmt)
     + "\nopen Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing\nopen scoped Classical NumberField\n"
     + body + "\nend " + lean_namespace(stmt), [])
modules[stmt] = "BSDKumStatement"

auxiliary = upstream(manifest["auxiliary_arithmetic"])
good = auxiliary[auxiliary.index("namespace TunnellCoates"):auxiliary.index("/- # Rational points of infinite order")]
start = auxiliary.index("namespace TunnellCoates", auxiliary.index("The real-period integral"))
end = auxiliary.index("end TunnellCoates", start) + len("end TunnellCoates")
emit("BSDKumEarlyArithmetic", "module\npublic import Mathlib\n\n@[expose] public section\n"
     + "namespace BSDKumEarlyArithmetic\n" + good + auxiliary[start:end] + "\nend BSDKumEarlyArithmetic", [])

# The original authors copy several earlier helper libraries verbatim across
# submissions. Each file's own namespace retains all internal references.
for row in sorted(rows, key=lambda row: len(Path(row["path"]).stem)):
    identifier = Path(row["path"]).stem
    reduction = row["path"].startswith("reductions/")
    owner = identifier.rsplit(".", 1)[0] if not reduction else identifier.rsplit(".", 2)[0]
    dependency = modules[owner]
    suffix = identifier[len(base):].replace(".", "")
    module = "BSDKum" + suffix
    modules[identifier] = module
    text = upstream(row)
    owner_path = lean_namespace(owner)
    if reduction:
        current = lean_namespace(identifier)
        text = text.replace("_root_." + current + ".", "_root_." + module + "." + current + ".")
    # Outside references into the parent reduction keep their original types.
    if dependency != "BSDKumStatement":
        text = text.replace("_root_." + owner_path + ".", "_root_." + dependency + "." + owner_path + ".")
        text = re.sub(r'(?<![\w.])' + re.escape(owner_path) + r'(?=\.|\s|$)',
                      "_root_." + dependency + "." + owner_path, text)
    statement = owner_path + "." + identifier.rsplit(".", 1)[-1]
    if dependency != "BSDKumStatement":
        statement = "_root_." + dependency + "." + statement
    imports = [dependency]
    if not reduction:
        # A repeated proof of an identical proposition reaches the kernel as
        # an ordinary exact application, independently checking definitional equality.
        key = hashlib.sha256(text.replace(statement, "LEAFTYPE").encode()).hexdigest()
        if key in proof_copies:
            previous = proof_copies[key]
            imports.append(previous)
            text = "theorem OMA.solution : " + statement + " := " + previous + ".OMA.solution"
        else:
            proof_copies[key] = module
    header = "\n".join("import " + name for name in imports)
    credit = "/- Upstream " + row["path"] + ", blob " + row["blob"] + ". -/"
    if reduction:
        header = "\n".join("public import " + name for name in imports)
        emit(module, "module\n" + header + "\n\n@[expose] public section\n" + credit + "\nnamespace " + module + "\n" + text
             + "\nend " + module, imports)
    else:
        # Module-private copied libraries preserve original root-qualified names.
        # Only the shell theorem is exported, with its own unique public name.
        # This also supports upstream files with implicit EOF-closing sections.
        if ("structure Representative (T : FrobeniusFixedFieldTower D) where" in text
                or legacy_modules.intersection(imports)):
            # The dependent representatives need the upstream non-module compilation mode.
            # A namespace keeps the class-formation library distinct from the class-field side.
            legacy_modules.add(module)
            for name in ("subgroupOfEquivOfLe", "quotientEquivProdOfLE", "subgroupOf_mono"):
                text = re.sub(r"(?<![\w.])" + name + r"\b", "_root_.Subgroup." + name, text)
            emit(module, header + "\n\nnamespace " + module + "\n" + credit + "\n" + text, imports)
            continue
        text = text.replace("theorem OMA.solution", "public theorem " + module + ".OMA.solution")
        original_names = ("E_discriminant", "E_equation", "E_elliptic", "realPeriod_pos",
                          "realPeriod_eq", "realPeriod_one_pos", "card_points",
                          "ordinary_split_good_prime", "non_anomalous_good_prime")
        if any(re.search(r"(?<![\w.])(?:TunnellCoates\.)?" + name + r"\b", text) for name in original_names):
            imports.append("BSDKumEarlyArithmetic")
            for name in original_names:
                if not re.search(r"\b(?:lemma|theorem) " + name + r"\b", text):
                    text = re.sub(r"(?<![\w.])(?:TunnellCoates\.)?" + name + r"\b",
                                  "BSDKumEarlyArithmetic.TunnellCoates." + name, text)
        if "principalUnitsCorrectionProduct_div_sub_one_mem" in text:
            text = text.replace("simp [div_eq_mul_inv, mul_assoc, mul_comm]\n      rw [hEq]",
                                "simp only [div_eq_mul_inv]; ac_rfl\n      rw [hEq]")
        header = "\n".join("public import " + name for name in imports)
        emit(module, "module\n" + header + "\n\n" + credit + "\n" + text, imports)

last = "BSDEllipticKummerDepth"
leaf_modules = [modules[Path(r["path"]).stem] for r in rows if r["path"].startswith("proofs/")]
tree = ["import " + leaf for leaf in leaf_modules]
tree += ["", "/-! Unconditional Kummer depth theorem, by composing published reductions and proofs.",
         "All mathematical source paths and immutable Git objects are recorded in the replay manifest. -/",
         "namespace BSDEllipticKummerDepth"]
for row in rows:
    identifier = Path(row["path"]).stem
    module = modules[identifier]
    if row["path"].startswith("proofs/"):
        decl[identifier] = module + ".OMA.solution"
        continue
    parent = identifier.rsplit(".", 1)[0]
    args = [decl[identifier + ".H" + str(i)] for i in range(1, 10)
            if identifier + ".H" + str(i) in decl]
    assert args
    proof = module + "." + lean_namespace(identifier) + ".main " + " ".join(args)
    if parent == base:
        tree += ["theorem kummer_depth : " + root_declaration + " := " + proof]
    else:
        owner, child = parent.rsplit(".",1)
        ty = modules[owner] + "." + lean_namespace(owner) + "." + child
        tree += ["private theorem x" + module + " : " + ty + " := " + proof]
    decl[parent] = "x" + module
if base in decl and any(r["path"] == "proofs/"+base+".lean" for r in rows):
    tree += ["theorem kummer_depth : "+root_declaration+" := "+decl[base]]
tree += ["end BSDEllipticKummerDepth", "#print axioms BSDEllipticKummerDepth.kummer_depth"]
emit(last, "\n".join(tree), leaf_modules)

if "--generate" in sys.argv:
    print(f"{len(prerequisites)} modules, {len(leaf_modules)} leaf theorems, {len(proof_copies)} different proofs")
    sys.exit(0)

env = dict(os.environ, LEAN_PATH=str(output)+os.pathsep+os.environ["LTS_REPLAY_PIN_PATH"])
exe = os.environ["LTS_REPLAY_LEAN"]
done, running, failed = set(), {}, set()
keys = {}


def check(module):
    log = output / (module + ".log")
    sig = hashlib.sha256((texts[module] + repr([keys[d] for d in prerequisites[module]])).encode()).hexdigest()
    keys[module] = sig
    marker = output / (module + ".success")
    obj = output / (module + ".olean")
    if marker.is_file() and marker.read_text() == sig and obj.is_file():
        return True
    print("checking", module, flush=True)
    start = time.monotonic()
    with log.open("w") as handle:
        ret = subprocess.run([exe, "-o", obj.name, module + ".lean"], cwd=output, env=env,
                             stdout=handle, stderr=subprocess.STDOUT).returncode
    if ret == 0:
        marker.write_text(sig)
    print("passed" if ret == 0 else "FAILED", module, round(time.monotonic()-start), flush=True)
    return ret == 0


with ThreadPoolExecutor(max_workers=2) as pool:
    while True:
        for module, deps in prerequisites.items():
            if len(running) >= 2:
                break
            if module not in done | failed | set(running.values()) and all(d in done for d in deps):
                running[pool.submit(check, module)] = module
        if not running:
            break
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for job in finished:
            module = running.pop(job)
            (done if job.result() else failed).add(module)
print("successful", len(done), "failed", sorted(failed), flush=True)
if last in done:
    print((output / (last + ".log")).read_text())
sys.exit(last not in done)
''',
'BSDEllipticKummerManifest.json': r"""{
 "root": "CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1",
 "main": "f0cb75eba301edd06f2819f448c291effb0969d8",
 "order": [
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.lean",
   "size": 474336,
   "blob": "ea3f9c73b1e2869e63546498c5b94df74219edb0",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 9142,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean",
   "size": 146585,
   "blob": "9d2c910465e0a3f9203c5e7e3fa94d48989f3f91",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44281,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean",
   "size": 365861,
   "blob": "4309be7b412a799915aad4261e7582ef56c1ab2b",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44284,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.lean",
   "size": 514360,
   "blob": "d989ce33e8e302d9d4415c77598c1ec943b548b8",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44291,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean",
   "size": 6955,
   "blob": "8f36e5002ee63a14fd787dd5e2b39e386a95d905",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37032,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean",
   "size": 516441,
   "blob": "9b02f0e0d455026904c199c0b8057b08e07b0509",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37040,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.lean",
   "size": 300988,
   "blob": "e40dfe0a93551a09b5cf36f5b51d2794c74b111b",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37055,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.lean",
   "size": 97511,
   "blob": "4a6ea649c8703d350de4cd9031f7a0aca57b4d31",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37062,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean",
   "size": 24817,
   "blob": "b94ab2ef8f35cb0705cb70b53f3c4a73d0bb4e7d",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32509,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean",
   "size": 450299,
   "blob": "619cb7787ea27a301212f91730b1a8d2e8cb12b5",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32515,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean",
   "size": 39834,
   "blob": "fb2110aaca627550fef754f53b97ee4b9e02777a",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32523,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean",
   "size": 13256,
   "blob": "07bebebe0d10e501d62f305fb019748fce01d15a",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 28642,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean",
   "size": 1866,
   "blob": "1a4d6f764a6a1d8136971269726e2825572a23da",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 9124,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean",
   "size": 363681,
   "blob": "e769bc2ca285e2340c11e4a4006f1a386e97b82c",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 43867,
     "author": "fullstackzach"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.lean",
   "size": 295377,
   "blob": "acb44b7f1fd79fc3789ca24fea6907be3e6aa365",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44299,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3.lean",
   "size": 468700,
   "blob": "7a367fac2f4b5a1395aa857d3f33f3a72fb6299f",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44305,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4.lean",
   "size": 244683,
   "blob": "d83aa600891cdcbb6e4f98915125d5926b89e52e",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 44310,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean",
   "size": 11955,
   "blob": "7e175ab67968cf640580ca44d447b120996b36c1",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37070,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean",
   "size": 296925,
   "blob": "ede5bf752c6614717cbed2b740c9c8e4ab134fb9",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37078,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.lean",
   "size": 269693,
   "blob": "44d1ef3dba7493ff6f67c3e37f35675e2d7f6bb9",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37122,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.lean",
   "size": 333546,
   "blob": "6185e04d73f44c561b13b50bcbc60df9757d4690",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 37091,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean",
   "size": 32711,
   "blob": "b55cc1cccc32e080b85fb3e23d1d8129577363a1",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32535,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean",
   "size": 347660,
   "blob": "e25225bebadcff6767e7e74d1a32602b48083995",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 32546,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean",
   "size": 21663,
   "blob": "c70132376c3cb524b528480f45a7388c0ec861ca",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 28648,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean",
   "size": 5010,
   "blob": "e9346db364b2dfafaab80db4193bb69a71636dba",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 9020,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean",
   "size": 367838,
   "blob": "0fa45ad8823d12f4d1a4594a62853837a8154ee2",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8807,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean",
   "size": 289944,
   "blob": "7d13b3ada94e0be3683935680b7182d854629d83",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8844,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.lean",
   "size": 3852,
   "blob": "4d1ea9e872622c65b1a53c393aa03aa36ff275ee",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8742,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean",
   "size": 6398,
   "blob": "c1e60c5cc9fddfb6f6cd1e9732b56a49966963d5",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8652,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean",
   "size": 2188,
   "blob": "99695ab23a36661020237217a8fbc30b63657851",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8650,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean",
   "size": 4436,
   "blob": "67ed23b11c356fafa2a8a0c86933c90845c5cc24",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8582,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "proofs/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.lean",
   "size": 9296,
   "blob": "618edba046746c1365a8e1e8cba85d3475aa53f9",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8500,
     "author": "ysanatomic"
    }
   ]
  },
  {
   "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean",
   "size": 4233,
   "blob": "5fef03e19eacd2d5fc8330b7693e489fc14e3121",
   "imports": [
    "OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1",
    "Mathlib"
   ],
   "merged_pr_credits": [
    {
     "pr": 8499,
     "author": "ysanatomic"
    }
   ]
  }
 ],
 "root_definition": {
  "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean",
  "blob": "2ee072f69e7fbf1f1b5ea32ba57b6663ef90c7a6",
  "size": 4056,
  "merged_pr_credits": [
   {
    "pr": 8497,
    "author": "ysanatomic"
   }
  ]
 },
 "auxiliary_arithmetic": {
  "path": "reductions/CongruentNumber.Tunnell_even.R1.H2.R1.lean",
  "size": 38087,
  "blob": "eec4e6d2b295d74d27fa5d4286f594ac66e25007"
 }
}
""",
}

def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\x00' + data).hexdigest()


def write_source(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() or path.read_bytes() != data:
        path.write_bytes(data)


def original(cache, name, entry):
    owner, commit, path, expected = entry
    local = cache / name
    if local.is_file():
        data = local.read_bytes()
    else:
        url = 'https://raw.githubusercontent.com/' + owner + '/open-math-agents/' + commit + '/' + path
        req = Request(url, headers={'User-Agent': 'OpenAI File Downloader, XaiImageApiFetch/1.0'})
        with urlopen(req, timeout=60) as response:
            data = response.read()
        if git_blob(data) != expected:
            raise RuntimeError('Unexpected Git blob at '+path)
        write_source(local, data)
    if git_blob(data) != expected:
        raise RuntimeError('The cached source has changed at '+str(local))
    return data.decode()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--formal-conjectures', type=Path, required=True,
                        help='Existing built formal-conjectures checkout on the event pin')
    parser.add_argument('--lean', default='lean', help='Lean 4.33.1 executable')
    parser.add_argument('--cache', type=Path, default=Path('odd-coates-build'), help='Reusable verifier directory')
    parser.add_argument('--sources-only', action='store_true', help='Verify and prepare sources without starting a Lean compilation')
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error('The requested Lean executable could not be found.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if re.search(r'\bversion 4\.33\.1(?:[ ,)]|$)', version) is None or (fc/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.33.1':
        parser.error('This replay uses the event pin, Lean 4.33.1.')
    print(version, flush=True)
    cache = args.cache.resolve()
    cache.mkdir(parents=True,exist_ok=True)
    def folder(envname, default):
        path = Path(os.environ.get(envname, cache / default)).resolve()
        path.mkdir(parents=True,exist_ok=True)
        return path
    originals = folder('LTS_REPLAY_SOURCES','originals')
    geometry = folder('LTS_KUMMER_CACHE','kummer')
    reciprocity = folder('LTS_CLASSFIELD_CACHE','class-field')
    modules = folder('LTS_COATES_MODULES','modules')
    pin_paths = [fc/'.lake/build/lib/lean', *sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[modules,geometry,reciprocity,*pin_paths])),
               LTS_REPLAY_SOURCES=str(originals),LTS_KUMMER_CACHE=str(geometry),LTS_CLASSFIELD_CACHE=str(reciprocity),
               LTS_REPLAY_LEAN=lean,LTS_REPLAY_PIN_PATH=os.pathsep.join(map(str,pin_paths)))
    scripts = cache/'recipes'
    for name, contents in RECIPES.items():
        write_source(scripts/name,contents.encode())
    for name in ('replay_class_field.py','replay_kummer.py'):
        subprocess.run([sys.executable,'-u',str(scripts/name),'--fetch'],check=True,env=env)
        subprocess.run([sys.executable,'-u',str(scripts/name),'--generate' if args.sources_only else '--build'],check=True,env=env)
    original_sources = {name:original(originals,name,entry) for name,entry in INDEPENDENT_SOURCES.items()}
    sources = dict(LOCAL_SOURCES)
    sources['OMAReductions.R_CongruentNumber_Tunnell_odd_R2'] = original_sources['odd-reduction.lean']
    sources['OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H1_R1'] = original_sources['odd-period-reduction.lean']
    sources['BSDOddCMUniversalUnits'] = original_sources['odd-universal-units.lean']
    for k, label in ((1,'Period'), (2,'Trace')):
        name = 'BSDOddCMChecked' + label
        published = original_sources['odd-child-'+str(k)+'.lean']
        body = re.sub(r'(?m)^import [^\n]*\n','',published)
        body = body.replace('theorem OMA.solution :','public theorem '+name+'.proved :')
        body = body.replace('OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H'+str(k),'BSDOddCMAnalyticTypes.H'+str(k))
        sources[name] = 'module\npublic import BSDOddCMAnalyticTypes\n\nnoncomputable section\n' + body + '\nend\n'
    sequence = ['OMAReductions.R_CongruentNumber_Tunnell_odd_R2', 'OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H1_R1',
                'BSDOddCMAnalyticTypes','BSDOddCMCheckedPeriod','BSDOddCMCheckedTrace','BSDOddCMUniversalUnits',
                'BSDOddCMPortableStitch','BSDOddCoatesWiles']
    for module in sequence:
        path = modules / (module.replace('.','/')+'.lean')
        data = sources[module].encode()
        write_source(path,data)
        if args.sources_only:
            print('Source',git_blob(data),module)
            continue
        out = path.with_suffix('.olean')
        log = path.with_suffix('.audit.txt')
        # Hash all earlier originals, both tree manifests, toolchain and this exact module.
        digest = hashlib.sha256((version + ''.join(RECIPES.values()) + ''.join(sources[m] for m in sequence[:sequence.index(module)+1])).encode()).hexdigest()
        marker = path.with_suffix('.verified')
        if not (marker.is_file() and marker.read_text()==digest and out.is_file() and log.is_file()):
            print('Checking',module,flush=True)
            with log.open('w') as handle:
                result = subprocess.run([lean,'-R',str(modules),'-o',str(out),str(path)],env=env,stdout=handle,stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError('Lean failed: '+str(log))
            marker.write_text(digest)
        if module == sequence[-1]:
            result = log.read_text()
            matches = re.findall(r"'BSDOddCoatesWiles\.(?:odd_registered|rational_trace_obstruction)' depends on axioms: \[([^\]]*)\]",result)
            if len(matches)!=2 or any(set(x.replace(' ','').split(',')) != {'propext','Classical.choice','Quot.sound'} for x in matches):
                raise RuntimeError('Unexpected axiom audit at '+str(log))
            print(result.strip())


if __name__ == '__main__':
    run()
