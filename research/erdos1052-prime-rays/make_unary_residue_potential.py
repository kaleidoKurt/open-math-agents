"""Regenerate UnaryResiduePotential.lean beside this script using Python 3.

Place the published UnaryJumpSieve.lean in the same directory and run
python3 make_unary_residue_potential.py. To use another source location, pass
its absolute path or its path relative to this script. No network or packages.
"""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
source = root / (sys.argv[1] if len(sys.argv) > 1 else "UnaryJumpSieve.lean")
data = source.read_bytes()
assert sha256(data).hexdigest() == "c7f154cced4f4d7546cde609c76be1e9cc17645d886adc58d39d8f710a17ae49"
s = data.decode()
tables = s[s.index("private def graphOf"):s.index("private theorem unique_label")]
lifting = s[s.index("theorem lift_trace "):s.index("def rank ")]
lifting = lifting.replace("theorem lift_trace ", "private theorem lift_trace_mod ").replace(
    "p (i+1)+1=multiplier (f i)*p i", "p (i+1)+1 ≡ multiplier (f i)*p i [MOD m]")
lo, hi = lifting.index("    have eq : "), lifting.index("    have congr :=")
lifting = lifting[:lo]+"""    have hs := (step i).symm.add_right (m-1)
    have eq : p (i+1)+1+(m-1)=p (i+1)+m := by omega
    rw [eq] at hs
    change _ = _ at hs
"""+lifting[hi:]
lifting = lifting.replace("rw [congr,eq,", "rw [congr,hs,")
paths = s[s.index("  have allowed (q : ℕ)"):s.index("  obtain ⟨N,T,tpos,per⟩")]
paths = paths.replace("lift_trace ", "lift_trace_mod ").replace(" move)", " (fun i => (move i).of_dvd (by decide)))")
prefix = r'''import UnaryJumpSieve
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Ordinal.Rank

/-! A finite obstruction to arbitrarily long walks with multipliers 8 and 128
at residues coprime to 7·11·13·17·19·127·8191. The first five primes and
their certified rank tables come from UnaryJumpSieve by kaleidoKurt’s team,
following ubuwaits’s work on unary prime paths. The five-prime table
declarations are included below because they are private to the original module.
All graph compression lemmas are imported directly from that module.

The two additional primes force one visit to a forbidden residue on each
of the two remaining cycles. No primality of the vertices themselves is required.
-/


/-! The four label phases of the five-prime 39-vertex graph. -/
namespace UnaryFourLabels
open UnaryJumpSieve

def core : Graph := ⟨4,fun x b =>
  match x,b with
  | 0,true => 0
  | 1,false => 2
  | 2,true => 3
  | 3,false => 1
  | _,_ => 4⟩

private theorem table : ∀ t : Fin 4, ∀ b : Bool, core.edge t b<4 →
    (t.val=0 ∧ b=true ∧ core.edge t b=0) ∨ (t.val=1 ∧ b=false ∧ core.edge t b=2) ∨
    (t.val=2 ∧ b=true ∧ core.edge t b=3) ∨ (t.val=3 ∧ b=false ∧ core.edge t b=1) := by
  decide +kernel

theorem shapes {f : ℕ→Bool} (trace : Traces core f) :
    (∃N,∀i,f (N+i)=true) ∨
    ∃N,∀i,f (N+3*i)=false ∧ f (N+3*i+1)=true ∧ f (N+3*i+2)=false := by
  obtain ⟨x,N,hx⟩ := trace
  have rows (i : ℕ) (hi : N ≤ i) := table ⟨x i,(hx i hi).1⟩ (f i)
    (show core.edge (x i) (f i)<4 by rw [(hx i hi).2];exact (hx _ (by omega)).1)
  have move (i : ℕ) (hi : N ≤ i) :
      (x i=0 → f i=true ∧ x (i+1)=0) ∧ (x i=1 → f i=false ∧ x (i+1)=2) ∧
      (x i=2 → f i=true ∧ x (i+1)=3) ∧ (x i=3 → f i=false ∧ x (i+1)=1) := by
    have cases := rows i hi
    dsimp only at cases
    rw [(hx i hi).2] at cases
    grind
  by_cases zero : x N=0
  · left
    have stay (i) : x (N+i)=0 := by
      induction i with
      | zero => simpa using zero
      | succ i ih => exact ((move (N+i) (by omega)).1 ih).2
    exact ⟨N,fun i => ((move (N+i) (by omega)).1 (stay i)).1⟩
  · right
    have size : x N<4 := (hx N le_rfl).1
    have start : ∃M,N ≤ M ∧ x M=1 := by
      rcases (show x N=1 ∨ x N=2 ∨ x N=3 by omega) with h|h|h
      · exact ⟨N,le_rfl,h⟩
      · have t := ((move N le_rfl).2.2.1 h).2
        exact ⟨N+2,by omega,((move (N+1) (by omega)).2.2.2 t).2⟩
      · exact ⟨N+1,by omega,((move N le_rfl).2.2.2 h).2⟩
    obtain ⟨M,hm,xm⟩ := start
    have block (i : ℕ) (hi : N ≤ i) (one : x i=1) :
        f i=false ∧ f (i+1)=true ∧ f (i+2)=false ∧ x (i+3)=1 := by
      have a := (move i hi).2.1 one
      have b := (move (i+1) (by omega)).2.2.1 a.2
      have c := (move (i+2) (by omega)).2.2.2 b.2
      exact ⟨a.1,b.1,c⟩
    have cycleStart (j) : x (M+3*j)=1 := by
      induction j with
      | zero => simpa using xm
      | succ j ih =>
        have next := (block (M+3*j) (by omega) ih).2.2.2
        simpa only [Nat.mul_succ,Nat.add_assoc] using next
    refine ⟨M,fun i=>?_⟩
    have a := block (M+3*i) (by omega) (cycleStart i)
    exact ⟨a.1,a.2.1,a.2.2.1⟩
end UnaryFourLabels

'''
out = prefix + """namespace UnaryGraph39
open UnaryJumpSieve
set_option maxRecDepth 30000
set_option maxHeartbeats 0

""" + lifting + tables + """private def color (i : ℕ) : ℕ :=
  if i=28 then 1 else if i=18 then 2 else if i=38 then 3 else 0

private theorem color_check : check graph5 UnaryFourLabels.core color 1=true := by decide +kernel

/-- The only recurrent label patterns are constant 7 and rotations of (3,7,3). -/
theorem modular_trace (p : ℕ→ℕ) (f : ℕ→Bool)
    (move : ∀i, p (i+1)+1 ≡ multiplier (f i)*p i [MOD 323323])
    (safe : ∀i,Nat.Coprime (p i) 323323) : Traces UnaryFourLabels.core f := by
""" + paths + """  exact compress color_check path5

end UnaryGraph39
"""
out += r'''
/-! The five-prime sieve of kaleidoKurt's team, continuing ubuwaits's unary-path
analysis, leaves two label cycles. Their return maps are nonzero translations
modulo 127 and 8191 respectively. This rules out every infinite modular walk. -/
namespace UnaryResiduePotential
open UnaryJumpSieve

abbrev modulus : ℕ := 323323*127*8191

private theorem translation_hits {q : ℕ} [Fact q.Prime] (z : ℕ → ZMod q) (d : ZMod q)
    (nonzero : d ≠ 0) (move : ∀i, z (i+1)=z i-d) : ∃i, z i=0 := by
  have orbit (i : ℕ) : z i=z 0-(i:ZMod q)*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [move,ih,Nat.cast_succ]
      ring
  refine ⟨(z 0/d).val,?_⟩
  rw [orbit,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nonzero,sub_self]

/-- No infinite 8/128 walk stays in the units modulo all seven sieve primes. -/
theorem no_infinite_walk (p : ℕ→ℕ) (safe : ∀i, Nat.Coprime (p i) modulus)
    (step : ∀i, p (i+1)+1 ≡ 8*p i [MOD modulus] ∨
      p (i+1)+1 ≡ 128*p i [MOD modulus]) : False := by
  let f (i : ℕ) := decide (p (i+1)+1 ≡ 128*p i [MOD modulus])
  have move (i : ℕ) : p (i+1)+1 ≡ multiplier (f i)*p i [MOD modulus] := by
    by_cases h : p (i+1)+1 ≡ 128*p i [MOD modulus]
    · simp [f,h,multiplier]
    · simpa [f,h,multiplier] using (step i).resolve_right h
  have trace := UnaryGraph39.modular_trace p f
    (fun i => (move i).of_dvd (by decide))
    (fun i => (safe i).of_dvd_right (by decide))
  have localStep (q : ℕ) (qd : q ∣ modulus) (i : ℕ) :
      (p (i+1):ZMod q)+1=(multiplier (f i):ZMod q)*(p i:ZMod q) := by
    have m := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((move i).of_dvd qd)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using m
  have avoids (q : ℕ) (prime : q.Prime) (qd : q ∣ modulus) (i : ℕ) :
      (p i : ZMod q)≠0 := by
    intro zero
    have divides := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp zero) qd
    rw [(safe i).gcd_eq_one] at divides
    exact prime.not_dvd_one divides
  rcases UnaryFourLabels.shapes trace with ⟨N,labels⟩ | ⟨N,labels⟩
  · let : Fact (Nat.Prime 127) := ⟨by decide⟩
    let z (i : ℕ) := (p (N+i) : ZMod 127)
    have shift (i : ℕ) : z (i+1)=z i-1 := by
      have a := localStep 127 (by decide) (N+i)
      rw [labels i] at a
      change _+1=(128 : ZMod 127)*_ at a
      rw [show (128:ZMod 127)=1 by decide,one_mul] at a
      change (p (N+i+1):ZMod 127) = (p (N+i):ZMod 127)-1
      linear_combination a
    obtain ⟨i,zero⟩ := translation_hits z 1 one_ne_zero shift
    exact avoids 127 Fact.out (by decide) (N+i) zero
  · let : Fact (Nat.Prime 8191) := ⟨by norm_num⟩
    let z (i : ℕ) := (p (N+3*i) : ZMod 8191)
    have shift (i : ℕ) : z (i+1)=z i-1033 := by
      have a := localStep 8191 (by decide) (N+3*i)
      have b := localStep 8191 (by decide) (N+3*i+1)
      have c := localStep 8191 (by decide) (N+3*i+2)
      rw [(labels i).1] at a
      rw [(labels i).2.1] at b
      rw [(labels i).2.2] at c
      change _+1=(8 : ZMod 8191)*_ at a
      change _+1=(128 : ZMod 8191)*_ at b
      change _+1=(8 : ZMod 8191)*_ at c
      change (p (N+3*(i+1)):ZMod 8191)=(p (N+3*i):ZMod 8191)-1033
      rw [show N+3*(i+1)=N+3*i+3 by omega]
      calc
        _ = 8192*(p (N+3*i):ZMod 8191)-1033 := by linear_combination 1024*a+8*b+c
        _ = _ := by rw [show (8192:ZMod 8191)=1 by decide,one_mul]
    obtain ⟨i,zero⟩ := translation_hits z 1033 (by decide) shift
    exact avoids 8191 Fact.out (by decide) (N+3*i) zero

/-- A modular edge between coprime residues strictly increases a bounded natural potential. -/
theorem bounded_potential : ∃ C : ℕ, ∃ h : ℕ→ℕ, (∀x, h x ≤ C) ∧
    (∀x y, Nat.Coprime x modulus → Nat.Coprime y modulus →
      (y+1 ≡ 8*x [MOD modulus] ∨ y+1 ≡ 128*x [MOD modulus]) → h x<h y) := by
  classical
  let R (y x : Fin modulus) : Prop := Nat.Coprime x.val modulus ∧ Nat.Coprime y.val modulus ∧
    (y.val+1 ≡ 8*x.val [MOD modulus] ∨ y.val+1 ≡ 128*x.val [MOD modulus])
  have wf : WellFounded R := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨fun ⟨v,hv⟩ => ?_⟩
    exact no_infinite_walk (fun i => (v i).val) (fun i => (hv i).1) (fun i => (hv i).2.2)
  let : IsWellFounded (Fin modulus) R := ⟨wf⟩
  let rank := IsWellFounded.rank R
  let upper (v : Fin modulus) := Finset.univ.filter fun t => rank v ≤ rank t
  let res (n : ℕ) : Fin modulus := ⟨n%modulus,Nat.mod_lt _ (by decide)⟩
  refine ⟨modulus,fun n => (upper (res n)).card,?_,?_⟩
  · intro n
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · intro x y sx sy step
    have small (n : ℕ) (h : n.Coprime modulus) : Nat.Coprime (res n).val modulus :=
      ((Nat.mod_modEq n modulus).gcd_eq).trans h.gcd_eq_one
    have bottom (m : ℕ) (e : y+1 ≡ m*x [MOD modulus]) :
        (res y).val+1 ≡ m*(res x).val [MOD modulus] :=
      ((Nat.mod_modEq y modulus).add_right 1).trans (e.trans
        ((Nat.ModEq.refl m).mul (Nat.mod_modEq x modulus).symm))
    have edge : R (res y) (res x) := ⟨small x sx,small y sy,step.imp (bottom 8) (bottom 128)⟩
    have lt : rank (res y)<rank (res x) := IsWellFounded.rank_lt_of_rel edge
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro t ht
      simp only [upper,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
      exact lt.le.trans ht
    · intro eq
      have hy : res y ∈ upper (res y) := by simp [upper]
      rw [←eq] at hy
      exact lt.not_ge ((Finset.mem_filter.mp hy).2)

/-- The same two multipliers cover every exponent in either residue class. -/
theorem multiplier_residue (u : ℕ) (hu : u%32760=3 ∨ u%32760=7) :
    2^u ≡ 8 [MOD modulus] ∨ 2^u ≡ 128 [MOD modulus] := by
  have base : 2^32760 ≡ 1 [MOD modulus] := by decide +kernel
  have periodic : 2^u ≡ 2^(u%32760) [MOD modulus] := by
    calc
      2^u = 2^(u%32760+32760*(u/32760)) := congrArg (2^·) (Nat.mod_add_div u 32760).symm
      _ = 2^(u%32760)*(2^32760)^(u/32760) := by rw [pow_add,pow_mul]
      _ ≡ 2^(u%32760)*1^(u/32760) [MOD modulus] := (Nat.ModEq.refl _).mul (base.pow _)
      _ = _ := by simp
  rcases hu with h|h
  · exact Or.inl (by simpa [h] using periodic)
  · exact Or.inr (by simpa [h] using periodic)

#print axioms no_infinite_walk
#print axioms bounded_potential
#print axioms multiplier_residue

end UnaryResiduePotential
'''
(root / "UnaryResiduePotential.lean").write_bytes(out.encode())
