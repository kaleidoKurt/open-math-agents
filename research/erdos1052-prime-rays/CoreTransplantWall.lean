import CoreTransplant
import FastFamilySubmission

/-! Wall's number, and the classification at full repeated odd core 625,
are used from the verified event proof. The argument of @ubuwaits already
excluded larger odd multiples of 18 for solutions at that particular core.
The conclusion below is intrinsic to the neutral layer at any core.
https://github.com/lefttosolve2/open-math-agents/pull/49216
-/
namespace CoreTransplant
open CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

private theorem at_core_625 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : core n=625) :
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧ n.factorization 5=4 := by
  let P := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  have sub : P⊆n.primeFactors := Finset.filter_subset ..
  have only : P={5} := by
    calc
      P = (core n).primeFactors := (primeFactors_ppart sub).symm
      _ = {5} := by rw [hc];decide +kernel
  have five : 5∈P := by rw [only];simp
  have e := factorization_ppart sub 5
  change (core n).factorization 5 = if 5∈P then n.factorization 5 else 0 at e
  rw [hc,if_pos five,show (625:ℕ).factorization 5=4 by decide +kernel] at e
  refine ⟨fun p=>⟨?_,?_⟩,e.symm⟩
  · rintro ⟨pr,ne,dv⟩
    have two := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dv
    have pd : p∣n := (dvd_pow_self p (by decide : 2≠0)).trans dv
    have mem : p∈P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩,ne,by omega⟩
    simpa [only] using mem
  · rintro rfl
    exact ⟨by decide,by decide,((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

/-- No ordinary neutral layer at eighteen has any nontrivial odd multiplier,
even when the layer originates outside the family whose repeated core is 625. -/
theorem no_neutral_eighteen {f : ℕ} {T : Finset ℕ} (of : Odd f) (large : 1<f)
    (pr : Valid T) : ¬Neutral 18 f T := by
  intro eq
  let N := 146361946186458562560000
  have known : Erdos1052.IsUnitaryPerfect N := WallSmall.wall_unitary_perfect
  have small : ∀p∈N.primeFactors,p≤2^18 := by decide +kernel
  have exp : N.factorization 2=18 := by decide +kernel
  have coreN : core N=625 := by decide +kernel
  have fresh := fresh_of_small_factors known.2.ne' small of pr eq
  let m := 2^(18*(f-1))*N*down T
  obtain ⟨hm,mc,ma⟩ := transplant_odd known exp (by decide) of pr fresh eq
  change Erdos1052.IsUnitaryPerfect m at hm
  change core m=core N at mc
  change m.factorization 2=18*f at ma
  obtain ⟨single,four⟩ := at_core_625 hm (mc.trans coreN)
  have same : m=N := WallSmall.five_four_classification hm single four
  rw [same,exp] at ma
  omega

end CoreTransplant
#print axioms CoreTransplant.no_neutral_eighteen
