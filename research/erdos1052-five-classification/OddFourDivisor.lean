import FourModEight
import FourBinaryLowerPublic
import TwoSeedSize

/-! # Additional forced factors when the exponent of two is odd

The six-prime theorem gives p and a larger prime r for which p divides
r+1. The successors of p force either 103, 13 and 7, or 487, 61 and 31.
Keeping their contributions in the unitary divisor product preserves both
seed factors and multiplies the previous divisor bound by at least 7713979.
-/
namespace OddFourDivisor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def middle (p : ℕ) := if p=823 ∨ p=13183 ∨ p=20599 then 103 else 487
private def lower (p : ℕ) := if middle p=103 then 13 else 61
private def lastFactor (p : ℕ) := if middle p=103 then 7 else 31
private def known (p : ℕ) : Finset ℕ := {313,157,p,middle p,lower p}
private def baseFactor (p : ℕ) := 12403*middle p*lower p*lastFactor p

private theorem table : ∀ p∈FourSparse.six,
    (middle p).Prime ∧ middle p ≠ 2 ∧ middle p ≠ 5 ∧ middle p ∣ p+1 ∧
    (lower p).Prime ∧ lower p ≠ 2 ∧ lower p ≠ 5 ∧ lower p ∣ middle p+1 ∧
    (∀ j∈known p, j=p ∨ j≤487) ∧ baseFactor p ∣ ∏j∈known p,(j+1) ∧
    Nat.Coprime 2 (p*baseFactor p) ∧ Nat.Coprime 5 (p*baseFactor p) ∧
    12403*7713979 ≤ p*baseFactor p := by decide +kernel

set_option maxRecDepth 12000 in
theorem additional_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (odd : Odd (padicValNat 2 n)) (he : n.factorization 5%8=4) (el : 4<n.factorization 5) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    ∃ k : ℕ, 12403*7713979 ≤ k ∧
      2^a*5^e*((2^a+1)/5^((2^a+1).factorization 5))*((1+5^e)/2)*k ∣ n := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  obtain ⟨hP,h5,E⟩ := setup hn hs
  have at43 := FourBinaryLower.binary_at_least_43 hn hs el he
  obtain ⟨p,ps,pm,r,rm,rb,pd⟩ := FourSparse.next_supplier hP E (by omega) (by omega) odd he
  obtain ⟨mb,m2,m5,md,lb,l2,l5,ld,classes,product,k2,k5,bound⟩ := table p ps
  obtain ⟨child,_,_,_,_,_,five,_⟩ := facts hP (hK5 _) E
  have h313 := five 313 (by decide) (by decide) (by decide)
    ((by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul he))
  have h157 := child 157 (by decide) (by decide) (by decide) _ h313 (by decide)
  have hm := child _ mb m2 (by simpa only [Finset.mem_singleton] using m5) p pm md
  have hl := child _ lb l2 (by simpa only [Finset.mem_singleton] using l5) _ hm ld
  have sub : known p ⊆ P := by
    intro j hj
    simp only [known,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact h313
    · exact h157
    · exact pm
    · exact hm
    · exact hl
  have different : r≠p := by
    intro same
    have both : p∣p+1 := by simpa only [same] using pd
    have one := Nat.dvd_sub both (dvd_refl p)
    exact (hP p pm).1.not_dvd_one (by simpa using one)
  have fresh : r∉known p := by
    intro hr
    rcases classes r hr with eq|sm
    · exact different eq
    · omega
  have total : p*baseFactor p ∣ ∏j∈insert r (known p),(j+1) := by
    rw [Finset.prod_insert fresh]
    exact mul_dvd_mul pd product
  refine ⟨p*baseFactor p,bound,FiveRemainder.known_shift_product hn hs (insert r (known p)) ?_ k2 k5 total⟩
  intro j hj
  have jp : j∈P := (Finset.insert_subset_iff.mpr ⟨rm,sub⟩) hj
  exact ⟨(hP j jp).1,(hP j jp).2,by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp jp).2,
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp jp).1)⟩

end OddFourDivisor
#print axioms OddFourDivisor.additional_divisor
