import Five556Supplier
import BinaryFiveValuation

/-! Original-number consequence of the five-rooted supplier obstruction. -/
set_option exponentiation.threshold 2000
set_option maxRecDepth 16000
namespace Five556Supplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem total {a : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (no5 : 5∉P) (E : OddFiveSupply.balance a 556 P) :
    (2^a+1).factorization 5 + ∑p∈P,(p+1).factorization 5=556 := by
  have five : Nat.Prime 5 := by decide
  have np : ¬5∣∏p∈P,p := by
    intro d
    obtain ⟨r,hr,div⟩ := (Prime.dvd_finsetProd_iff five.prime _).mp d
    exact no5 (((Nat.prime_dvd_prime_iff_eq five (hP r hr).1).mp div).symm ▸ hr)
  have pos : 0<∏p∈P,p := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  have pos1 : 0<∏p∈P,(p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have h := congrArg (fun k : ℕ => k.factorization 5) E
  change ((2^a+1)*(1+5^556)*(∏p∈P,(p+1))).factorization 5 =
    (2^(a+1)*5^556*(∏p∈P,p)).factorization 5 at h
  rw [Nat.factorization_mul (by positivity) pos1.ne',Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) pos.ne',Nat.factorization_mul (by positivity) (by positivity)] at h
  simpa only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide +kernel : ¬5∣1+5^556),
    Nat.factorization_eq_zero_of_not_dvd np,
    Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬5∣2) (five.dvd_of_dvd_pow d)),
    Nat.factorization_pow_self five,Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.zero_add,Nat.add_zero] using h

/-- A solution at e=556 either has four distinct ordinary five suppliers or a≥642. -/
theorem four_or_642 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5=556) :
    4 ≤ ((n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ) ∧ 5∣p+1)).card ∨
    642 ≤ padicValNat 2 n := by
  classical
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  obtain ⟨hP,h5,E⟩ := setup hn hs
  rw [he] at E
  change OddFiveSupply.balance a 556 P at E
  by_cases high : 642 ≤ a
  · exact Or.inr high
  left
  let T := P.filter (fun p => 5∣p+1)
  suffices 4 ≤ T.card by simpa [T,P,Finset.filter_filter] using this
  by_contra! small
  have five : Nat.Prime 5 := by decide
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (hK5 556) E
  have first := seed 313 (by decide) (by decide) (by decide) (by decide +kernel)
  have second := child 157 (by decide) (by decide) (by decide) 313 first (by decide)
  have third := child 79 (by decide) (by decide) (by decide) 157 second (by decide)
  have mem : 79∈T := Finset.mem_filter.mpr ⟨third,by decide⟩
  have rest : (T.erase 79).card ≤ 2 := by rw [Finset.card_erase_of_mem mem];omega
  have cap (p : ℕ) (hp : p∈T.erase 79) : (p+1).factorization 5 ≤ 275 := by
    by_contra! excess
    exact high (binary_floor hP E (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
      ((five.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr excess))
  have sumCap := Finset.sum_le_sum cap
  rw [Finset.sum_const,smul_eq_mul] at sumCap
  have smallTotal := (Finset.sum_erase_add T (fun p : ℕ => (p+1).factorization 5) mem)
  have cost : (79+1:ℕ).factorization 5=1 := by decide +kernel
  rw [cost] at smallTotal
  have tsum : ∑p∈T,(p+1).factorization 5=∑p∈P,(p+1).factorization 5 := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p pm no
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => no (Finset.mem_filter.mpr ⟨pm,d⟩))
  have budget := total hP h5 E
  rw [←tsum] at budget
  have bs : (2^a+1).factorization 5 ≤ 4 := by
    by_contra! excess
    have ap : 0<a := by
      by_contra! z
      have az : a=0 := by omega
      norm_num [az] at excess
    have z := BinaryFiveValuation.sharp_bound ap
    have powle := Nat.pow_le_pow_right (by decide : 0<5) (show 5 ≤ (2^a+1).factorization 5 by omega)
    norm_num only [Nat.reducePow] at powle
    omega
  omega

#print axioms four_or_642
end Five556Supplier
