import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3
import Aligned727

/-!
The two polynomial-reduction hypotheses give genuine descending endpoints
in the class -1 modulo every prescribed positive modulus at every width.
For the two original conjectures this uses the small-prime reflection,
registered R4 aligned-endpoint reduction and factorial-square equivalence
in Aligned727. Its source records the earlier results and their authors.
-/
namespace Erdos396.SchinzelRoute
open Finset Polynomial
open OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

private theorem prime_product {U : Finset ℕ} (hu : ∀ u ∈ U, u.Prime) (p : ℕ) :
    (U.prod id).factorization p = if p ∈ U then 1 else 0 := by
  rw [Nat.factorization_prod_apply (g := id) (fun u h => (hu u h).ne_zero)]
  calc
    ∑ u ∈ U, u.factorization p = ∑ u ∈ U, (if u = p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u h
      rw [(hu u h).factorization]
      by_cases heq : u=p <;> simp [heq]
    _ = _ := by simp

private theorem one_carry {n p : ℕ} (hp : p.Prime) (hc : p^2 ≤ 2*(n%p^2)) :
    1 ≤ n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide,?_⟩,by omega⟩⟩
  apply Nat.lt_succ_of_le
  apply Nat.le_log_of_pow_le hp.one_lt
  have := Nat.mod_le n (p^2)
  omega

/-- The simultaneous prime evaluation covers the entire descending product
at every prime above the width, with the alignment modulus still free. -/
theorem large_endpoints (h1 : H1) (h2 : H2) {L d : ℕ} (hL : 19≤L) (hd : 0<d) :
    ∃ n : ℕ, L≤n ∧ d∣n+1 ∧ ∀ p : ℕ, p.Prime → L<p →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  classical
  obtain ⟨E,fs,K,T,_,hK,hfs,hadm,data⟩ := h2 L d hL hd
  obtain ⟨t,hprime,ht⟩ := (Set.infinite_coe_iff.mp (h1 fs hfs hadm)).exists_gt T
  let n := (E.eval (t:ℤ)).natAbs
  let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
  obtain ⟨hn,halign,hcover,hfixed,hcarry⟩ := data t ht.le
  have hu : ∀ u ∈ U, u.Prime := by
    intro u h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    exact hprime f hf
  have hU : U.prod id ≠ 0 := (Finset.prod_pos (fun u h => (hu u h).pos)).ne'
  refine ⟨n,hn,halign,?_⟩
  intro p hp hlarge
  have hval := (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
    (Nat.mul_ne_zero hK.ne' hU)).mpr hcover p
  rw [Nat.factorization_mul hK.ne' hU,Finsupp.add_apply,prime_product hu] at hval
  by_cases hdiv : p∣K
  · have hle := Nat.le_of_dvd hK hdiv
    have hnot : p ∉ U := fun h => (Nat.not_lt_of_ge hle) (hcarry p h).1
    rw [if_neg hnot,add_zero] at hval
    exact hval.trans (hfixed p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,hK.ne'⟩) hlarge)
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv,zero_add] at hval
    by_cases hm : p∈U
    · rw [if_pos hm] at hval
      exact hval.trans (one_carry hp (hcarry p hm).2)
    · rw [if_neg hm] at hval
      exact hval.trans (Nat.zero_le _)

/-- Every width admits arbitrarily large true endpoints in -1 mod q. -/
theorem aligned_descending (h1 : H1) (h2 : H2) (L q A : ℕ) (hq : 0<q) :
    ∃ n : ℕ, A≤n ∧ L≤n ∧ q∣n+1 ∧ n.descFactorial L ∣ n.centralBinom := by
  let W := max 19 (max L A)
  have hw : 19≤W := le_max_left _ _
  have hl : L≤W := (le_max_left L A).trans (le_max_right _ _)
  have ha : A≤W := (le_max_right L A).trans (le_max_right _ _)
  obtain ⟨n,hn,halign,hlarge⟩ := large_endpoints h1 h2 hw
    (Nat.mul_pos hq (pow_pos (Nat.factorial_pos W) W))
  have hq' : q∣n+1 := (dvd_mul_right q _).trans halign
  have hf : W.factorial^W ∣ n+1 := (dvd_mul_left _ q).trans halign
  have hdiv : n.descFactorial W ∣ n.centralBinom := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
      (Nat.centralBinom_ne_zero _)).mp
    intro p hp
    by_cases hsmall : p≤W
    · have hpow := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hsmall) W).trans hf
      have hsize : W<p^W := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      rw [Erdos727.Aligned.descending_valuation hp hpow hsize]
      exact ((Nat.factorization_factorial_le_div_pred hp W).trans (Nat.div_le_self _ _)).trans
        ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
          (hpow.trans (Nat.succ_dvd_centralBinom n)))
    · exact hlarge p hp (by omega)
  exact ⟨n,ha.trans hn,hl.trans hn,hq',
    (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hl)).trans hdiv⟩

theorem both_originals (h1 : H1) (h2 : H2) :
    (type_of% @Erdos396.erdos_396) ∧ (type_of% @Erdos727.erdos_727) := by
  have original : type_of% @Erdos727.erdos_727 := by
    apply Erdos727.Aligned.aligned_implies_727
    intro k
    let w := k+1
    obtain ⟨n,_,hn,hd,hdesc⟩ := aligned_descending h1 h2 w (w.factorial^w) 0
      (pow_pos (Nat.factorial_pos w) w)
    refine ⟨n,hn,?_,?_⟩
    · intro p hp hpk
      exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) w).trans hd
    · intro p _ _ i hi
      have hii : i<w := by dsimp [w]; omega
      have hw : n-i∣n.descFactorial w := by
        rw [Nat.descFactorial_eq_prod_range]
        exact Finset.dvd_prod_of_mem (fun j => n-j) (Finset.mem_range.mpr hii)
      exact (Nat.factorization_le_iff_dvd (by omega : n-i≠0)
        (Nat.centralBinom_ne_zero _)).mpr (hw.trans hdesc) p
  exact ⟨Erdos727.Aligned.erdos727_implies_396 original,original⟩

example : (H1 ∧ H2) → (type_of% @_root_.Erdos396.erdos_396) ∧ (type_of% @_root_.Erdos727.erdos_727) :=
  fun h => both_originals h.1 h.2

#print axioms large_endpoints
#print axioms aligned_descending
#print axioms both_originals
end Erdos396.SchinzelRoute
