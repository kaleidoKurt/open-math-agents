import BoundedSupport

/-! An ordinary width-six witness attaining the universal final-two correction.
The finite prime-product certificate follows Genbox's Kummer verification of
Justin Dehorty's factorial windows, as adapted in Erdos396.ActualSix. -/
namespace WindowDenominators.FullCollision
open Finset

private abbrev carries (p n : ℕ) :=
  ((Ico 1 48).filter (fun k => p^k ≤ n%p^k+n%p^k)).card

private theorem kummer {p n : ℕ} (hp : p.Prime) (hn : Nat.log p (n+n)<48) :
    n.centralBinom.factorization p = carries p n := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hn]

private theorem certify {n x z : ℕ} {S : Finset ℕ} (hz : z≠0)
    (hp : ∀ p∈S,p.Prime) (hprod : x = ∏ p∈S,p^(padicValNat p x))
    (hc : ∀ p∈S,Nat.log p (n+n)<48 ∧ padicValNat p x≤padicValNat p z+carries p n) :
    x ∣ z*n.centralBinom := by
  conv_lhs => rw [hprod]
  rw [← Finset.lcm_eq_prod (f:=fun p => p^(padicValNat p x))]
  · apply Finset.lcm_dvd
    intro p hpin
    obtain ⟨hlog,hle⟩ := hc p hpin
    apply ((hp p hpin).pow_dvd_iff_le_factorization (mul_ne_zero hz (Nat.centralBinom_ne_zero _))).mpr
    rw [Nat.factorization_mul hz (Nat.centralBinom_ne_zero _), Finsupp.add_apply,
      Nat.factorization_def _ (hp p hpin), kummer (hp p hpin) hlog]
    exact hle
  · intro p hpi q hqi hneq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp p hpi) (hp q hqi)).mpr hneq)

private theorem row_multiplier {n l z : ℕ} (hz : z≠0) :
    denominator n l ∣ z ↔ ((n+l).descFactorial l)^2 ∣ z*n.centralBinom := by
  rw [← Nat.factorization_le_iff_dvd (denominator_ne_zero _ _) hz,
    ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.descFactorial_pos.mpr (by omega)).ne')
      (mul_ne_zero hz (Nat.centralBinom_ne_zero _)), Nat.factorization_pow,
    Nat.factorization_mul hz (Nat.centralBinom_ne_zero _)]
  constructor <;> intro h p
  · have hh := h p
    rw [valuation_from_rows] at hh
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply]
    omega
  · have hh := h p
    simp only [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at hh
    rw [valuation_from_rows]
    omega

private abbrev certData (s : Finset ℕ) (n x z : ℕ) : Prop :=
  x = (∏ p∈s,p^(padicValNat p x)) ∧
    ∀ p∈s,Nat.log p (n+n)<48 ∧ padicValNat p x≤padicValNat p z+carries p n

private theorem ordinary_of_data {n : ℕ} {s : Finset ℕ} (hp : ∀ p∈s,p.Prime)
    (h : certData s n (n.descFactorial 6) 1) : n.descFactorial 6 ∣ n.centralBinom := by
  simpa only [one_mul] using certify (by decide : 1≠0) hp h.1 h.2

private theorem short_of_data {n : ℕ} {s : Finset ℕ} (hp : ∀ p∈s,p.Prime)
    (h : certData s n (((n+2).descFactorial 2)^2) 9)
    (hl : Nat.log 3 (n+n)<48) (hc : carries 3 n=0)
    (hv : padicValNat 3 ((n+2).descFactorial 2) = 1) : denominator n 2 = 9 := by
  apply Nat.dvd_antisymm
  · exact (row_multiplier (n:=n) (l:=2) (by decide : 9≠0)).mpr
      (certify (by decide : 9≠0) hp h.1 h.2)
  · have hk := kummer Nat.prime_three hl
    have hf : ((n+2).descFactorial 2).factorization 3 = 1 := by
      rwa [Nat.factorization_def _ Nat.prime_three]
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (denominator_ne_zero n 2) (k:=2)).mpr
      (by rw [valuation_from_rows,hf,hk,hc])

private abbrev endpoint : ℕ := 127132092690
private def sixPrimes : Finset ℕ :=
  {2,3,5,7,13,19,29,31,37,43,53,59,61,103,131,269,317,691,1087,2269,2411,
   3023,5527,6287,42391,115343,255971}
private def twoPrimes : Finset ℕ := {2,3,5,7,53,131,269,1087,2269,3023,5527}

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

theorem ordinary_six : endpoint.descFactorial 6 ∣ endpoint.centralBinom := by
  apply ordinary_of_data (n:=endpoint) (s:=sixPrimes)
  · norm_num [sixPrimes]
  · decide +kernel

theorem final_two : denominator (endpoint-2) 2 = 9 := by
  apply short_of_data (n:=endpoint-2) (s:=twoPrimes)
  · norm_num [twoPrimes]
  all_goals decide +kernel

end WindowDenominators.FullCollision

#print axioms WindowDenominators.FullCollision.ordinary_six
#print axioms WindowDenominators.FullCollision.final_two
