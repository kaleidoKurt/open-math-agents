import OMAReductions.R_Erdos396_erdos_396_R5

/-! Finite consequences of the digit step of Hankyone's fifth reduction. -/

open Finset
open scoped Classical

namespace Erdos396.FiniteCertificate

theorem size_forces_parameters {L B M T K S : ℕ} (hB : 0 < B) (hK : 0 < K)
    (hsize : L * (T / B + Nat.sqrt (M * T) + 1) < S) (hcap : K * S ≤ T) :
    L * K < B ∧ (L * K) ^ 2 * M < T := by
  have h : (L * K) * (T / B + Nat.sqrt (M * T) + 1) < T := by
    calc
      _ = K * (L * (T / B + Nat.sqrt (M * T) + 1)) := by ring
      _ < K * S := Nat.mul_lt_mul_of_pos_left hsize hK
      _ ≤ T := hcap
  constructor
  · by_contra! hle
    have hdiv : T < (T / B + 1) * B := by
      simpa only [Nat.mul_comm B] using Nat.lt_mul_div_succ T hB
    have hmul : (T / B + 1) * B ≤
        (T / B + Nat.sqrt (M * T) + 1) * (L * K) :=
      Nat.mul_le_mul (by omega) hle
    rw [Nat.mul_comm (L * K)] at h
    omega
  · have hs : (L * K) * (Nat.sqrt (M * T) + 1) < T :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_left _ _) 1)) h
    have hsq := Nat.lt_succ_sqrt' (M * T)
    have hmul : ((L * K) ^ 2 * M) * T < T * T := by
      calc
        _ = (L * K) ^ 2 * (M * T) := by ring
        _ ≤ (L * K) ^ 2 * (Nat.sqrt (M * T) + 1) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hsq)
        _ = ((L * K) * (Nat.sqrt (M * T) + 1)) *
            ((L * K) * (Nat.sqrt (M * T) + 1)) := by ring
        _ < T * T := Nat.mul_self_lt_mul_self hs
    exact Nat.lt_of_mul_lt_mul_right hmul

open OMA.R_Erdos396_erdos_396_R5 in
theorem digit_certificate_forces_parameters
    (h1 : H1) (h2 : H2) {k B M T Y K : ℕ} {R : ℕ → ℕ} {G : Finset ℕ}
    (hkB : k < B) (hM : k + 1 < M) (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hGT : G ⊆ range T) (hK : 0 < K)
    (hsize : (k + 1) * (T / B + Nat.sqrt (M*T) + 1) +
      (k + 1) * ∑ p ∈ (Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card)
    (hgood : ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
      p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
      p ∣ (M * (t + 1) - 1).centralBinom)
    (hcap : K * ((range T).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
      p ∣ (M * (t + 1) - 1).centralBinom)).card ≤ T) :
    (k + 1) * K < B ∧ ((k + 1) * K) ^ 2 * M < T := by
  classical
  obtain ⟨S, hST, hScard, hSgood⟩ :=
    digit_step h1 h2 hkB hM hsm hGT hsize hgood
  apply size_forces_parameters (Nat.zero_lt_of_lt hkB) hK hScard
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hcap
  intro t ht
  exact mem_filter.mpr ⟨hST ht, hSgood t ht⟩

/- A prime-only version of the square sieve used by Hankyone and
ChristFollower873461. The bound keeps the actual sum over primes. -/

open OMA.R_Erdos396_erdos_396_R5 in
theorem prime_square_loss {M T B k : ℕ} (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) :
    ∃ bad : Finset ℕ,
      bad.card ≤ (k+1) * ∑ p ∈ (Ioc B (Nat.sqrt (M*T))).filter Nat.Prime, (T / p^2 + 1) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        p^2 ∣ M*(t+1)-1-i → t ∈ bad := by
  classical
  let primes := (Ioc B (Nat.sqrt (M*T))).filter Nat.Prime
  let hit (i p : ℕ) := (range T).filter (fun t => M*(t+1) ≡ i+1 [MOD p^2])
  let bad := (range (k+1)).biUnion (fun i => primes.biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have bound (i : ℕ) : (primes.biUnion (hit i)).card ≤ ∑ p ∈ primes, (T/p^2+1) := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro p hp
      obtain ⟨hI,hprime⟩ := mem_filter.mp hp
      obtain ⟨hpB,-⟩ := mem_Ioc.mp hI
      apply congruence_count
      apply Nat.Coprime.pow_left
      exact (Nat.Prime.coprime_iff_not_dvd hprime).mpr (fun hd => hpB.not_ge (hsm _ hprime hd))
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ => bound i)).trans (by simp [primes]))
  · intro t ht i hi p hp hpB hsq
    have hm : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (by omega)
    have htM : M*(t+1) ≤ M*T := Nat.mul_le_mul_left M ht
    have hterm : 0 < M*(t+1)-1-i := by omega
    have hcut : p ≤ Nat.sqrt (M*T) :=
      Nat.le_sqrt'.mpr ((Nat.le_of_dvd hterm hsq).trans (by omega))
    apply mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    apply mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB,hcut⟩,hp⟩,?_⟩
    apply mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    convert hsq using 1
    omega

end Erdos396.FiniteCertificate

#print axioms Erdos396.FiniteCertificate.size_forces_parameters
#print axioms Erdos396.FiniteCertificate.digit_certificate_forces_parameters
#print axioms Erdos396.FiniteCertificate.prime_square_loss

