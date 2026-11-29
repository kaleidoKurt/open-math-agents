import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib
import FormalConjectures.ErdosProblems.«727»

/-! # A common sufficient condition for Erdős 396 and 727

The single registered proposition `Erdos396.erdos_396.R5.H3` implies both
catalogue problems. For any width L>0 and modulus Q>0, the square-factorial
witness a may be taken arbitrarily large with Q dividing a+L+1.

The reduction R5 is due to Hankyone. It uses the square sieve of
ChristFollower873461 and the bounded-prime progression argument of SulkBash.
https://github.com/lefttosolve2/open-math-agents/pull/54530
The two solved children below are Hankyone's merged public proofs, reproduced
with their final declaration names disambiguated and their credits retained.
https://github.com/lefttosolve2/open-math-agents/pull/54534
https://github.com/lefttosolve2/open-math-agents/pull/54539

The new steps retain the surviving progression parameter, cancel the odd
numerator at large primes, and count a full block of Kummer carries at each
small prime for the shifted anchor. The proof uses the catalogue statements
only for their types. -/

-- Step Erdos396.erdos_396.R5.H1: hypothesis H1 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone
-- Reused, with thanks: the Kummer remainder and digit criteria are from the merged proof of
-- Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340, and the congruence count is the lemma of the same
-- name in the merged reduction Erdos396.erdos_396.R2 by @ChristFollower873461.

open Finset

namespace OMA.E396R5H1

/-- Kummer, remainder form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_rem (n p j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hrem : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hp1 : 1 < p := hp.one_lt
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have hpow_le : p ^ j ≤ n + n := by omega
  have hj_log : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 hpow_le
  have hmem : j ∈ (Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    rw [mem_filter, mem_Ico]
    exact ⟨⟨hj1, Nat.lt_succ_of_le hj_log⟩, by omega⟩
  have hcard_pos : 0 < ((Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card :=
    Finset.card_pos.mpr ⟨j, hmem⟩
  have hfact_pos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact hcard_pos
  by_contra hndvd
  have hzero : n.centralBinom.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  omega

/-- Kummer, digit form (from the proof of Erdos396.erdos_396.R2.H2.R1.H1 by @DPS0340). -/
theorem kummer_digit (n p r : ℕ) (hp : p.Prime) (hdig : p ≤ 2 * ((n / p ^ r) % p)) :
    p ∣ n.centralBinom := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := pow_succ p r
  have hdiv_eq : (n / p ^ r) % p = (n % p ^ (r + 1)) / p ^ r := by
    have hlt : (n % p ^ (r + 1)) / p ^ r < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hpr1]
      exact Nat.mod_lt n (pow_pos hp.pos (r + 1))
    have hsplit : n / p ^ r = (n % p ^ (r + 1)) / p ^ r + p * (n / p ^ (r + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod n (p ^ (r + 1))]
      rw [hpr1, Nat.mul_assoc, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpr_pos]
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hdiv_eq] at hdig
  have hmul : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := hpr1
      _ ≤ p ^ r * (2 * ((n % p ^ (r + 1)) / p ^ r)) :=
        Nat.mul_le_mul_left (p ^ r) hdig
      _ = 2 * (p ^ r * ((n % p ^ (r + 1)) / p ^ r)) := by ring
      _ ≤ 2 * (n % p ^ (r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r))
  exact kummer_rem n p (r + 1) hp (by omega) hmul

/-- One congruence can hit at most once in each full block of length `q` (from the merged
reduction Erdos396.erdos_396.R2 by @ChristFollower873461). -/
theorem congruence_count (M T q i : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + 1) ≡ i [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht u hu heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = u % q := Nat.ModEq.add_right_cancel' 1 he
    have ht' := Nat.mod_add_div t q
    have hu' := Nat.mod_add_div u q
    change t / q = u / q at heq
    rw [heq, hmod] at ht'
    omega

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The single-prime digit sieve. -/
theorem sieve_one (M T p R i : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) (hi : i < p) (hiM : i < M) :
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
  have hcop : (p ^ (R + 1)).Coprime M :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
  have hsub : ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) ⊆
      ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)] := by
    intro t ht
    obtain ⟨htT, hdvd, hnd⟩ := mem_filter.mp ht
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
    have hn : M * (t + 1) - 1 + 1 = M * (t + 1) := by omega
    have hin : i ≤ M * (t + 1) - 1 := by omega
    refine mem_biUnion.mpr ⟨(M * (t + 1) - 1) % p ^ (R + 1),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_, ?_⟩,
      mem_filter.mpr ⟨htT, ?_⟩⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
      have h : i ≡ M * (t + 1) - 1 [MOD p] := (Nat.modEq_iff_dvd' hin).mpr hdvd
      have h' : i % p = (M * (t + 1) - 1) % p := h
      rw [← h', Nat.mod_eq_of_lt hi]
    · intro r hr
      rw [mem_range] at hr
      rw [digit_mod p _ R (r + 1) (by omega)]
      by_contra hge
      exact hnd (kummer_digit _ p (r + 1) hp (by omega))
    · have h := (Nat.mod_modEq (M * (t + 1) - 1) (p ^ (R + 1))).symm.add_right 1
      rw [hn] at h
      exact h
  calc ((range T).filter fun t =>
          p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card
      ≤ (((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).biUnion fun c =>
        (range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_le_card hsub
    _ ≤ ∑ c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p,
          ((range T).filter fun t => M * (t + 1) ≡ c + 1 [MOD p ^ (R + 1)]).card :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ (range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p, (T / p ^ (R + 1) + 1) :=
        sum_le_sum fun c _ => congruence_count M T _ (c + 1) hcop
    _ = (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card := by
        rw [sum_const, smul_eq_mul, mul_comm]

end OMA.E396R5H1

theorem OMA.R5Solved.h1 : OMA.R_Erdos396_erdos_396_R5.H1 := by
  intro M T p R i hp hpM hi hiM
  exact OMA.E396R5H1.sieve_one M T p R i hp hpM hi hiM

-- Step Erdos396.erdos_396.R5.H2: hypothesis H2 of reduction Erdos396.erdos_396.R5
-- Credit: @Hankyone

open Finset

namespace OMA.E396R5H2

/-- Digits below position `R + 1` are not changed by reducing modulo `p ^ (R + 1)`. -/
lemma digit_mod (p c R r : ℕ) (hr : r ≤ R) :
    (c % p ^ (R + 1) / p ^ r) % p = (c / p ^ r) % p := by
  have hsplit : p ^ (R + 1) = p ^ r * p ^ (R + 1 - r) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

/-- The digit box has at most `((p + 1) / 2) ^ R` elements: peel off the top digit. -/
theorem box_card (p i : ℕ) (hp : 0 < p) (R : ℕ) :
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2, -⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2, -⟩ := mem_filter.mp hb
    rw [mem_range, zero_add, pow_one] at ha1 hb1
    rw [Nat.mod_eq_of_lt ha1] at ha2
    rw [Nat.mod_eq_of_lt hb1] at hb2
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp _
    refine le_trans (card_le_card_of_injOn
      (t := ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
          range ((p + 1) / 2))
      (fun c => (c % p ^ (R + 1), c / p ^ (R + 1))) ?_ ?_) ?_
    · intro c hc
      obtain ⟨hc1, hc2, hc3⟩ := mem_filter.mp hc
      rw [mem_range] at hc1
      have hdlt : c / p ^ (R + 1) < p := by
        apply Nat.div_lt_of_lt_mul
        rw [← pow_succ]
        exact hc1
      have htop := hc3 R (mem_range.mpr (Nat.lt_succ_self R))
      rw [Nat.mod_eq_of_lt hdlt] at htop
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_, ?_⟩,
        mem_range.mpr (show c / p ^ (R + 1) < (p + 1) / 2 by omega)⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
        exact hc2
      · intro r hr
        rw [mem_range] at hr
        rw [digit_mod p c R (r + 1) (by omega)]
        exact hc3 r (mem_range.mpr (by omega))
    · intro a _ b _ hab
      have h1 : a % p ^ (R + 1) = b % p ^ (R + 1) := congrArg Prod.fst hab
      have h2 : a / p ^ (R + 1) = b / p ^ (R + 1) := congrArg Prod.snd hab
      rw [← Nat.mod_add_div a (p ^ (R + 1)), ← Nat.mod_add_div b (p ^ (R + 1)), h1, h2]
    · rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ ih

end OMA.E396R5H2

theorem OMA.R5Solved.h2 : OMA.R_Erdos396_erdos_396_R5.H2 := by
  intro p R i hp
  exact OMA.E396R5H2.box_card p i hp.pos R

namespace Erdos396.R5SquareRoute
open Finset OMA.R_Erdos396_erdos_396_R5

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem advance_central (n h : ℕ) :
    newFactors n h * (n+h).centralBinom = 2^h * oddProduct n h * n.centralBinom := by
  induction h with
  | zero => simp [newFactors, oddProduct]
  | succ h ih =>
    rw [newFactors_succ]
    change ((n+h+1)*newFactors n h)*(n+h+1).centralBinom = _
    rw [show ((n+h+1)*newFactors n h)*(n+h+1).centralBinom =
      newFactors n h * ((n+h+1)*(n+h+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
      show newFactors n h * (2 * (2*(n+h)+1) * (n+h).centralBinom) =
        2*(2*(n+h)+1) * (newFactors n h * (n+h).centralBinom) by ring, ih]
    simp only [oddProduct, Finset.prod_range_succ, pow_succ]
    ring

private theorem hit_new_factor {p n h : ℕ} (hp : p.Prime) (hd : p ∣ newFactors n h) :
    ∃ j < h, p ∣ n+j+1 := by
  induction h with
  | zero => simp [newFactors, hp.not_dvd_one] at hd
  | succ h ih =>
    rw [newFactors_succ, hp.dvd_mul] at hd
    rcases hd with h0 | h0
    · exact ⟨h, by omega, h0⟩
    · obtain ⟨j,hj,hj'⟩ := ih h0
      exact ⟨j, by omega, hj'⟩

/-- Any prime common to the new window and its odd numerator is at most `2*h-1`. -/
theorem common_prime_small {p n h : ℕ} (hp : p.Prime)
    (hd : p ∣ newFactors n h) (ho : p ∣ oddProduct n h) : p < 2*h := by
  obtain ⟨j,hj,hpj⟩ := hit_new_factor hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => 2*(n+i)+1)).mp ho
  have hi' : i < h := Finset.mem_range.mp hi
  have hdbl : p ∣ 2*(n+j+1) := dvd_mul_of_dvd_right hpj _
  have he : 2*(n+j+1) ≠ 2*(n+i)+1 := by omega
  rcases lt_or_gt_of_ne he with hl | hl
  · have hz := Nat.le_of_dvd (show 0 < (2*(n+i)+1) - 2*(n+j+1) by omega)
      (Nat.dvd_sub hpi hdbl)
    omega
  · have hz := Nat.le_of_dvd (show 0 < 2*(n+j+1) - (2*(n+i)+1) by omega)
      (Nat.dvd_sub hdbl hpi)
    omega

/-- Large primes dividing the descending window cannot divide any of the odd
numerator terms in the central-binomial recurrence. -/
private theorem square_check_of_large {p a L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hcut : 2*L < p) (h : newFactors a L ∣ (a+L).centralBinom) :
    2*(newFactors a L).factorization p ≤ a.centralBinom.factorization p := by
  by_cases hw : p ∣ newFactors a L
  · have hodd : ¬p ∣ oddProduct a L := fun hu => (common_prime_small hp hw hu).not_ge hcut.le
    have htwo : ¬p ∣ 2 := fun hu => by have := Nat.le_of_dvd (by decide : 0 < 2) hu; omega
    have hn : ¬p ∣ 2^L*oddProduct a L := fun hu =>
      (hp.dvd_mul.mp hu).elim (fun h => htwo (hp.dvd_of_dvd_pow h)) hodd
    have hsq : (newFactors a L)^2 ∣ 2^L*oddProduct a L*a.centralBinom := by
      rw [← advance_central,pow_two]
      exact Nat.mul_dvd_mul_left _ h
    have hpos : newFactors a L ≠ 0 := (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne'
    have hv := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hpos)).mpr
      (show 2*(newFactors a L).factorization p ≤ ((newFactors a L)^2).factorization p by
        simp [Nat.factorization_pow])
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
      ((hp.coprime_pow_of_not_dvd (m:=2*(newFactors a L).factorization p) hn).symm.dvd_mul_left.mp
        (hv.trans hsq))
  · simp [Nat.factorization_eq_zero_of_not_dvd hw]

/-- Any consecutive block of e forced Kummer inequalities contributes at least e. -/
theorem valuation_of_carry_interval {p m t e : ℕ} (hp : p.Prime)
    (h : ∀ k, 1 ≤ k → k ≤ e → p^(t+k) ≤ 2*(m % p^(t+k))) :
    e ≤ m.centralBinom.factorization p := by
  let b := max (t+e+1) (Nat.log p (m+m)+1)
  have hlog : Nat.log p (m+m) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hs : Ico (t+1) (t+e+1) ⊆
      (Ico 1 b).filter (fun i => p^i ≤ m%p^i + m%p^i) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    simpa only [show t+(i-t)=i by omega, two_mul] using h (i-t) (by omega) (by omega)
  simpa using Finset.card_le_card hs

theorem factorial_iff_square_window (a k : ℕ) :
    (a+k).factorial ^ 2 ∣ (2*a).factorial ↔ ((a+k).descFactorial k)^2 ∣ a.centralBinom := by
  have hw : a.factorial * (a+k).descFactorial k = (a+k).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : k ≤ a+k))
  have hc : a.factorial^2 * a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial a a)
  rw [← hw, ← hc, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]

/-- The R5 square sieve with its actual winning progression parameter retained. -/
theorem square_step_with_parameter {k B M T : ℕ} {G : Finset ℕ} (hkB : k < B) (hM : k + 1 < M)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ M → p ≤ B)
    (hs : ∀ t p : ℕ, p.Prime → p ≤ B →
      ((M * (t + 1) - 1).descFactorial (k + 1)).factorization p ≤
        (M * (t + 1) - 1).centralBinom.factorization p)
    (hGT : G ⊆ range T) (hsize : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card)
    (hgood : ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ∣ (M * (t + 1) - 1).centralBinom) :
    ∃ t ∈ G, let n := M*(t+1)-1; Nat.descFactorial n (k+1) ∣ Nat.centralBinom n := by
  classical
  obtain ⟨bad, hcard, hbad⟩ := square_sieve (T := T) hkB hM hsm
  have hnsub : ¬ G ⊆ bad := fun h => (hcard.trans_lt hsize).not_ge (card_le_card h)
  obtain ⟨t, ht, hnot⟩ := Finset.not_subset.mp hnsub
  let n := M*(t+1)-1
  have hkn : k < n := by
    have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    dsimp [n]; omega
  have hn0 : n.descFactorial (k+1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  refine ⟨t, ht, (Nat.factorization_le_iff_dvd hn0 (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpB : p ≤ B
    · exact hs t p hp hpB
    · by_cases hpd : p ∣ n.descFactorial (k+1)
      · have hp2 := prime_sq_not_dvd_descFactorial hp hkn (by omega : k < p)
          (fun i hi hd => hnot (hbad t (mem_range.mp (hGT ht)) i hi p hp (by omega) hd))
        have hv : (n.descFactorial (k+1)).factorization p < 2 :=
          Nat.lt_of_not_ge (fun hh => hp2 ((hp.pow_dvd_iff_le_factorization hn0).mpr hh))
        have hc := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne'
          (hgood t ht p hp (by omega) hpd)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem progression_witness (h : H3) (k : ℕ) : ∃ B t n : ℕ, 2 ≤ B ∧ k < B ∧
    n+1 = B.factorial^((k+1)^2)*(t+1) ∧ k<n ∧ n.descFactorial (k+1) ∣ n.centralBinom := by
  obtain ⟨B,hB,hk,T,Y,R,G,hGT,hsize,hgood⟩ := h k
  obtain ⟨hM,hsm,hs⟩ := small_primes k B hB
  obtain ⟨G',hG'T,hsize',hgood'⟩ := digit_step OMA.R5Solved.h1 OMA.R5Solved.h2 hk hM hsm hGT hsize hgood
  obtain ⟨t,_,hd⟩ := square_step_with_parameter hk hM hsm hs hG'T hsize' hgood'
  let M := B.factorial^((k+1)^2)
  have hMt : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
  change k+1<M at hM
  refine ⟨B,t,M*(t+1)-1,hB,hk,?_,by omega,hd⟩
  change M*(t+1)-1+1 = M*(t+1)
  omega

/-- A congruence `p^s ≥ 2c` followed by `e` valid powers in `p^(s+e) ∣ a+c`
forces at least `e` carries in the base-p addition `a+a`. -/
theorem shifted_carries {p a c s e : ℕ} (hp : p.Prime) (hc : 0<c)
    (hsize : 2*c ≤ p^s) (h : p^(s+e) ∣ a+c) : e ≤ a.centralBinom.factorization p := by
  apply valuation_of_carry_interval (t:=s) hp
  intro j hj hje
  let q := p^(s+j)
  have hq : 2*c ≤ q := hsize.trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hd : q ∣ a+c := (Nat.pow_dvd_pow p (by omega : s + j ≤ s + e)).trans h
  have hm : a+c ≡ (q-c)+c [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : c≤q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : a%q = (q-c)%q := Nat.ModEq.add_right_cancel' c hm
  have hr : a%q = q-c := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  change q ≤ 2*(a%q)
  omega

/-- A square-factorial witness exists beyond every bound, with its right
endpoint immediately before a multiple of the prescribed modulus. -/
theorem cofinal_factorial_squares (h : H3) (L A Q : ℕ) (hL : 0 < L) (hQ : 0 < Q) :
    ∃ a > A, Q ∣ a+L+1 ∧ (a+L).factorial^2 ∣ (2*a).factorial := by
  let k := A+Q+2*(L*L)+2*L+3
  obtain ⟨B,t,n,_,hkB,heq,hkn,hw⟩ := progression_witness h k
  let a := n-L
  have hLn : a+L=n := by dsimp [a,k] at *; omega
  have hLk : L≤k+1 := by dsimp [k]; omega
  have hdesc : newFactors a L ∣ (a+L).centralBinom := by
    change (a+L).descFactorial L ∣ (a+L).centralBinom
    rw [hLn]
    exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hLk)).trans hw
  have hQF : Q ∣ B.factorial := Nat.dvd_factorial hQ (by dsimp [k] at hkB; omega)
  have hQp : Q ∣ B.factorial^((k+1)^2) := hQF.trans (dvd_pow_self _ (by positivity))
  refine ⟨a,by dsimp [a,k] at *; omega,?_,(factorial_iff_square_window a L).mpr ?_⟩
  · rw [hLn,heq]; exact dvd_mul_of_dvd_left hQp _
  have hwpos : (a+L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hwpos) (Nat.centralBinom_ne_zero _)]
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hlarge : 2*L < p
  · exact square_check_of_large hp hL hlarge hdesc
  let s := 2*(L+1)
  have hs : 2*(L+1) ≤ p^s :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n:=s))).trans (Nat.pow_le_pow_left hp.two_le _)
  have hpF := (Nat.Prime.dvd_factorial hp).mpr (show p ≤ B by dsimp [k] at hkB; omega)
  have hkk : k ≤ (k+1)^2 := by
    rw [pow_two]; nlinarith [Nat.zero_le (k*k)]
  have hpowers (j : ℕ) (hj : j ≤ k) : p^j ∣ n+1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left ((Nat.pow_dvd_pow p (hj.trans hkk)).trans (pow_dvd_pow_of_dvd hpF _)) _
  have hdemand : (n.descFactorial L).factorization p ≤ L*L :=
    descFactorial_val_le hp (hpowers (L+1) (by dsimp [k]; omega)) (by dsimp [k] at hkn; omega)
      L (by omega)
  have hpow := hpowers (s+2*(L*L)) (by dsimp [s,k]; omega)
  have hcarry : 2*(L*L) ≤ a.centralBinom.factorization p := by
    apply shifted_carries (c:=L+1) (s:=s) hp (by omega) hs
    rwa [← Nat.add_assoc,hLn]
  rw [hLn]
  omega

theorem h3_implies_original727 (h : H3) : type_of% @Erdos727.erdos_727 := by
  intro L hL
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨a,ha,_,hs⟩ := cofinal_factorial_squares h L A 1 (by omega) (by omega)
  exact ⟨a,hs,ha⟩

theorem h3_implies_both (h : H3) : (type_of% @Erdos396.erdos_396) ∧ (type_of% @Erdos727.erdos_727) :=
  ⟨OMA.R_Erdos396_erdos_396_R5.main OMA.R5Solved.h1 OMA.R5Solved.h2 h, h3_implies_original727 h⟩

end Erdos396.R5SquareRoute

example : OMA.R_Erdos396_erdos_396_R5.H3 → (type_of% @Erdos396.erdos_396) ∧
    (type_of% @Erdos727.erdos_727) := Erdos396.R5SquareRoute.h3_implies_both
#print axioms Erdos396.R5SquareRoute.cofinal_factorial_squares
#print axioms Erdos396.R5SquareRoute.h3_implies_both
