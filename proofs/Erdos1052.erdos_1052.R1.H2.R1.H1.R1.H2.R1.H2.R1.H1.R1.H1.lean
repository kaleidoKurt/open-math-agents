import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! Arithmetic of the two small odd divisor classes.
The registered parent reduction is by adammcarter. The supplier-existence
lemmas are from Aryan-Poonacha's PR #39239. The theorem
`FiveFourSupplier.supplier_le` is CataP97's checked 758 bound, with the
path weights from MatriX-'s PR #39114 and the earlier Graham estimates.
https://github.com/CataP97/open-math-agents/blob/2d0b6a2ab0aed5c55f495b83130f217c9a33f18c/research/erdos1052-five-four-supplier/SupplierBound.lean
The finite checker adapts MatriX-'s PR #42675. Here 13 is a consumed source
when 3 divides the exponent. The four resulting trees exhaust the remaining
suppliers, while divisibility by 5 forces supplier 41. -/

namespace FiveSupplierSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

theorem three_present {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : 10 ≤ m) : 3 ∈ P := by
  by_contra h3
  let β : ℕ → ℚ := fun p => if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ p (hp : p ∈ P) : β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    by simp [β, (show p ≠ 3 from fun he => h3 (he ▸ hp))]
  have hB p (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    rw [hβ p hp]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  have h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by norm_num [β]
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP (hK5 4) E
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      rw [hβ (g p) h, hβ p hp]
      exact B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  let L := (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
  have hsub : L ⊆ P := fun _ h => hLP _ (Finset.mem_filter.mp h).1
  have hdiv q (hq : q ∈ L) : 5 ∣ q + 1 := by
    obtain ⟨hqL, hn⟩ := Finset.mem_filter.mp hq
    obtain ⟨c, hc, hd⟩ := Nat.exists_prime_and_dvd hn
    have hcd := hd.trans (Nat.ordCompl_dvd (q + 1) 2)
    have hc2 : c ≠ 2 := fun he => Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q) (he ▸ hd)
    have he := Finset.mem_singleton.mp (hleaf q hqL c hc hc2 hcd)
    rwa [he] at hcd
  have hcard : L.card ≤ 4 := by
    by_contra hh
    have hd := Finset.prod_dvd_prod_of_dvd (s := L) (fun _ => 5) (fun q => q+1) hdiv
    rw [Finset.prod_const] at hd
    have hd5 := (pow_dvd_pow 5 (show 5 ≤ L.card by omega)).trans hd
    exact kill_v5 hP h5 E (one_dvd _) hsub (dvd_mul_of_dvd_right hd5 _)
  have hsmall q (hq : q ∈ L) : q = 19 ∨ 29 ≤ q := by
    have hqP := (hP q (hsub hq)).1
    have hd := hdiv q hq
    by_contra! hbad
    obtain ⟨hne, hlt⟩ := hbad
    have finiteCheck : ∀ i : Fin 29, i.val.Prime → 5 ∣ i.val+1 → i.val=19 := by decide
    exact hne (finiteCheck ⟨q,hlt⟩ hqP hd)
  have hγ q (hq : q ∈ L) (h19 : q ≠ 19) : β q ≤ 15/14 := by
    rw [hβ _ (hsub hq)]
    have hh := B_anti (a := 29) (by norm_num) ((hsmall q hq).resolve_left h19)
    norm_num at hh ⊢
    exact hh
  have hzleaves : ∏ q ∈ L, β q ≤ (10/9 : ℚ) * (15/14)^3 := by
    by_cases h19 : 19 ∈ L
    · rw [← Finset.mul_prod_erase L β h19]
      have hb := Finset.prod_le_prod (g := fun _ => (15/14 : ℚ))
        (fun q hq => (hβpos q (hsub (Finset.mem_of_mem_erase hq))).le)
        (fun q hq => hγ q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
      rw [Finset.prod_const] at hb
      have hc := Finset.card_erase_of_mem h19
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 15/14)
        (show (L.erase 19).card ≤ 3 by omega)
      have hw : β 19 = 10/9 := by norm_num [β]
      rw [hw]
      exact mul_le_mul_of_nonneg_left (hb.trans hpow) (by norm_num)
    · have hb := Finset.prod_le_prod (g := fun _ => (15/14 : ℚ))
        (fun q hq => (hβpos q (hsub hq)).le)
        (fun q hq => hγ q hq (fun h => h19 (h ▸ hq)))
      rw [Finset.prod_const] at hb
      exact (hb.trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 15/14) hcard)).trans (by norm_num)
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hpL := mul_le_mul hzleaves hmleaves
    (Finset.prod_nonneg fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
    (by norm_num : 0 ≤ (10/9 : ℚ) * (15/14)^3)
  unfold L at hpL
  rw [hsplit] at hpL
  have hp := hpath.trans hpL
  norm_num [β] at hp
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((626 : ℚ) / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℚ) ≤ 626/625))
    hp (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  norm_num [one_div] at hEq ht
  linarith only [hEq, ht]

theorem source_exists {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm : 10 ≤ m) (hEven : Even m) : ∃ q ∈ P, 3 ∣ q + 1 := by
  have h3 := three_present hP h5 E hm
  have hd : 3 ∣ 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h3) _
  rw [← E] at hd
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hd with hx | hx
  · rcases Nat.prime_three.dvd_mul.mp hx with hy | hy
    · obtain ⟨t, rfl⟩ := hEven
      have he : (2:ℕ)^(t+t) = 4^t := by rw [← two_mul, pow_mul]; norm_num
      have hc : (4:ℕ)^t ≡ 1 [MOD 3] :=
        (show (4:ℕ) ≡ 1 [MOD 3] by decide).pow t |>.trans (by rw [one_pow])
      rw [he] at hy
      change 4^t % 3 = 1 at hc
      omega
    · norm_num at hy
  · exact (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hx

end FiveSupplierSource

/-!
The path weights, edge estimates and 5-adic budget come from MatriX-'s PR #39114.
The argument below only needs that one supplier of 3 is large. This
proves the uniform supplier bound required by Aryan-Poonacha's PR #39239.
-/
namespace FiveFourSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 759 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 759) (by norm_num) (hlarge hd) hB (by norm_num [beta])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplier, after beta, beta_bounds, beta_pos.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ beta q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, beta q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, beta q ≤ beta 79 * beta 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, beta q ≤ ∏ q ∈ insert 79 U, beta q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ beta 79 := (beta_pos (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ beta 19 := (beta_pos (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ beta 19 := by norm_num [beta]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos hqP.1.two_le).le, beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (beta 79) (beta 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, beta q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ beta 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

set_option maxHeartbeats 4000000 in
theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 758 := by
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 759 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      beta c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound beta M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [beta])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, beta q ≤
      ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) beta]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [beta])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, beta q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  norm_num [beta] at htotal

theorem supplier_of_unitaryPerfect_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hq : q.Prime) (hqd : q ∣ n) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1) :
    q ≤ 758 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, hq5⟩
  exact supplier_le hP h5 E ha hqP hq3

end FiveFourSupplier



/-! Generic finite certificate checker adapted from MatriX- (PR #42675). -/
namespace FiveEvent
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(5^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*5^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*5^j := by
      have hpos : 0 < (2:Nat)^k*5^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*5^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(5^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*5^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*5^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=5 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_five.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=5 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hdvd : n ∣ 2^K*5^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*5^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 5
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*5^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=5 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 5 ∉ slots := fun hc => by have := (hp 5 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 5 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 5 Nat.prime_five
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=5
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp5 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end FiveEvent
namespace FiveLarge
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    FiveEvent.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (FiveEvent.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  FiveEvent.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 5^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    (FiveEvent.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 7 ≤ q ∧ (q ≤ s.last ∨ q ∈ cfg.fixed)
  future_prime : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 5^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num <;> ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 5 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 5 :=
      Finset.sum_le_sum (fun p hp => Nat.prime_five.factorization_pos_of_dvd (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 5 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt => by
    rcases (h.slots_prime p (List.mem_toFinset.mp hp)).2.2 with hm | hm
    · exact (not_lt_of_ge (hm.trans hx)) (hTx p hpt)
    · exact h.excluded p hpt hm)
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({5} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 7 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 5 ∣ p+1)
  let RM := R.filter (fun p => ¬ 5 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 5 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 5 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 5) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 5^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 7 ≤ c ∧ (c ≤ s.last ∨ c ∈ cfg.fixed) :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 5 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 5 ∉ e.consumed := fun hc => by have := (hcons 5 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 5 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      rcases (h.slots_prime e.p ho).2.2 with hle | hm
      · omega
      · exact h.excluded e.p hp hm
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 7 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,hle.imp_left (by intro hl; change c ≤ e.p; omega)⟩
    · exact ⟨hpp.1,hpp.2.1,Or.inl le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 5^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_five.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 5) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      FiveEvent.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      FiveEvent.cover_prime hcand hraw hppPrime hskip
        (fun q hq => FiveEvent.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end FiveLarge
namespace FivePreorder
open FiveLarge
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end FivePreorder
namespace FiveLarge
def fiveCfg (fixed : List Nat) : Cfg :=
  ⟨⟨62499999999999999999999999687,31300000000000000000000000000⟩, ⟨625,313⟩,60,fixed,by decide,by decide⟩
def fiveRoot (fixed slots : List Nat) (b : Nat) : St :=
  ⟨3,slots,b,⟨(fixed.map (·+1)).prod,fixed.prod⟩⟩
end FiveLarge

namespace FiveLarge
open FivePreorder
set_option maxRecDepth 100000 in
private def steps29 : List Step := [
.node 3 8 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 13 44 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 85 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 152 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨151,3,0,[19]⟩],
.node 37 279 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 69 586 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨463,4,0,[29]⟩,⟨487,3,0,[61]⟩],
.node 1583 13455 [⟨1663,7,0,[13]⟩,⟨1951,5,0,[61]⟩,⟨6343,3,0,[13,61]⟩,⟨7591,3,0,[13,73]⟩,⟨8191,13,0,[]⟩,⟨8467,2,0,[29,73]⟩,⟨9343,7,0,[73]⟩],
.node 33210 313419 [⟨33871,4,0,[29,73]⟩,⟨131071,17,0,[]⟩,⟨149503,11,0,[73]⟩,⟨242797,1,0,[73,1663]⟩],
.node 1704183 10651143 [⟨3405823,11,0,[1663]⟩,⟨7995391,17,0,[61]⟩],
.node 3410913 21318206 [⟨7995391,17,0,[61]⟩],
.node 7995391 35979259 [⟨15990781,1,0,[7995391]⟩],
.node 15990781 57966581 [],
.node 7995391 11993086 [],
.node 131071 532475 [⟨149503,11,0,[73]⟩,⟨242797,1,0,[73,1663]⟩,⟨499711,13,0,[61]⟩,⟨524287,19,0,[]⟩],
.node 149503 672763 [⟨499711,13,0,[61]⟩,⟨524287,19,0,[]⟩],
.node 499711 687102 [⟨524287,19,0,[]⟩],
.node 524287 1015806 [],
.node 524287 851966 [],
.node 242797 561467 [⟨485593,1,0,[242797]⟩,⟨499711,13,0,[61]⟩,⟨524287,19,0,[]⟩],
.node 485593 546292 [⟨499711,13,0,[61]⟩,⟨524287,19,0,[]⟩],
.node 499711 530942 [⟨524287,19,0,[]⟩],
.node 524287 622590 [],
.node 524287 589822 [],
.node 499711 530942 [⟨524287,19,0,[]⟩],
.node 524287 589822 [],
.node 524287 557054 [],
.node 499711 530942 [⟨524287,19,0,[]⟩],
.node 524287 557054 [⟨541951,8,0,[29,73]⟩],
.node 541951 541951 [],
.node 524287 557054 [⟨541951,8,0,[29,73]⟩],
.node 541951 541951 [],
.node 149503 429820 [],
.node 242797 242797 [],
.node 8415 87305 [⟨8467,2,0,[29,73]⟩,⟨9343,7,0,[73]⟩,⟨15607,3,0,[1951]⟩,⟨30367,5,0,[13,73]⟩,⟨33871,4,0,[29,73]⟩],
.node 1374829 8592681 [⟨3995647,11,0,[1951]⟩,⟨4335103,9,0,[8467]⟩],
.node 3995647 12985852 [⟨4335103,9,0,[8467]⟩],
.node 4335103 25197785 [],
.node 4335103 12463420 [],
.node 84747 720349 [⟨131071,17,0,[]⟩,⟨249727,7,0,[1951]⟩,⟨386047,10,0,[13,29]⟩,⟨524287,19,0,[]⟩],
.node 239791 2487831 [⟨249727,7,0,[1951]⟩,⟨386047,10,0,[13,29]⟩,⟨524287,19,0,[]⟩,⟨1900543,16,0,[29]⟩],
.node 6027301 62533247 [⟨13631383,3,0,[13,131071]⟩,⟨17340607,6,0,[29,9343]⟩,⟨24707071,16,0,[13,29]⟩],
.node 13631383 91159873 [⟨17340607,6,0,[29,9343]⟩],
.node 28666874 179167962 [⟨127860223,9,0,[249727]⟩],
.node 127860223 223755390 [],
.node 17340607 78032731 [⟨67108351,9,0,[131071]⟩],
.node 67108351 79691166 [],
.node 24707071 66400252 [],
.node 632942 5380007 [⟨3995647,11,0,[1951]⟩,⟨4194271,5,0,[131071]⟩],
.node 3995647 5743742 [⟨4194271,5,0,[131071]⟩],
.node 4194271 6815690 [],
.node 4194271 5504980 [],
.node 524287 5439477 [⟨1048573,1,0,[524287]⟩,⟨1900543,16,0,[29]⟩,⟨3995647,11,0,[1951]⟩,⟨4194271,5,0,[131071]⟩,⟨4335151,4,0,[29,9343]⟩],
.node 1048573 9895907 [⟨1900543,16,0,[29]⟩,⟨3995647,11,0,[1951]⟩,⟨4194271,5,0,[131071]⟩,⟨4335151,4,0,[29,9343]⟩],
.node 1900543 16154615 [⟨3995647,11,0,[1951]⟩,⟨4194271,5,0,[131071]⟩,⟨13631383,3,0,[13,131071]⟩],
.node 3995647 23224697 [⟨4194271,5,0,[131071]⟩,⟨13631383,3,0,[13,131071]⟩],
.node 4194271 43515561 [⟨33554167,3,0,[4194271]⟩],
.node 33554167 44039843 [],
.node 13631383 21299035 [],
.node 4194271 22544206 [],
.node 13631383 13631383 [],
.node 3995647 11487484 [⟨4194271,5,0,[131071]⟩,⟨4335151,4,0,[29,9343]⟩],
.node 4194271 15204232 [⟨4335151,4,0,[29,9343]⟩],
.node 4335151 17340604 [⟨8670301,1,0,[4335151]⟩],
.node 8670301 21675752 [],
.node 4335151 12463558 [⟨8670301,1,0,[4335151]⟩],
.node 8670301 13547344 [],
.node 4194271 11272102 [⟨4335151,4,0,[29,9343]⟩],
.node 4335151 12463558 [⟨8670301,1,0,[4335151]⟩],
.node 8670301 13547344 [],
.node 4335151 10025036 [⟨8670301,1,0,[4335151]⟩],
.node 8670301 9754088 [],
.node 1900543 7245820 [⟨3995647,11,0,[1951]⟩,⟨4194271,5,0,[131071]⟩],
.node 3995647 8490749 [⟨4194271,5,0,[131071]⟩],
.node 4194271 9699251 [],
.node 4194271 8126400 [],
.node 3995647 5743742 [⟨4194271,5,0,[131071]⟩,⟨4335151,4,0,[29,9343]⟩],
.node 4194271 6291406 [⟨4335151,4,0,[29,9343]⟩],
.node 4335151 4877044 [],
.node 4335151 4877044 [],
.node 4194271 5767122 [⟨4335151,4,0,[29,9343]⟩],
.node 4335151 4606097 [],
.node 4335151 4606097 [],
.node 1900543 2613246 [],
.node 249727 1123771 [⟨386047,10,0,[13,29]⟩,⟨524287,19,0,[]⟩],
.node 386047 1182268 [⟨524287,19,0,[]⟩],
.node 524287 2588666 [⟨1048573,1,0,[524287]⟩],
.node 1048573 3604469 [],
.node 524287 1703932 [⟨1048573,1,0,[524287]⟩],
.node 1048573 2031610 [⟨1900543,16,0,[29]⟩],
.node 1900543 2138110 [],
.node 386047 627326 [⟨524287,19,0,[]⟩],
.node 524287 1114109 [⟨1048573,1,0,[524287]⟩],
.node 1048573 1114108 [],
.node 524287 1015806 [],
.node 18262 172347 [⟨30367,5,0,[13,73]⟩,⟨33871,4,0,[29,73]⟩,⟨110083,2,0,[13,29,73]⟩,⟨131071,17,0,[]⟩,⟨149503,11,0,[73]⟩],
.node 45820 346513 [⟨60733,1,0,[30367]⟩,⟨131071,17,0,[]⟩],
.node 186605 1166281 [⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩],
.node 499423 1810408 [⟨524287,19,0,[]⟩],
.node 690017 5865144 [⟨1048573,1,0,[524287]⟩,⟨1900543,16,0,[29]⟩],
.node 2017918 17152303 [],
.node 1900543 9383930 [],
.node 524287 2359291 [⟨1048573,1,0,[524287]⟩,⟨1900543,16,0,[29]⟩],
.node 1048573 3211254 [⟨1900543,16,0,[29]⟩],
.node 1900543 4395005 [],
.node 1900543 2613246 [],
.node 131071 589819 [⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩],
.node 499423 593064 [⟨524287,19,0,[]⟩],
.node 524287 950270 [],
.node 524287 786430 [],
.node 39633 282385 [⟨67741,1,0,[33871]⟩,⟨131071,17,0,[]⟩,⟨270967,3,0,[33871]⟩],
.node 95520 597000 [⟨131071,17,0,[]⟩,⟨405781,1,0,[13,15607]⟩,⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩,⟨541927,3,0,[67741]⟩],
.node 352180 2993530 [⟨405781,1,0,[13,15607]⟩,⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩,⟨541927,3,0,[67741]⟩],
.node 2666201 16663756 [⟨4194271,5,0,[131071]⟩],
.node 7318233 45738956 [⟨33554167,3,0,[4194271]⟩],
.node 33554167 54525521 [],
.node 1194546 10153641 [⟨4194271,5,0,[131071]⟩],
.node 4194271 13631380 [],
.node 1072851 11130828 [⟨4194271,5,0,[131071]⟩,⟨6492511,5,0,[13,15607]⟩],
.node 4194271 15204232 [⟨6492511,5,0,[13,15607]⟩],
.node 6492511 15013931 [],
.node 6492511 9738766 [],
.node 1005852 8549742 [⟨4194271,5,0,[131071]⟩,⟨6492511,5,0,[13,15607]⟩],
.node 4194271 11272102 [⟨6492511,5,0,[13,15607]⟩],
.node 6492511 9332984 [],
.node 6492511 6492511 [],
.node 405781 532587 [⟨524287,19,0,[]⟩],
.node 524287 983038 [⟨541927,3,0,[67741]⟩,⟨811561,1,0,[405781]⟩],
.node 541927 1456428 [⟨811561,1,0,[405781]⟩,⟨1048573,1,0,[524287]⟩],
.node 811561 2028902 [⟨1048573,1,0,[524287]⟩],
.node 1048573 3014647 [],
.node 1048573 1769466 [],
.node 811561 1115896 [⟨1048573,1,0,[524287]⟩],
.node 1048573 1179644 [],
.node 499423 624278 [⟨524287,19,0,[]⟩,⟨541927,3,0,[67741]⟩],
.node 524287 1310717 [⟨541927,3,0,[67741]⟩,⟨1048573,1,0,[524287]⟩],
.node 541927 1761262 [⟨1048573,1,0,[524287]⟩],
.node 1048573 2228217 [],
.node 1048573 1310716 [],
.node 541927 745149 [],
.node 524287 917502 [⟨541927,3,0,[67741]⟩],
.node 541927 1253205 [⟨1048573,1,0,[524287]⟩],
.node 1048573 1310716 [],
.node 541927 609667 [],
.node 131071 532475 [⟨270967,3,0,[33871]⟩,⟨405781,1,0,[13,15607]⟩,⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩],
.node 270967 575804 [⟨405781,1,0,[13,15607]⟩,⟨499423,5,0,[15607]⟩,⟨524287,19,0,[]⟩],
.node 405781 532587 [⟨524287,19,0,[]⟩],
.node 524287 786430 [],
.node 499423 624278 [⟨524287,19,0,[]⟩],
.node 524287 1015806 [],
.node 524287 819198 [],
.node 405781 456503 [],
.node 499423 530636 [⟨524287,19,0,[]⟩],
.node 524287 622590 [],
.node 524287 589822 [],
.node 270967 287902 [],
.node 110083 116963 [],
.node 131071 229374 [⟨149503,11,0,[73]⟩],
.node 149503 270974 [],
.node 149503 168190 [],
.node 30367 92998 [⟨60733,1,0,[30367]⟩],
.node 60733 121466 [],
.node 33871 91027 [⟨67741,1,0,[33871]⟩],
.node 67741 101611 [],
.node 6343 13478 [⟨8191,13,0,[]⟩,⟨8467,2,0,[29,73]⟩,⟨9343,7,0,[73]⟩],
.node 8191 25084 [⟨8467,2,0,[29,73]⟩,⟨9343,7,0,[73]⟩,⟨16381,1,0,[8191]⟩],
.node 8467 29104 [⟨16381,1,0,[8191]⟩],
.node 16381 40952 [],
.node 9343 35620 [⟨16381,1,0,[8191]⟩],
.node 16381 50166 [],
.node 16381 28666 [],
.node 8467 8467 [],
.node 9343 16934 [],
.node 7591 11860 [⟨8191,13,0,[]⟩],
.node 8191 23548 [⟨16381,1,0,[8191]⟩],
.node 16381 25594 [],
.node 8191 20477 [⟨8467,2,0,[29,73]⟩,⟨9343,7,0,[73]⟩,⟨16381,1,0,[8191]⟩],
.node 8467 22754 [⟨16381,1,0,[8191]⟩],
.node 16381 24571 [],
.node 9343 26860 [⟨16381,1,0,[8191]⟩],
.node 16381 30714 [],
.node 16381 22523 [],
.node 8467 11112 [],
.node 9343 15182 [],
.node 218 2057 [⟨463,4,0,[29]⟩,⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩,⟨1951,5,0,[61]⟩],
.node 463 3935 [⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩,⟨1951,5,0,[61]⟩],
.node 2730 23205 [⟨7621,1,0,[37,103]⟩,⟨8191,13,0,[]⟩,⟨13183,7,0,[103]⟩,⟨15583,5,0,[487]⟩],
.node 7621 29055 [⟨8191,13,0,[]⟩,⟨15241,1,0,[7621]⟩,⟨15583,5,0,[487]⟩],
.node 8854 91860 [⟨15241,1,0,[7621]⟩,⟨15583,5,0,[487]⟩,⟨16381,1,0,[8191]⟩,⟨59263,7,0,[463]⟩],
.node 21133 199442 [⟨59263,7,0,[463]⟩,⟨131071,17,0,[]⟩],
.node 59263 318538 [⟨131071,17,0,[]⟩,⟨262111,5,0,[8191]⟩],
.node 131071 532475 [⟨262111,5,0,[8191]⟩,⟨524287,19,0,[]⟩],
.node 262111 556985 [⟨524221,1,0,[262111]⟩,⟨524287,19,0,[]⟩],
.node 524221 556984 [⟨524287,19,0,[]⟩],
.node 524287 720894 [],
.node 524287 688126 [],
.node 524287 557054 [],
.node 262111 327638 [],
.node 131071 303101 [⟨262111,5,0,[8191]⟩],
.node 262111 294874 [],
.node 20509 193553 [⟨59263,7,0,[463]⟩,⟨131071,17,0,[]⟩],
.node 59263 292610 [⟨131071,17,0,[]⟩,⟨243871,5,0,[7621]⟩,⟨262111,5,0,[8191]⟩],
.node 131071 499708 [⟨243871,5,0,[7621]⟩,⟨262111,5,0,[8191]⟩],
.node 243871 563951 [⟨262111,5,0,[8191]⟩,⟨487741,1,0,[243871]⟩,⟨524287,19,0,[]⟩],
.node 262111 655277 [⟨487741,1,0,[243871]⟩,⟨524221,1,0,[262111]⟩,⟨524287,19,0,[]⟩],
.node 487741 670643 [⟨524221,1,0,[262111]⟩,⟨524287,19,0,[]⟩],
.node 524221 720803 [⟨524287,19,0,[]⟩],
.node 524287 1212413 [⟨1048573,1,0,[524287]⟩],
.node 1048573 1179644 [],
.node 524287 950270 [],
.node 524221 655276 [⟨524287,19,0,[]⟩],
.node 524287 950270 [],
.node 524287 819198 [],
.node 487741 548708 [⟨524287,19,0,[]⟩],
.node 524287 655358 [],
.node 524287 622590 [],
.node 262111 556985 [⟨524221,1,0,[262111]⟩,⟨524287,19,0,[]⟩],
.node 524221 556984 [⟨524287,19,0,[]⟩],
.node 524287 655358 [],
.node 524287 622590 [],
.node 243871 304838 [⟨262111,5,0,[8191]⟩],
.node 262111 327638 [],
.node 262111 294874 [],
.node 131071 278525 [⟨243871,5,0,[7621]⟩,⟨262111,5,0,[8191]⟩],
.node 243871 289596 [⟨262111,5,0,[8191]⟩],
.node 262111 294874 [],
.node 262111 278492 [],
.node 19273 181888 [⟨59263,7,0,[463]⟩,⟨131071,17,0,[]⟩],
.node 59263 266683 [⟨131071,17,0,[]⟩,⟨243871,5,0,[7621]⟩],
.node 131071 425980 [⟨243871,5,0,[7621]⟩],
.node 243871 518225 [⟨487741,1,0,[243871]⟩],
.node 487741 548708 [⟨524287,19,0,[]⟩],
.node 524287 524287 [],
.node 243871 274354 [],
.node 131071 245758 [⟨243871,5,0,[7621]⟩],
.node 243871 243871 [],
.node 59263 100006 [],
.node 15241 40959 [⟨15583,5,0,[487]⟩],
.node 15583 70123 [⟨59263,7,0,[463]⟩],
.node 59263 77782 [],
.node 15583 41878 [],
.node 8191 47609 [⟨13183,7,0,[103]⟩,⟨15583,5,0,[487]⟩,⟨16381,1,0,[8191]⟩,⟨34261,1,0,[37,463]⟩,⟨36037,1,0,[37,487]⟩],
.node 13183 70858 [⟨15583,5,0,[487]⟩,⟨16381,1,0,[8191]⟩,⟨34261,1,0,[37,463]⟩,⟨36037,1,0,[37,487]⟩,⟨59263,7,0,[463]⟩],
.node 15583 117846 [⟨16381,1,0,[8191]⟩,⟨34261,1,0,[37,463]⟩,⟨59263,7,0,[463]⟩],
.node 23218 262653 [⟨34261,1,0,[37,463]⟩,⟨59263,7,0,[463]⟩,⟨131071,17,0,[]⟩],
.node 72044 612374 [⟨131071,17,0,[]⟩,⟨524287,19,0,[]⟩],
.node 159979 1659781 [⟨524287,19,0,[]⟩,⟨1096351,5,0,[34261]⟩],
.node 524287 2818042 [⟨1048573,1,0,[524287]⟩,⟨1096351,5,0,[34261]⟩,⟨1994623,7,0,[15583]⟩],
.node 1048573 3604469 [⟨1096351,5,0,[34261]⟩,⟨1994623,7,0,[15583]⟩],
.node 1096351 4933579 [⟨1994623,7,0,[15583]⟩,⟨4194271,5,0,[131071]⟩],
.node 1994623 6108532 [⟨4194271,5,0,[131071]⟩],
.node 4194271 6815690 [],
.node 4194271 5242838 [],
.node 1994623 4238573 [⟨4194271,5,0,[131071]⟩],
.node 4194271 4194271 [],
.node 1096351 3563140 [⟨1994623,7,0,[15583]⟩],
.node 1994623 4238573 [⟨4194271,5,0,[131071]⟩],
.node 4194271 4194271 [],
.node 1994623 3116598 [],
.node 1096351 1850092 [],
.node 524287 819198 [],
.node 59263 448176 [⟨131071,17,0,[]⟩],
.node 131071 647162 [⟨524287,19,0,[]⟩],
.node 524287 819198 [],
.node 131071 401404 [],
.node 34261 137044 [⟨68521,1,0,[34261]⟩,⟨131071,17,0,[]⟩],
.node 68521 145606 [⟨131071,17,0,[]⟩],
.node 131071 196606 [],
.node 131071 147454 [],
.node 59263 137045 [⟨131071,17,0,[]⟩],
.node 131071 147454 [],
.node 16381 116714 [⟨34261,1,0,[37,463]⟩,⟨36037,1,0,[37,487]⟩,⟨59263,7,0,[463]⟩],
.node 34261 137044 [⟨68521,1,0,[34261]⟩,⟨131071,17,0,[]⟩],
.node 68521 137042 [⟨131071,17,0,[]⟩],
.node 131071 188414 [],
.node 131071 139262 [],
.node 36037 137391 [⟨59263,7,0,[463]⟩,⟨72073,1,0,[36037]⟩,⟨131071,17,0,[]⟩],
.node 59263 137045 [⟨72073,1,0,[36037]⟩,⟨131071,17,0,[]⟩],
.node 72073 180182 [⟨131071,17,0,[]⟩],
.node 131071 278525 [],
.node 131071 188414 [],
.node 72073 135136 [⟨131071,17,0,[]⟩],
.node 131071 172030 [],
.node 131071 139262 [],
.node 59263 137045 [⟨131071,17,0,[]⟩],
.node 131071 147454 [],
.node 34261 66380 [],
.node 36037 65316 [⟨59263,7,0,[463]⟩],
.node 59263 70374 [],
.node 59263 70374 [],
.node 15583 62332 [⟨16381,1,0,[8191]⟩,⟨34261,1,0,[37,463]⟩,⟨59263,7,0,[463]⟩],
.node 16381 102381 [⟨34261,1,0,[37,463]⟩,⟨59263,7,0,[463]⟩],
.node 34261 117772 [⟨68521,1,0,[34261]⟩],
.node 68521 132759 [⟨131071,17,0,[]⟩],
.node 131071 147454 [],
.node 59263 125933 [⟨121951,5,0,[37,103]⟩],
.node 121951 121951 [],
.node 34261 59956 [],
.node 59263 62966 [],
.node 16381 62452 [⟨34261,1,0,[37,463]⟩,⟨36037,1,0,[37,487]⟩,⟨59263,7,0,[463]⟩],
.node 34261 57814 [],
.node 36037 56307 [],
.node 59263 62966 [],
.node 34261 36402 [],
.node 36037 36037 [],
.node 13183 30485 [⟨15583,5,0,[487]⟩],
.node 15583 38957 [⟨34261,1,0,[37,463]⟩],
.node 34261 34261 [],
.node 15583 28244 [],
.node 830 8611 [⟨1951,5,0,[61]⟩,⟨4513,1,0,[37,61]⟩,⟨8191,13,0,[]⟩],
.node 1951 12193 [⟨8191,13,0,[]⟩],
.node 8191 18941 [⟨15607,3,0,[1951]⟩,⟨16381,1,0,[8191]⟩],
.node 15607 19508 [⟨16381,1,0,[8191]⟩],
.node 16381 20476 [],
.node 16381 19452 [],
.node 4513 8179 [],
.node 8191 8702 [],
.node 1951 4877 [],
.node 487 3682 [⟨823,3,0,[103]⟩],
.node 823 7766 [],
.node 823 2674 [⟨1951,5,0,[61]⟩],
.node 1951 2926 [],
.node 1951 1951 [],
.node 155 1752 [⟨463,4,0,[29]⟩,⟨487,3,0,[61]⟩,⟨1663,7,0,[13]⟩],
.node 463 2690 [⟨487,3,0,[61]⟩,⟨1663,7,0,[13]⟩,⟨1951,5,0,[61]⟩],
.node 487 5508 [⟨1663,7,0,[13]⟩,⟨3301,1,0,[13,127]⟩,⟨3847,3,0,[13,37]⟩],
.node 1663 8210 [⟨8191,13,0,[]⟩],
.node 8191 8191 [],
.node 3301 4744 [],
.node 3847 4327 [],
.node 1663 2910 [⟨1951,5,0,[61]⟩],
.node 1951 3414 [],
.node 1951 2804 [],
.node 487 2617 [⟨1663,7,0,[13]⟩],
.node 1663 2806 [],
.node 1663 1663 [],
.node 463 636 [⟨487,3,0,[61]⟩],
.node 487 730 [],
.node 487 608 [],
.node 73 488 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨463,4,0,[29]⟩],
.node 137 1164 [⟨463,4,0,[29]⟩,⟨823,3,0,[103]⟩,⟨991,5,0,[31]⟩],
.node 463 1678 [⟨823,3,0,[103]⟩,⟨991,5,0,[31]⟩],
.node 823 2365 [⟨991,5,0,[31]⟩],
.node 991 3220 [],
.node 991 2105 [],
.node 823 1337 [⟨991,5,0,[31]⟩],
.node 991 1610 [],
.node 991 1238 [],
.node 127 1198 [⟨463,4,0,[29]⟩,⟨991,5,0,[31]⟩],
.node 463 1591 [⟨991,5,0,[31]⟩],
.node 991 1796 [⟨1663,7,0,[13]⟩],
.node 1663 1766 [],
.node 991 1238 [],
.node 463 491 [],
.node 103 392 [⟨127,7,0,[]⟩],
.node 127 793 [⟨463,4,0,[29]⟩],
.node 463 983 [⟨823,3,0,[103]⟩],
.node 823 1028 [⟨991,5,0,[31]⟩],
.node 991 991 [],
.node 127 460 [],
.node 61 198 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩,⟨151,3,0,[19]⟩],
.node 103 276 [⟨127,7,0,[]⟩,⟨151,3,0,[19]⟩],
.node 127 436 [⟨151,3,0,[19]⟩],
.node 151 604 [⟨463,4,0,[29]⟩,⟨487,3,0,[61]⟩],
.node 463 665 [⟨487,3,0,[61]⟩],
.node 487 760 [],
.node 487 669 [],
.node 151 348 [],
.node 127 317 [⟨151,3,0,[19]⟩],
.node 151 405 [],
.node 151 226 [],
.node 103 160 [⟨127,7,0,[]⟩,⟨151,3,0,[19]⟩],
.node 127 254 [⟨151,3,0,[19]⟩],
.node 151 320 [],
.node 151 169 [],
.node 127 198 [⟨151,3,0,[19]⟩],
.node 151 216 [],
.node 151 151 [],
.node 37 127 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 127 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 134 [⟨127,7,0,[]⟩],
.node 127 269 [],
.node 127 190 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 150 [],
.node 127 134 [],
.node 31 88 [⟨61,1,0,[31]⟩],
.node 61 102 [],
.node 19 34 [⟨31,5,0,[]⟩],
.node 31 71 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 92 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
.node 61 110 [⟨73,1,0,[37]⟩],
.node 73 127 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 73 100 [],
.node 61 72 [],
.node 31 40 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_29 : ¬ Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) :=
  close_chunk (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) steps29 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps41 : List Step := [
.node 3 33 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 60 [⟨37,1,0,[19]⟩],
.node 37 85 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
.node 61 91 [⟨73,1,0,[37]⟩],
.node 73 104 [],
.node 73 86 [],
.node 31 34 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_41 : ¬ Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) :=
  close_chunk (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) steps41 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps83 : List Step := [
.node 3 27 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 44 [⟨37,1,0,[19]⟩],
.node 37 52 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_83 : ¬ Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) :=
  close_chunk (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) steps83 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps113 : List Step := [
.node 3 8 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 44 [⟨31,5,0,[]⟩],
.node 31 106 [⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩],
.node 61 129 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 190 [],
.node 127 150 [],
.node 103 109 [],
.node 31 40 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_113 : ¬ Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) :=
  close_chunk (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) steps113 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps149 : List Step := [
.node 3 3 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_149 : ¬ Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) :=
  close_chunk (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) steps149 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps167 : List Step := [
.node 3 25 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 38 [⟨37,1,0,[19]⟩],
.node 37 39 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_167 : ¬ Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) :=
  close_chunk (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) steps167 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps191 : List Step := [
.node 3 13 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 13 42 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 64 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 124 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩],
.node 37 149 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 221 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 360 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 553 [⟨127,7,0,[]⟩,⟨487,3,0,[61]⟩],
.node 127 1079 [⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩],
.node 487 1308 [⟨823,3,0,[103]⟩,⟨1279,8,1,[]⟩],
.node 823 1440 [⟨1279,8,1,[]⟩],
.node 1279 1518 [],
.node 1279 1279 [],
.node 823 1131 [],
.node 487 547 [],
.node 127 571 [⟨487,3,0,[61]⟩],
.node 487 608 [],
.node 103 295 [⟨127,7,0,[]⟩],
.node 127 484 [],
.node 127 340 [],
.node 73 209 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 276 [⟨127,7,0,[]⟩],
.node 127 436 [],
.node 127 317 [],
.node 103 180 [⟨127,7,0,[]⟩],
.node 127 293 [],
.node 127 214 [],
.node 61 129 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 134 [⟨127,7,0,[]⟩],
.node 127 206 [⟨151,3,0,[19]⟩],
.node 151 245 [],
.node 127 166 [⟨151,3,0,[19]⟩],
.node 151 178 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 37 92 [⟨73,1,0,[37]⟩],
.node 73 95 [],
.node 31 71 [⟨61,1,0,[31]⟩],
.node 61 72 [],
.node 19 34 [⟨31,5,0,[]⟩],
.node 31 56 [⟨37,1,0,[19]⟩],
.node 37 71 [⟨61,1,0,[31]⟩],
.node 61 76 [⟨73,1,0,[37]⟩],
.node 73 77 [],
.node 31 38 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_191 : ¬ Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) :=
  close_chunk (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) steps191 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps227 : List Step := [
.node 3 8 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 42 [⟨31,5,0,[]⟩],
.node 31 94 [⟨61,1,0,[31]⟩],
.node 61 122 [⟨103,3,0,[13]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 31 38 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_227 : ¬ Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) :=
  close_chunk (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) steps227 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps239 : List Step := [
.node 3 7 [⟨7,3,0,[]⟩],
.node 7 25 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩],
.node 13 32 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 40 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 94 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 152 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 237 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 373 [⟨127,7,0,[]⟩],
.node 127 848 [⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩],
.node 487 943 [⟨823,3,0,[103]⟩],
.node 823 1028 [],
.node 823 823 [],
.node 127 460 [],
.node 103 199 [⟨127,7,0,[]⟩],
.node 127 364 [],
.node 127 254 [],
.node 73 141 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 180 [⟨127,7,0,[]⟩],
.node 127 340 [],
.node 127 230 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 198 [],
.node 127 150 [],
.node 61 118 [⟨103,3,0,[13]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 37 46 [],
.node 31 46 [],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 38 [⟨37,1,0,[19]⟩],
.node 37 37 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_239 : ¬ Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) :=
  close_chunk (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) steps239 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps311 : List Step := [
.node 5 31 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 40 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 88 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 61 152 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 223 [⟨127,7,0,[]⟩],
.node 127 412 [],
.node 127 238 [],
.node 73 131 [⟨127,7,0,[]⟩],
.node 127 214 [],
.node 127 150 [],
.node 61 114 [],
.node 37 43 [],
.node 31 46 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_311 : ¬ Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) :=
  close_chunk (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) steps311 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps383 : List Step := [
.node 3 13 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 13 39 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 61 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 118 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩],
.node 37 141 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 198 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 278 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 412 [⟨127,7,0,[]⟩],
.node 127 848 [⟨487,3,0,[61]⟩,⟨823,3,0,[103]⟩],
.node 487 1034 [⟨823,3,0,[103]⟩],
.node 823 1079 [],
.node 823 874 [],
.node 127 484 [],
.node 103 257 [⟨127,7,0,[]⟩],
.node 127 412 [],
.node 127 293 [],
.node 73 182 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 237 [⟨127,7,0,[]⟩],
.node 127 364 [],
.node 127 269 [],
.node 103 154 [⟨127,7,0,[]⟩],
.node 127 238 [],
.node 127 190 [],
.node 61 129 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 182 [⟨151,3,0,[19]⟩],
.node 151 197 [],
.node 127 150 [],
.node 103 121 [],
.node 37 85 [⟨73,1,0,[37]⟩],
.node 73 86 [],
.node 31 71 [⟨61,1,0,[31]⟩],
.node 61 68 [],
.node 19 33 [⟨31,5,0,[]⟩],
.node 31 54 [⟨37,1,0,[19]⟩],
.node 37 66 [⟨61,1,0,[31]⟩],
.node 61 72 [],
.node 31 36 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_383 : ¬ Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) :=
  close_chunk (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) steps383 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps389 : List Step := [
.node 5 22 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 54 [⟨37,1,0,[19]⟩],
.node 37 92 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
.node 61 129 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 131 [⟨127,7,0,[]⟩],
.node 127 293 [],
.node 127 150 [],
.node 73 127 [⟨127,7,0,[]⟩],
.node 127 127 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_389 : ¬ Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) :=
  close_chunk (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) steps389 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps419 : List Step := [
.node 3 12 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_419 : ¬ Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) :=
  close_chunk (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) steps419 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps443 : List Step := [
.node 3 9 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 52 [⟨31,5,0,[]⟩],
.node 31 139 [⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 140 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 167 [⟨127,7,0,[]⟩],
.node 127 317 [],
.node 127 222 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 166 [],
.node 127 142 [],
.node 31 46 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_443 : ¬ Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) :=
  close_chunk (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) steps443 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps479 : List Step := [
.node 3 7 [⟨7,3,0,[]⟩],
.node 7 25 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩],
.node 13 32 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 38 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 88 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 140 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 209 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 295 [⟨127,7,0,[]⟩],
.node 127 682 [⟨487,3,0,[61]⟩],
.node 487 730 [],
.node 127 364 [],
.node 103 167 [⟨127,7,0,[]⟩],
.node 127 317 [],
.node 127 214 [],
.node 73 127 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 154 [⟨127,7,0,[]⟩],
.node 127 293 [],
.node 127 198 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 166 [],
.node 127 142 [],
.node 61 106 [⟨103,3,0,[13]⟩],
.node 103 109 [],
.node 37 41 [],
.node 31 44 [],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 34 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_479 : ¬ Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) :=
  close_chunk (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) steps479 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps569 : List Step := [
.node 3 7 [⟨7,3,0,[]⟩],
.node 7 17 [⟨13,1,0,[7]⟩],
.node 13 32 [⟨31,5,0,[]⟩],
.node 31 52 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_569 : ¬ Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) :=
  close_chunk (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) steps569 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps599 : List Step := [
.node 3 3 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_599 : ¬ Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) :=
  close_chunk (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) steps599 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps617 : List Step := [
.node 5 31 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 43 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 100 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 61 175 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 292 [⟨127,7,0,[]⟩],
.node 127 626 [⟨487,3,0,[61]⟩],
.node 487 638 [],
.node 127 317 [],
.node 73 168 [⟨127,7,0,[]⟩],
.node 127 269 [],
.node 127 174 [],
.node 61 129 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 37 50 [],
.node 31 50 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_617 : ¬ Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) :=
  close_chunk (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) steps617 [] (by decide) (closed_nil _)
set_option maxRecDepth 100000 in
private def steps743 : List Step := [
.node 3 15 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩],
.node 13 49 [⟨19,2,1,[]⟩],
.node 19 85 [⟨37,1,0,[19]⟩],
.node 37 127 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 127 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 141 [⟨127,7,0,[]⟩],
.node 127 269 [],
.node 127 190 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 158 [],
.node 127 134 [],
.node 19 40 [⟨37,1,0,[19]⟩],
.node 37 43 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_743 : ¬ Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) :=
  close_chunk (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) steps743 [] (by decide) (closed_nil _)
end FiveLarge

namespace FiveBridge
open Finset FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 5 ^ 4) * (∏ p ∈ P, (p+1)) = 2 ^ (a+1) * 5 ^ 4 * ∏ p ∈ P, p

structure Family (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five_out : 5 ∉ P
  supplier : q ∈ P
  seed : 313 ∈ P
  child : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ P
  unique : ∀ {p r c : ℕ}, p ∈ P → r ∈ P → c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ r+1 → p=r
  square : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → ¬ c*c ∣ p+1
  seed_used : ∀ p ∈ P, ¬ 313 ∣ p+1
  supplier_only : ∀ p ∈ P, 3 ∣ p+1 → p=q
  budget : ¬ 5^4 ∣ ∏ p ∈ P, (p+1)
  weight : (fiveCfg []).lower.val ≤ ∏ p ∈ P, (1+1/(p:ℚ)) ∧
    (∏ p ∈ P, (1+1/(p:ℚ))) < (fiveCfg []).upper.val

set_option maxRecDepth 4096 in
theorem family {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (hq : q ∈ P) (hq3 : 3 ∣ q+1) (E : Balance a P)
    (ha : 128 ≤ a) (hmod : a % 4 = 2) : Family P q := by
  classical
  obtain ⟨ch, _, un, _, _, sq, seed, used⟩ := facts hP hK54 E
  refine ⟨hP, h5, hq, seed 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun hp hc h2 h5' hd => ch _ hc h2 (by simpa using h5') _ hp hd,
    fun hp hr hc h2 h5' hd he => un _ hc h2 (by simpa using h5') _ hp _ hr hd he,
    fun hp hc h2 h5' => sq _ hc h2 (by simpa using h5') _ hp,
    used 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun p hp hd => un 3 (by decide) (by decide) (by decide) p hp q hq hd hq3, ?_, ?_⟩
  · have d : 5 ∣ 2^a+1 := by
      have ht := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) hmod
      simpa only [Nat.add_comm 1, show (2:ℕ)^2+1=5 by decide] using ht
    intro hpow
    apply kill_v5 hP h5 E d (Finset.Subset.refl P)
    obtain ⟨t, ht⟩ := hpow
    exact ⟨(1+5^4)*t, by rw [ht]; ring⟩
  · have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    have hfac : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    have ht : 0 < (2:ℚ)^a + 1 := by positivity
    have hc := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hc
    rw [pow_succ] at hc
    have eq : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (625/313:ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
      rw [hfac]
      field_simp [hprod.ne', ht.ne']
      norm_num at hc ⊢
      nlinarith only [hc]
    rw [eq]
    have hl : (2:ℚ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    constructor
    · rw [le_div_iff₀ ht]
      norm_num [fiveCfg, Frac.val] at hl ⊢
      linarith
    · rw [div_lt_iff₀ ht]
      norm_num [fiveCfg, Frac.val]
      <;> linarith

def seedCheck (f s : List ℕ) (b : ℕ) : Bool :=
  decide f.Nodup && decide s.Nodup && f.contains 3 &&
  s.all (fun c => decide (7 ≤ c) && f.contains c) &&
  f.all (fun c => s.contains c || c == 313 || f.any (fun p => decide (c ∣ p+1))) &&
  decide (b ≤ 3 ∧ 5^(3-b) ∣ (f.map (·+1)).prod)

theorem weight_list (f : List ℕ) (good : f.Nodup) (pos : ∀ c ∈ f, 0<c) :
    (((f.map (fun p : ℕ => p+1)).prod : ℕ) : ℚ) / (f.prod:ℚ) = ∏ p ∈ f.toFinset, (1+1/(p:ℚ)) := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨hout, hn⟩ := List.nodup_cons.mp good
    have hp : 0 < p := pos p (by simp)
    have ht : ∀ c ∈ f, 0<c := fun c hc => pos c (by simp [hc])
    have hd : f.prod ≠ 0 := List.prod_ne_zero (fun h => by have := ht 0 h; omega)
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hout), ← ih hn ht]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : (f.prod:ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp
    <;> ring

theorem start {P : Finset ℕ} {q b : ℕ} {f s : List ℕ} (fam : Family P q)
    (hcheck : seedCheck f s b = true) (hf : f.toFinset ⊆ P) :
    Viable (fiveCfg f) (fiveRoot f s b) := by
  classical
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, h3⟩, sub⟩, cover⟩, hb, hd⟩ := hcheck
  let T := P \ f.toFinset
  have memT {p : ℕ} (hp : p ∈ T) := Finset.mem_sdiff.mp hp
  have memF (p : ℕ) (hp : p ∈ f) : p ∈ P := hf (List.mem_toFinset.mpr hp)
  have pos (p : ℕ) (hp : p ∈ f) : 0 < p := (fam.prime p (memF p hp)).1.pos
  have hpw : 0 < f.prod := List.prod_pos pos
  have hmw : 0 < (f.map (·+1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; omega)
  have hw : (fiveRoot f s b).w.val * ∏ p ∈ T, (1+1/(p:ℚ)) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    rw [show (fiveRoot f s b).w.val = _ from weight_list f hn pos, mul_comm]
    exact Finset.prod_sdiff hf
  refine ⟨T, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hmw,hpw⟩, ?_, ?_⟩
  · exact le_rfl
  · intro c hc
    obtain ⟨hge, hcf⟩ := sub c hc
    exact ⟨(fam.prime c (memF c hcf)).1,hge,Or.inr hcf⟩
  · intro p hp
    obtain ⟨hpp,h2⟩ := fam.prime p (memT hp).1
    have h3p : p ≠ 3 := fun e => (memT hp).2 (e ▸ List.mem_toFinset.mpr h3)
    have h5p : p ≠ 5 := fun e => fam.five_out (e ▸ (memT hp).1)
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hpp.two_le
      have : p=4 ∨ p=6 := by omega
      rcases this with rfl | rfl <;> norm_num at hpp
    exact ⟨hpp,hp7,by change 3<p; omega⟩
  · intro p hp c hc h2 h5 hdiv
    have hcP := fam.child (memT hp).1 hc h2 h5 hdiv
    by_cases hcf : c ∈ f
    · rcases cover c hcf with (hcs | hseed) | ⟨r,hr,hd'⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hcs)
      · subst c; exact (fam.seed_used p (memT hp).1 hdiv).elim
      · have he := fam.unique (memT hp).1 (memF r hr) hc h2 h5 hdiv hd'
        exact ((memT hp).2 (he ▸ List.mem_toFinset.mpr hr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, by simpa using hcf⟩)
  · intro p hp r hr c hc h2 h5 d e
    exact fam.unique (memT hp).1 (memT hr).1 hc h2 h5 d e
  · intro p hp c hc h2 h5
    exact fam.square (memT hp).1 hc h2 h5
  · intro p hp
    exact fun h => (memT hp).2 (List.mem_toFinset.mpr h)
  · intro dv
    apply fam.budget
    change 5^(b+1) ∣ ∏ p ∈ P \ f.toFinset, (p+1) at dv
    have de : (f.map (·+1)).prod = ∏ p ∈ f.toFinset, (p+1) := by
      rw [List.prod_toFinset _ hn]
    rw [de] at hd
    have prod := Nat.mul_dvd_mul dv hd
    rw [← pow_add, show b+1+(3-b)=4 by omega, Finset.prod_sdiff hf] at prod
    exact prod
  · rw [hw]; exact fam.weight.1
  · rw [hw]; exact fam.weight.2

end FiveBridge

namespace FiveBridge
open Finset FiveLarge

private theorem case_11 {P : Finset ℕ} (fam : Family P 11) : Viable (fiveCfg [3,11,79,157,313]) (fiveRoot [3,11,79,157,313] [11] 2) := by
  have h11 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h11 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h11,h79,h157,h313⟩

private theorem case_17 {P : Finset ℕ} (fam : Family P 17) : False := by
  have h17 := fam.supplier
  exact fam.square h17 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_23 {P : Finset ℕ} (fam : Family P 23) : Viable (fiveCfg [3,23,79,157,313]) (fiveRoot [3,23,79,157,313] [23] 2) := by
  have h23 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h23 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h23,h79,h157,h313⟩

private theorem case_29 {P : Finset ℕ} (fam : Family P 29) : Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) := by
  have h29 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h29 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h29,h79,h157,h313⟩

private theorem case_41 {P : Finset ℕ} (fam : Family P 41) : Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := by
  have h41 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h41 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h41 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h41,h79,h157,h313⟩

private theorem case_47 {P : Finset ℕ} (fam : Family P 47) : Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2) := by
  have h47 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h47 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h47,h79,h157,h313⟩

private theorem case_53 {P : Finset ℕ} (fam : Family P 53) : False := by
  have h53 := fam.supplier
  exact fam.square h53 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_59 {P : Finset ℕ} (fam : Family P 59) : Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1) := by
  have h59 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h59 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h59,h79,h157,h313⟩

private theorem case_71 {P : Finset ℕ} (fam : Family P 71) : False := by
  have h71 := fam.supplier
  exact fam.square h71 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_83 {P : Finset ℕ} (fam : Family P 83) : Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := by
  have h83 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h83 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h83 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h83,h157,h313⟩

private theorem case_89 {P : Finset ℕ} (fam : Family P 89) : False := by
  have h89 := fam.supplier
  exact fam.square h89 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_101 {P : Finset ℕ} (fam : Family P 101) : False := by
  have h101 := fam.supplier
  have h17 : 17 ∈ P := fam.child h101 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 101) (fam.supplier_only 17 h17 (by decide))

private theorem case_107 {P : Finset ℕ} (fam : Family P 107) : False := by
  have h107 := fam.supplier
  exact fam.square h107 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_113 {P : Finset ℕ} (fam : Family P 113) : Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := by
  have h113 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h113 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h113 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h113,h157,h313⟩

private theorem case_131 {P : Finset ℕ} (fam : Family P 131) : False := by
  have h131 := fam.supplier
  have h11 : 11 ∈ P := fam.child h131 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 131) (fam.supplier_only 11 h11 (by decide))

private theorem case_137 {P : Finset ℕ} (fam : Family P 137) : False := by
  have h137 := fam.supplier
  have h23 : 23 ∈ P := fam.child h137 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 23 ≠ 137) (fam.supplier_only 23 h23 (by decide))

private theorem case_149 {P : Finset ℕ} (fam : Family P 149) : Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) := by
  have h149 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h149 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h149,h157,h313⟩

private theorem case_167 {P : Finset ℕ} (fam : Family P 167) : Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := by
  have h167 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h167 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h167 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h167,h313⟩

private theorem case_173 {P : Finset ℕ} (fam : Family P 173) : False := by
  have h173 := fam.supplier
  have h29 : 29 ∈ P := fam.child h173 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 173) (fam.supplier_only 29 h29 (by decide))

private theorem case_179 {P : Finset ℕ} (fam : Family P 179) : False := by
  have h179 := fam.supplier
  exact fam.square h179 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_191 {P : Finset ℕ} (fam : Family P 191) : Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) := by
  have h191 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h191 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h191,h313⟩

private theorem case_197 {P : Finset ℕ} (fam : Family P 197) : False := by
  have h197 := fam.supplier
  exact fam.square h197 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_227 {P : Finset ℕ} (fam : Family P 227) : Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := by
  have h227 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h227 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h227 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h227,h313⟩

private theorem case_233 {P : Finset ℕ} (fam : Family P 233) : False := by
  have h233 := fam.supplier
  exact fam.square h233 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_239 {P : Finset ℕ} (fam : Family P 239) : Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) := by
  have h239 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h239 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h239,h313⟩

private theorem case_251 {P : Finset ℕ} (fam : Family P 251) : False := by
  have h251 := fam.supplier
  exact fam.square h251 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_257 {P : Finset ℕ} (fam : Family P 257) : False := by
  have h257 := fam.supplier
  have h43 : 43 ∈ P := fam.child h257 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h43 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 257) (fam.supplier_only 11 h11 (by decide))

private theorem case_263 {P : Finset ℕ} (fam : Family P 263) : False := by
  have h263 := fam.supplier
  have h11 : 11 ∈ P := fam.child h263 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 263) (fam.supplier_only 11 h11 (by decide))

private theorem case_269 {P : Finset ℕ} (fam : Family P 269) : False := by
  have h269 := fam.supplier
  exact fam.square h269 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_281 {P : Finset ℕ} (fam : Family P 281) : False := by
  have h281 := fam.supplier
  have h47 : 47 ∈ P := fam.child h281 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 281) (fam.supplier_only 47 h47 (by decide))

private theorem case_293 {P : Finset ℕ} (fam : Family P 293) : False := by
  have h293 := fam.supplier
  exact fam.square h293 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_311 {P : Finset ℕ} (fam : Family P 311) : Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := by
  have h311 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h311 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h311 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h311,h313⟩

private theorem case_317 {P : Finset ℕ} (fam : Family P 317) : False := by
  have h317 := fam.supplier
  have h53 : 53 ∈ P := fam.child h317 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 53 ≠ 317) (fam.supplier_only 53 h53 (by decide))

private theorem case_347 {P : Finset ℕ} (fam : Family P 347) : False := by
  have h347 := fam.supplier
  have h29 : 29 ∈ P := fam.child h347 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 347) (fam.supplier_only 29 h29 (by decide))

private theorem case_353 {P : Finset ℕ} (fam : Family P 353) : False := by
  have h353 := fam.supplier
  have h59 : 59 ∈ P := fam.child h353 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 59 ≠ 353) (fam.supplier_only 59 h59 (by decide))

private theorem case_359 {P : Finset ℕ} (fam : Family P 359) : False := by
  have h359 := fam.supplier
  exact fam.square h359 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_383 {P : Finset ℕ} (fam : Family P 383) : Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) := by
  have h383 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h383 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h383⟩

private theorem case_389 {P : Finset ℕ} (fam : Family P 389) : Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := by
  have h389 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h389 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h389 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h313,h389⟩

private theorem case_401 {P : Finset ℕ} (fam : Family P 401) : False := by
  have h401 := fam.supplier
  have h67 : 67 ∈ P := fam.child h401 (by norm_num) (by decide) (by decide) (by decide)
  have h17 : 17 ∈ P := fam.child h67 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 401) (fam.supplier_only 17 h17 (by decide))

private theorem case_419 {P : Finset ℕ} (fam : Family P 419) : Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := by
  have h419 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h419 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h419 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h313,h419⟩

private theorem case_431 {P : Finset ℕ} (fam : Family P 431) : False := by
  have h431 := fam.supplier
  exact fam.square h431 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_443 {P : Finset ℕ} (fam : Family P 443) : Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := by
  have h443 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h443 (by decide) (by decide) (by decide) (by decide)
  have h37 : 37 ∈ P := fam.child h443 (by norm_num) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h37 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h37,h79,h157,h313,h443⟩

private theorem case_449 {P : Finset ℕ} (fam : Family P 449) : False := by
  have h449 := fam.supplier
  exact fam.square h449 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_461 {P : Finset ℕ} (fam : Family P 461) : False := by
  have h461 := fam.supplier
  have h11 : 11 ∈ P := fam.child h461 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 461) (fam.supplier_only 11 h11 (by decide))

private theorem case_467 {P : Finset ℕ} (fam : Family P 467) : False := by
  have h467 := fam.supplier
  exact fam.square h467 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_479 {P : Finset ℕ} (fam : Family P 479) : Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) := by
  have h479 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h479 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h479⟩

private theorem case_491 {P : Finset ℕ} (fam : Family P 491) : False := by
  have h491 := fam.supplier
  have h41 : 41 ∈ P := fam.child h491 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 41 ≠ 491) (fam.supplier_only 41 h41 (by decide))

private theorem case_503 {P : Finset ℕ} (fam : Family P 503) : False := by
  have h503 := fam.supplier
  exact fam.square h503 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_509 {P : Finset ℕ} (fam : Family P 509) : False := by
  have h509 := fam.supplier
  have h17 : 17 ∈ P := fam.child h509 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 509) (fam.supplier_only 17 h17 (by decide))

private theorem case_521 {P : Finset ℕ} (fam : Family P 521) : False := by
  have h521 := fam.supplier
  exact fam.square h521 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_557 {P : Finset ℕ} (fam : Family P 557) : False := by
  have h557 := fam.supplier
  exact fam.square h557 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_563 {P : Finset ℕ} (fam : Family P 563) : False := by
  have h563 := fam.supplier
  have h47 : 47 ∈ P := fam.child h563 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 563) (fam.supplier_only 47 h47 (by decide))

private theorem case_569 {P : Finset ℕ} (fam : Family P 569) : Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := by
  have h569 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h569 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h569 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h313,h569⟩

private theorem case_587 {P : Finset ℕ} (fam : Family P 587) : False := by
  have h587 := fam.supplier
  exact fam.square h587 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_593 {P : Finset ℕ} (fam : Family P 593) : False := by
  have h593 := fam.supplier
  exact fam.square h593 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_599 {P : Finset ℕ} (fam : Family P 599) : Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) := by
  have h599 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h599 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h599⟩

private theorem case_617 {P : Finset ℕ} (fam : Family P 617) : Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := by
  have h617 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h617 (by decide) (by decide) (by decide) (by decide)
  have h103 : 103 ∈ P := fam.child h617 (by norm_num) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h103 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h103,h157,h313,h617⟩

private theorem case_641 {P : Finset ℕ} (fam : Family P 641) : False := by
  have h641 := fam.supplier
  have h107 : 107 ∈ P := fam.child h641 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 107 ≠ 641) (fam.supplier_only 107 h107 (by decide))

private theorem case_647 {P : Finset ℕ} (fam : Family P 647) : False := by
  have h647 := fam.supplier
  exact fam.square h647 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_653 {P : Finset ℕ} (fam : Family P 653) : False := by
  have h653 := fam.supplier
  have h109 : 109 ∈ P := fam.child h653 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h109 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 653) (fam.supplier_only 11 h11 (by decide))

private theorem case_659 {P : Finset ℕ} (fam : Family P 659) : False := by
  have h659 := fam.supplier
  have h11 : 11 ∈ P := fam.child h659 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 659) (fam.supplier_only 11 h11 (by decide))

private theorem case_677 {P : Finset ℕ} (fam : Family P 677) : False := by
  have h677 := fam.supplier
  have h113 : 113 ∈ P := fam.child h677 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 113 ≠ 677) (fam.supplier_only 113 h113 (by decide))

private theorem case_683 {P : Finset ℕ} (fam : Family P 683) : False := by
  have h683 := fam.supplier
  exact fam.square h683 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_701 {P : Finset ℕ} (fam : Family P 701) : False := by
  have h701 := fam.supplier
  exact fam.square h701 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_719 {P : Finset ℕ} (fam : Family P 719) : False := by
  have h719 := fam.supplier
  exact fam.square h719 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_743 {P : Finset ℕ} (fam : Family P 743) : Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := by
  have h743 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h743 (by decide) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := fam.child h743 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h31,h79,h157,h313,h743⟩

set_option maxRecDepth 4096 in
private theorem suppliers : ∀ i : Fin 759, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 →
    3 ∣ i.val+1 → i.val ∈ ([11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743] : List ℕ) := by decide +kernel

theorem hard_suppliers {q : ℕ} {P : Finset ℕ} (fam : Family P q)
    (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h3 : 3 ∣ q+1) (h758 : q ≤ 758) : q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 59 := by
  have hs := suppliers ⟨q,by omega⟩ hq h2 h5 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact (case_17 fam).elim
  · simp
  · exact (closed_29 (case_29 fam)).elim
  · exact (closed_41 (case_41 fam)).elim
  · simp
  · exact (case_53 fam).elim
  · simp
  · exact (case_71 fam).elim
  · exact (closed_83 (case_83 fam)).elim
  · exact (case_89 fam).elim
  · exact (case_101 fam).elim
  · exact (case_107 fam).elim
  · exact (closed_113 (case_113 fam)).elim
  · exact (case_131 fam).elim
  · exact (case_137 fam).elim
  · exact (closed_149 (case_149 fam)).elim
  · exact (closed_167 (case_167 fam)).elim
  · exact (case_173 fam).elim
  · exact (case_179 fam).elim
  · exact (closed_191 (case_191 fam)).elim
  · exact (case_197 fam).elim
  · exact (closed_227 (case_227 fam)).elim
  · exact (case_233 fam).elim
  · exact (closed_239 (case_239 fam)).elim
  · exact (case_251 fam).elim
  · exact (case_257 fam).elim
  · exact (case_263 fam).elim
  · exact (case_269 fam).elim
  · exact (case_281 fam).elim
  · exact (case_293 fam).elim
  · exact (closed_311 (case_311 fam)).elim
  · exact (case_317 fam).elim
  · exact (case_347 fam).elim
  · exact (case_353 fam).elim
  · exact (case_359 fam).elim
  · exact (closed_383 (case_383 fam)).elim
  · exact (closed_389 (case_389 fam)).elim
  · exact (case_401 fam).elim
  · exact (closed_419 (case_419 fam)).elim
  · exact (case_431 fam).elim
  · exact (closed_443 (case_443 fam)).elim
  · exact (case_449 fam).elim
  · exact (case_461 fam).elim
  · exact (case_467 fam).elim
  · exact (closed_479 (case_479 fam)).elim
  · exact (case_491 fam).elim
  · exact (case_503 fam).elim
  · exact (case_509 fam).elim
  · exact (case_521 fam).elim
  · exact (case_557 fam).elim
  · exact (case_563 fam).elim
  · exact (closed_569 (case_569 fam)).elim
  · exact (case_587 fam).elim
  · exact (case_593 fam).elim
  · exact (closed_599 (case_599 fam)).elim
  · exact (closed_617 (case_617 fam)).elim
  · exact (case_641 fam).elim
  · exact (case_647 fam).elim
  · exact (case_653 fam).elim
  · exact (case_659 fam).elim
  · exact (case_677 fam).elim
  · exact (case_683 fam).elim
  · exact (case_701 fam).elim
  · exact (case_719 fam).elim
  · exact (closed_743 (case_743 fam)).elim
end FiveBridge

/-! Insert the consumed source 13 into the starting proof for the finite checker. -/
namespace FiveBridge
open Finset FiveLarge
def seedCheck13 (f s : List ℕ) (b : ℕ) : Bool :=
  decide f.Nodup && decide s.Nodup && f.contains 3 &&
  s.all (fun c => decide (7 ≤ c) && f.contains c) &&
  f.all (fun c => s.contains c || c == 313 || c == 13 || f.any (fun p => decide (c ∣ p+1))) &&
  decide (b ≤ 3 ∧ 5^(3-b) ∣ (f.map (·+1)).prod)


theorem start13 {P : Finset ℕ} {q b : ℕ} {f s : List ℕ} (fam : Family P q)
    (h13 : ∀ p ∈ P, ¬13 ∣ p+1) (hcheck : seedCheck13 f s b = true) (hf : f.toFinset ⊆ P) :
    Viable (fiveCfg f) (fiveRoot f s b) := by
  classical
  simp only [seedCheck13, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, h3⟩, sub⟩, cover⟩, hb, hd⟩ := hcheck
  let T := P \ f.toFinset
  have memT {p : ℕ} (hp : p ∈ T) := Finset.mem_sdiff.mp hp
  have memF (p : ℕ) (hp : p ∈ f) : p ∈ P := hf (List.mem_toFinset.mpr hp)
  have pos (p : ℕ) (hp : p ∈ f) : 0 < p := (fam.prime p (memF p hp)).1.pos
  have hpw : 0 < f.prod := List.prod_pos pos
  have hmw : 0 < (f.map (·+1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; omega)
  have hw : (fiveRoot f s b).w.val * ∏ p ∈ T, (1+1/(p:ℚ)) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    rw [show (fiveRoot f s b).w.val = _ from weight_list f hn pos, mul_comm]
    exact Finset.prod_sdiff hf
  refine ⟨T, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hmw,hpw⟩, ?_, ?_⟩
  · exact le_rfl
  · intro c hc
    obtain ⟨hge, hcf⟩ := sub c hc
    exact ⟨(fam.prime c (memF c hcf)).1,hge,Or.inr hcf⟩
  · intro p hp
    obtain ⟨hpp,h2⟩ := fam.prime p (memT hp).1
    have h3p : p ≠ 3 := fun e => (memT hp).2 (e ▸ List.mem_toFinset.mpr h3)
    have h5p : p ≠ 5 := fun e => fam.five_out (e ▸ (memT hp).1)
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hpp.two_le
      have : p=4 ∨ p=6 := by omega
      rcases this with rfl | rfl <;> norm_num at hpp
    exact ⟨hpp,hp7,by change 3<p; omega⟩
  · intro p hp c hc h2 h5 hdiv
    have hcP := fam.child (memT hp).1 hc h2 h5 hdiv
    by_cases hcf : c ∈ f
    · rcases cover c hcf with ((hcs | hseed) | hroot) | ⟨r,hr,hd'⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hcs)
      · subst c; exact (fam.seed_used p (memT hp).1 hdiv).elim
      · subst c; exact (h13 p (memT hp).1 hdiv).elim
      · have he := fam.unique (memT hp).1 (memF r hr) hc h2 h5 hdiv hd'
        exact ((memT hp).2 (he ▸ List.mem_toFinset.mpr hr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, by simpa using hcf⟩)
  · intro p hp r hr c hc h2 h5 d e
    exact fam.unique (memT hp).1 (memT hr).1 hc h2 h5 d e
  · intro p hp c hc h2 h5
    exact fam.square (memT hp).1 hc h2 h5
  · intro p hp
    exact fun h => (memT hp).2 (List.mem_toFinset.mpr h)
  · intro dv
    apply fam.budget
    change 5^(b+1) ∣ ∏ p ∈ P \ f.toFinset, (p+1) at dv
    have de : (f.map (·+1)).prod = ∏ p ∈ f.toFinset, (p+1) := by
      rw [List.prod_toFinset _ hn]
    rw [de] at hd
    have prod := Nat.mul_dvd_mul dv hd
    rw [← pow_add, show b+1+(3-b)=4 by omega, Finset.prod_sdiff hf] at prod
    exact prod
  · rw [hw]; exact fam.weight.1
  · rw [hw]; exact fam.weight.2

theorem three_state_11 {P : Finset ℕ} (fam : Family P 11)
    (h13 : 13 ∈ P) (hroot : ∀ p ∈ P, ¬13 ∣ p+1) :
    Viable (fiveCfg [3,7,11,13,79,157,313]) (fiveRoot [3,7,11,13,79,157,313] [11] 2) := by
  have h11 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h11 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by decide) (by decide) (by decide) (by decide)
  apply start13 fam hroot (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h11,h13,h79,h157,h313⟩

theorem three_state_23 {P : Finset ℕ} (fam : Family P 23)
    (h13 : 13 ∈ P) (hroot : ∀ p ∈ P, ¬13 ∣ p+1) :
    Viable (fiveCfg [3,7,13,23,79,157,313]) (fiveRoot [3,7,13,23,79,157,313] [23] 2) := by
  have h23 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h23 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by decide) (by decide) (by decide) (by decide)
  apply start13 fam hroot (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h23,h79,h157,h313⟩

theorem three_state_47 {P : Finset ℕ} (fam : Family P 47)
    (h13 : 13 ∈ P) (hroot : ∀ p ∈ P, ¬13 ∣ p+1) :
    Viable (fiveCfg [3,7,13,47,79,157,313]) (fiveRoot [3,7,13,47,79,157,313] [47] 2) := by
  have h47 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h47 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by decide) (by decide) (by decide) (by decide)
  apply start13 fam hroot (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h47,h79,h157,h313⟩

theorem three_state_59 {P : Finset ℕ} (fam : Family P 59)
    (h13 : 13 ∈ P) (hroot : ∀ p ∈ P, ¬13 ∣ p+1) :
    Viable (fiveCfg [3,7,13,59,79,157,313]) (fiveRoot [3,7,13,59,79,157,313] [59] 1) := by
  have h59 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h59 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by decide) (by decide) (by decide) (by decide)
  apply start13 fam hroot (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h59,h79,h157,h313⟩

end FiveBridge

/-! Decode each node's stored upper endpoint and child primes.
The old proof checker independently verifies every decoded step. -/
namespace FivePack
open FiveLarge FivePreorder

def valBound (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1 + valBound p k (n/p) else 0

def edgeOf (s : St) (p : Nat) : Edge :=
  ⟨p, valBound 2 60 (p+1), valBound 5 s.b (p+1), s.slots.filter (fun r => (p+1)%r==0)⟩

def low (cfg : Cfg) (s : St) : Nat :=
  max s.last (s.w.n*cfg.upper.d / (cfg.upper.n*s.w.d-s.w.n*cfg.upper.d))

def expand (cfg : Cfg) : Nat → List Nat → List St → List Step
  | k+1, x::xs, s::ss =>
    if x=0 then .ref :: expand cfg k xs ss
    else
      let n := x%256
      let es := (xs.take n).map (edgeOf s)
      .node (low cfg s) (x/256) es :: expand cfg k (xs.drop n) (es.map (next s) ++ ss)
  | _, _, _ => []

end FivePack

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree59
open FivePreorder
private abbrev cfg := fiveCfg [3,7,13,59,79,157,313]
private def root0 : St := ⟨3,[59],1,⟨106685644800,62529612873⟩⟩
private def st0 : List Step := FivePack.expand cfg 15 [7938,19,31,7937,31,25602,37,61,32515,61,73,127,50690,73,127,92161,127,217089,487,288000,93184,46593,127,81152,48640,33025,127,36352,8704] [root0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done0 : ¬Viable cfg root0 :=
  close_chunk cfg root0 st0 [] (by decide +kernel)
    (closed_nil _)
end FiveLarge.ThreePacked.Tree59
namespace FiveLarge.ThreePacked
theorem closed_59 : ¬Viable (fiveCfg [3,7,13,59,79,157,313]) (fiveRoot [3,7,13,59,79,157,313] [59] 1) := Tree59.done0
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree47
open FivePreorder
private abbrev cfg := fiveCfg [3,7,13,47,79,157,313]
private def root0 : St := ⟨3,[47],2,⟨85348515840,49811725509⟩⟩
private def st0 : List Step := FivePack.expand cfg 95 [8706,19,31,16386,31,37,35587,37,61,127,50691,61,73,127,76802,73,127,158722,127,487,509702,487,751,1279,1459,1879,1951,779013,751,1279,1459,1879,2539,1369604,1279,1459,2539,5119,2189315,2557,6007,8191,2495492,5113,6007,8191,9343,3026691,6007,8191,9343,3844354,8191,9343,5635076,9343,15583,16381,18541,6876162,15583,16381,7479809,16381,8911104,7338496,5734402,16381,18541,6290177,18541,4746496,4746496,5765889,18541,4746496,4746496,4335105,15583,4487680,4193795,9343,15583,16381,5082370,15583,16381,5235713,16381,5503744,4979712,4238337,16381,4193536,4193536,3139072,2883330,8191,9343,3931649,9343,4634114,15583,16381,4986369,16381,4979712,4717568,2989568,3145217,9343,3438080,2541056,2114305,8191,2358784,2227712,1680642,2917,6007,2146818,6007,8191,2114305,8191,2489856,2227712,1633792,1299969,5077,1299712,1310464,1063937,2557,1186304,793601,2917,793344,691200,649984,660740,1279,1459,1951,2539,818434,1951,2557,936449,2557,1063424,858880,583425,1951,624128,686593,2539,649984,649984,552449,1951,561664,396800,481024,499456,171264,146177,487,140032,71169,127,123904,75008,38914,127,151,54785,151,62720,38656,38400,27137,73,32513,127,32512,18177,61,20224] [root0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done0 : ¬Viable cfg root0 :=
  close_chunk cfg root0 st0 [] (by decide +kernel)
    (closed_nil _)
end FiveLarge.ThreePacked.Tree47
namespace FiveLarge.ThreePacked
theorem closed_47 : ¬Viable (fiveCfg [3,7,13,47,79,157,313]) (fiveRoot [3,7,13,47,79,157,313] [47] 2) := Tree47.done0
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree11
open FivePreorder
private abbrev cfg := fiveCfg [3,7,11,13,79,157,313]
private def root0 : St := ⟨524287,[31,439,607,8191,131071,524287],0,⟨2056562911332674942965074886656000,1029929618363707914017366617058643⟩⟩
private def st0 : List Step := FivePack.expand cfg 92 [1140848389,602143,1048447,1048573,3596287,4194271,2275907588,1048447,1048573,3596287,4194271,12456942593,16777183,17179835393,67108351,17179737856,12450252032,2992110594,4194271,7192573,4093608449,7192573,5293733633,16777183,5368698368,3452434944,2885658112,1677515012,1048573,2096893,3596287,4194271,3407687172,2096893,3596287,4194271,8126401,7073006339,3596287,4194271,8126401,18970300419,7192573,8126401,67108351,128469030915,57540583,67108351,260046847,406307309059,260046847,520029463,1272971263,628273182211,1272971263,2147477503,2147483647,753598987522,2147477503,2147483647,790271720961,2147483647,1065151888896,927712935424,652833160706,2147483647,2545923103,824633720321,2545923103,651756314368,651756314368,755914243585,2545923103,651756314368,432664513025,1272971263,468453424640,407350803968,296727797507,260046847,520029463,536866807,474325448706,536866807,1272971263,558341479171,1272971263,2147477503,2147483647,631393746434,2147477503,2147483647,652833160705,2147483647,858993458688,790273981952,584113880577,2147483647,687194766848,652835028480,509188505088,307857441793,536866807,395133969665,1272971263,407350803968,369364363009,1272971263,366615723520,153947733248,62856011264,19327204864,15300907778,27871231,33554167,16499768577,33554167,19864066560,18253466625,66085303,16917837568,8321434625,16252801,10401792512,4948490755,4194271,7192573,8126401,7650350081,7192573,12313684737,33554167,12884800000,6329464065,8126401,6761165569,16252801,8061389056,5200896513,16252801,5200896256,4831800064,3120537856,2415620611,3596287,4194271,8126401,2819488771,4194271,7192573,8126401,3690958337,7192573,4258002944,3107191297,8126401,2600448256,2470425856,2684333312,2080358656,1956379906,4194271,7192573,2281683201,7192573,2416704256,1956379648,1879033344,1677716738,3596287,4194271,1956379906,4194271,7192573,2281683201,7192573,2416704256,1956379648,1879033344,1150811649,4194271,1207949824,1140841472] [root0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done0 : ¬Viable cfg root0 :=
  close_chunk cfg root0 st0 [] (by decide +kernel)
    (closed_nil _)
private def root1 : St := ⟨131071,[31,439,607,8191,131071],0,⟨3922582457223272214822912000,1964438596348389172375753389⟩⟩
private def st1 : List Step := FivePack.expand cfg 94 [560915205,253951,262111,524287,602143,1048447,3331115268,3596287,4194271,8126431,9943873,4948490756,4194271,7192573,8126431,9943873,10133358597,7192573,8126431,9943873,32505727,33554167,19103473669,8126431,9943873,32505727,33554167,57540583,154391971843,57540583,65011447,260045791,1926852763395,1272971263,2147483647,5091844993,4480054864897,2147483647,24656298832640,3435973835009,5091844993,3747597914624,1629390397696,786835808771,1272971263,2080366303,2147483647,998009469954,2080366303,2147483647,1231576851201,2147483647,1889785609216,1477468748800,865432381953,2147483647,1271310318848,1065151888896,191393701888,52753736195,32505727,33554167,57540583,230436451584,211083559424,92064932608,23924214786,33554167,57540583,32748866817,57540583,42349868800,27619479808,23085266689,57540583,27619479808,19333635584,16642930692,9943873,16252861,33554167,65011447,38025127682,33554167,65011447,79350152962,65011447,260045791,200650283264,83214652928,50968974080,27824897793,33554167,42412466944,21474666753,65011447,21843845888,16642930432,11455341570,32505727,33554167,13522382337,33554167,18253466624,12884800000,9881740801,33554167,10200466432,9663599872,7019951106,8126431,9943873,10271808514,9943873,16252861,13682769153,16252861,22363936514,57540583,67108351,26698830337,67108351,33285742080,24695873024,13522380288,7795996160,6761190402,9943873,16252861,7318690305,16252861,8841556224,7541327360,4932160768,4831800066,8126431,9943873,5981052930,9943873,16252861,6364078593,16252861,7281281536,6761189888,4454854912,3770663937,9943873,3022937344,2704733440,2887207171,3596287,4194271,8126401,4142922499,4194271,7192573,8126401,6710833409,7192573,9896980225,33554167,10200466432,5293733633,8126401,5590963713,16252801,6241075456,3900672256,3892283392,2340403456,0,693668609,1048447,972958722,2096893,3596287,1342011394,3596287,4194271,1438514689,4194271,1744816640,1342166528,1035730432,721331201,2096893,738106112] [root1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done1 : ¬Viable cfg root1 :=
  close_chunk cfg root1 st1 [root0] (by decide +kernel)
    (closed_cons done0 (closed_nil _))
private def root2 : St := ⟨8191,[31,439,607,8191],0,⟨29926929147516420096000,14987591430204920786259⟩⟩
private def st2 : List Step := FivePack.expand cfg 64 [175986181,131071,253951,262111,524287,602143,0,247856131,262111,507901,524287,448733699,507901,524221,524287,812641538,524221,524287,2960110593,3596287,4545706497,7192573,6674707712,3611896833,3596287,5754059010,7192573,16777183,8285843969,16777183,10737396992,6174003200,780040705,524287,3333991682,3596287,8126431,4948490755,7192573,8126431,16777183,7019951106,8126431,16777183,10271808514,16252861,16777183,13522380289,16777183,19327314689,57540583,21174934272,13153311232,8053047808,6761190402,16252861,16777183,7801373185,16777183,9932092160,7516177920,5368698368,3770663936,956299266,1048573,3596287,1560276481,3596287,1726217728,978189824,325056514,524287,1048447,603978498,1048447,1048573,721331202,1048573,2096893,973075714,2096893,3596287,1241360385,3596287,1323433472,1035730432,805206784,721417984,352278016,411040770,1048447,1048573,452929025,1048573,570423553,2096893,570354688,452983296,243238915,524221,524287,602143,310338562,524287,602143,545258242,602143,1048573,693668609,1048573,973075713,3596287,1035730432,721417984,327565568,385874946,602143,1048573,414274049,1048573,503314944,436206080,202319872,243269121,602143,202319872,154148608] [root2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done2 : ¬Viable cfg root2 :=
  close_chunk cfg root2 st2 [root1] (by decide +kernel)
    (closed_cons done1 (closed_nil _))
private def root3 : St := ⟨607,[31,439,607],0,⟨3653189593202688000,1829763329288843949⟩⟩
private def st3 : List Step := FivePack.expand cfg 5 [13564931,8191,19423,37633,0,24550401,63487,32505344,9634048] [root3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done3 : ¬Viable cfg root3 :=
  close_chunk cfg root3 st3 [root2] (by decide +kernel)
    (closed_cons done2 (closed_nil _))
private def root4 : St := ⟨439,[19,31,439],0,⟨6008535515136000,3014437115797107⟩⟩
private def st4 : List Step := FivePack.expand cfg 38 [1023237,607,877,991,3511,3967,0,2494211,1753,3967,8191,30801154,63487,75391,34536705,131071,44039680,20506112,4569858,7933,8191,6600193,8191,17823490,16381,63463,35644931,63463,131071,133303,34523650,131071,133303,46136833,133303,36258304,34125568,35651073,133303,34125568,34125568,17261824,8387585,16381,11269888,4193793,16381,4193536,2215171,3511,7927,8191,3426562,7927,8191,4692481,8191,9435906,16381,28087,13628929,28087,16627200,10335744,6028289,16381,7076352,2156033,8191,4062720,3145216,1123329,3967,1205760,1015552] [root4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done4 : ¬Viable cfg root4 :=
  close_chunk cfg root4 st4 [root3] (by decide +kernel)
    (closed_cons done3 (closed_nil _))
private def root5 : St := ⟨1279,[11,607,991,1279],0,⟨10542440949693284352000,5282926862134367945499⟩⟩
private def st5 : List Step := FivePack.expand cfg 59 [3509763,2557,7927,8191,10564868,5113,7927,8191,19423,73076482,40903,131071,252655363,131071,427327,524287,2701940739,1799731,2029567,4194271,5091746305,4194271,11517028353,33554167,12347933184,5417302273,4194271,11139983618,27348991,33554167,8751676929,33554167,9126733312,10737333248,3489633280,252977409,524287,486538241,1048573,620754945,2029567,649461248,385874945,1048573,436206080,121633793,427327,109395712,25914369,19423,47375107,112507,131071,155383,36002049,131071,67108353,155383,91986432,65011201,155383,77069824,47236096,29431299,16381,19423,112507,63648002,112507,131071,66604033,131071,102759424,96467968,51587331,112507,131071,155383,46802690,131071,155383,77593858,155383,262111,91986433,262111,100650496,79681536,49722368,71302402,155383,262111,84528129,262111,88069120,71293952,54694656,28801792,13362688,4692481,8191,7601154,16381,19423,8911105,19423,11498241,40927,11131904,8390656,5635074,16381,19423,5765889,19423,6215168,5593600] [root5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done5 : ¬Viable cfg root5 :=
  close_chunk cfg root5 st5 [] (by decide +kernel)
    (closed_nil _)
private def root6 : St := ⟨991,[11,607,991],1,⟨8236281991947878400,4130513574772766181⟩⟩
private def st6 : List Step := FivePack.expand cfg 66 [1807365,1213,1279,1759,5119,7039,3768837,1759,5119,7039,7927,8191,182289410,131071,524287,1895855108,900607,2029567,3486337,4194271,58175586307,28819423,67108351,153866623,804381419778,635961343,2147483647,1920968918017,2147483647,3917010171904,1168231103744,99857225985,153866623,105860236288,44313587200,3247307009,4194271,5301558272,1896567041,4194271,2483008256,2281683200,310377730,900607,1048573,331423233,1048573,385874688,318766080,5896962,7927,8191,9131777,8191,23720961,16381,39576321,131071,48233984,11270657,16381,14415104,3828994,7927,8191,5453569,8191,13105409,16381,20705281,56311,21623296,7207937,16381,8911104,5073153,8191,8387586,16381,20479,10483713,20479,13106432,9829888,6028291,16381,19819,20479,6552066,19819,20479,5073664,7208448,5073664,6225408,0,2223107,3517,7927,8191,2926082,7927,8191,3804929,8191,7601154,16381,19423,9697281,19423,12430592,8701440,5242114,16381,19423,5503745,19423,5904384,5282816,2156033,8191,3276288,2752000,2129410,7927,8191,2156033,8191,2096896,2096896,1801984] [root6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done6 : ¬Viable cfg root6 :=
  close_chunk cfg root6 st6 [root5] (by decide +kernel)
    (closed_cons done5 (closed_nil _))
private def root7 : St := ⟨8126401,[11,1213,16381,40903,524287,8126401],0,⟨517380727030821021153715412137219854707024634447057125376000,259104356357083568736928001666017385496113702336208728663337⟩⟩
private def st7 : List Step := FivePack.expand cfg 16 [9361613828,13663231,16252801,16777183,33548287,10056137731,16252801,16777183,33548287,12742195714,16777183,33548287,19327314689,33548287,23081221120,14492859904,13153311233,33548287,13956087296,10198679040,11181926914,16777183,33548287,14763920897,33548287,16639950336,11808996864,11542701569,33548287,11808996864,9661906432] [root7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done7 : ¬Viable cfg root7 :=
  close_chunk cfg root7 st7 [] (by decide +kernel)
    (closed_nil _)
private def root8 : St := ⟨16777183,[11,31,1213,16381,40903,131071,16777183],0,⟨1068146967803199736237977859458831934584705308038048776192000,534928217632873935090394867515777102022143058520260243985271⟩⟩
private def st8 : List Step := FivePack.expand cfg 2 [9126787329,33548287,9125133824] [root8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done8 : ¬Viable cfg root8 :=
  close_chunk cfg root8 st8 [] (by decide +kernel)
    (closed_nil _)
private def root9 : St := ⟨524287,[11,31,1213,16381,40903,131071,524287],0,⟨63666642018302936669108347351905536387078147801088000,31884269107207922515382640072280137972038753974386537⟩⟩
private def st9 : List Step := FivePack.expand cfg 98 [7798294536,4194271,4813183,5586943,6618127,8126401,13663231,16249951,16777183,16051810826,4813183,5586943,6618127,13663231,16249951,16777183,32505793,33548287,33554167,55791691,192828696833,738197503,188978560768,67758924802,33548287,33554167,204929691905,635961343,213683011072,204864734209,635961343,213683011072,35809466883,16777183,33548287,33554167,198825091328,61192075265,33554167,198901261824,61202800384,20330887429,16249951,16777183,32505793,33548287,33554167,29639910402,16777183,33554167,85849298177,33554167,2339312272643,1073733343,2147483647,8319974911,13016641355778,8319974911,33279899647,31674167707136,14376916647424,4672924415745,8319974911,5724142738432,2396152774144,46170533632,34359670786,33548287,33554167,49919850754,33554167,162303103,97172867330,162303103,260046847,103873985792,108179488256,41549594368,49928600321,162303103,41549594368,22363985410,33548287,33554167,29522492417,33554167,42412466944,29527666688,26301856769,33554167,34359467008,26306466560,20539937794,16777183,33554167,30601581569,33554167,42412466944,24695866624,23085403652,33548287,33554167,55791691,89391103,27912174596,33554167,55791691,89391103,105890047,34359467011,55791691,89391103,105890047,30350679808,31465668096,27107852032,21424009216,22884122368,27107852032,27917066755,55791691,89391103,105890047,21424009216,22884122368,27107852032,16068006912,22884122368,16122873090,33548287,33554167,19860585729,33554167,23085266688,19864066560,19860585730,33554167,55791691,23085266690,55791691,89391103,15175339776,22884122368,14282672896,19864066561,55791691,14282672896,14282672896,12783813891,16777183,33548287,38505463,16374530562,33548287,38505463,19860585730,38505463,67108351,22795233793,67108351,23622139392,19327204864,17866534657,67108351,18253471232,13419314689,38505463,14786097664,12937835264,11442059266,16777183,33548287,13958616065,33548287,15566405120,11808996864,8365312257,16777183,10737396993,33548287,10735451648,0,8088632578,16249951,16777183,7799976449,16777183,9932092160,9932092161,33548287,9661906432,7539977217,16777183,9126787328,0] [root9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done9 : ¬Viable cfg root9 :=
  close_chunk cfg root9 st9 [root7,root8] (by decide +kernel)
    (closed_cons done7 (closed_cons done8 (closed_nil _)))
private def root10 : St := ⟨131071,[11,31,1213,16381,40903,131071],0,⟨121434482609372971857277579025088379644542976000,60814533084375394612841134859876628587088281751⟩⟩
private def st10 : List Step := FivePack.expand cfg 16 [1322623494,524287,720763,1654531,1799731,4194271,4813183,0,2700217091,4194271,4813183,8126401,3489633281,4813183,4004568064,2849404160,2210381056,1217734657,4194271,1207949824,1410988802,4194271,4813183,1543491585,4813183,1232174848,1232174848,1409274881,4813183,1232174848,1232174848] [root10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done10 : ¬Viable cfg root10 :=
  close_chunk cfg root10 st10 [root9] (by decide +kernel)
    (closed_cons done9 (closed_nil _))
private def root11 : St := ⟨40903,[11,31,1213,16381,40903],0,⟨926471577525123381479473716927248990208000,463981606033183500643476702396995739615081⟩⟩
private def st11 : List Step := FivePack.expand cfg 37 [265583878,131071,253951,300823,349183,524287,720763,0,434763779,507901,524287,720763,641986563,524287,720763,1799731,1518334979,720763,1048573,1799731,3323938560,2533352193,1799731,3916214528,1583762944,830318848,518322432,780138755,720763,1048573,1799731,991769601,1048573,1442836224,973075713,1799731,979053568,691096576,461288192,308042754,524287,720763,545258243,720763,1048573,1799731,634271234,1048573,2406583,872412673,2406583,962632960,616085248,721417986,1799731,2406583,575913728,693095680,460731136,265240576,290520065,524287,511704065,1048573,620754944,385874946,720763,1048573,392094977,1048573,436206080,419428864,219111680] [root11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done11 : ¬Viable cfg root11 :=
  close_chunk cfg root11 st11 [root10] (by decide +kernel)
    (closed_cons done10 (closed_nil _))
private def root12 : St := ⟨16381,[11,31,1213,5113,16381],0,⟨22649901660598557145498575125348352000,11343461507302239460271293117790766927⟩⟩
private def st12 : List Step := FivePack.expand cfg 19 [84065029,40903,63487,131071,253951,300823,0,138147586,131071,524287,285210370,524287,720763,411040770,720763,1048573,426691585,1048573,452983296,436206080,253708288,176160256,134216707,253951,300823,349183,138149122,507901,524287,138148865,524287,176160256,167771648,129955328,122912256,93453824,77010688] [root12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done12 : ¬Viable cfg root12 :=
  close_chunk cfg root12 st12 [root11] (by decide +kernel)
    (closed_cons done11 (closed_nil _))
private def root13 : St := ⟨8191,[11,31,1213,5113,8191],0,⟨1382609062422082599529884942336000,692476741792457082001788237457467⟩⟩
private def st13 : List Step := FivePack.expand cfg 10 [35349764,16381,40903,63487,131071,0,39921154,63487,131071,49773569,131071,71302401,262111,71293952,50331136,34536705,131071,44039680,33554176] [root13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done13 : ¬Viable cfg root13 :=
  close_chunk cfg root13 st13 [root12] (by decide +kernel)
    (closed_cons done12 (closed_nil _))
private def root14 : St := ⟨5113,[11,31,1213,5113],0,⟨168775520315195629825425408000,84541172236901120986666858437⟩⟩
private def st14 : List Step := FivePack.expand cfg 3 [10471426,8191,40903,0,10471168] [root14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done14 : ¬Viable cfg root14 :=
  close_chunk cfg root14 st14 [root13] (by decide +kernel)
    (closed_cons done13 (closed_nil _))
private def root15 : St := ⟨2557,[11,31,1213,2557],0,⟨33002643784746896719872000,16534553537434211028098349⟩⟩
private def st15 : List Step := FivePack.expand cfg 54 [5236739,3967,5113,8191,14995970,7933,8191,68954883,63463,112507,131071,138095363,112507,131071,524287,154809346,131071,524287,788179713,524287,3112128001,4194271,4294933504,234880512,224393217,524287,335543553,1048573,335543296,134217472,72004353,131071,136313601,524287,142605824,109050881,349051,89357056,74241796,112507,126943,131071,262111,82804995,126943,131071,262111,111709698,131071,262111,180353538,262111,524287,243238914,524221,524287,310338561,524287,461372417,1048573,520092160,360709121,1048573,369097472,243269120,142588162,524221,524287,142587905,524287,142605824,142605824,136313602,262111,524287,142588162,524221,524287,142587905,524287,192937472,176160256,142605824,83875328,99523074,131071,262111,136313602,262111,524287,167750914,524221,524287,167750657,524287,218103296,201326080,159383040,104844288,115342337,262111,130007040,75487744,0,9435905,16381,12842496] [root15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done15 : ¬Viable cfg root15 :=
  close_chunk cfg root15 st15 [root14] (by decide +kernel)
    (closed_cons done14 (closed_nil _))
private def root16 : St := ⟨1279,[11,31,1213,1279],0,⟨12901737210612547584000,6466387773732581551857⟩⟩
private def st16 : List Step := FivePack.expand cfg 10 [2619395,2557,3967,8191,0,3871746,7933,8191,5076993,8191,9435905,16381,12056321,40927,11786752,6421505,16381,7338496,3800576] [root16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done16 : ¬Viable cfg root16 :=
  close_chunk cfg root16 st16 [root15] (by decide +kernel)
    (closed_cons done15 (closed_nil _))
private def root17 : St := ⟨1213,[11,31,1213],1,⟨10079482195791052800,5055815303934778383⟩⟩
private def st17 : List Step := FivePack.expand cfg 26 [1668868,1279,1759,3967,5119,0,2223107,3517,3967,8191,2250754,3967,8191,3490818,7933,8191,4696065,8191,10353153,16381,13628928,6028289,16381,7076352,3276288,2157826,7933,8191,2157569,8191,4193794,14071,16381,4502529,16381,4455424,4193536,3145216,2096896,1904130,5119,7039,2129410,7933,8191,2157569,8191,2489856,2358784,1801984,1719808] [root17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done17 : ¬Viable cfg root17 :=
  close_chunk cfg root17 st17 [root16] (by decide +kernel)
    (closed_cons done16 (closed_nil _))
private def root18 : St := ⟨607,[11,31,607],1,⟨8302703620915200,4168025807036091⟩⟩
private def st18 : List Step := FivePack.expand cfg 38 [971013,619,991,1213,1279,1759,2150146,4951,8191,2693122,8191,9901,4848898,9901,16381,5861123,16381,19423,19801,6814210,19423,19801,8390657,19801,11721984,8237056,6215169,19801,6969856,6336256,4717568,2851328,3014144,0,0,1616386,2557,3967,2127363,3967,5113,8191,2157827,5113,7933,8191,2781186,7933,8191,3046145,8191,5242114,16381,19423,5241857,19423,5282816,4972288,3931648,2157569,8191,3276288,2883072,2126849,8191,2752000,2227712,1840640,1041154,3517,3967,1069057,3967,1015552,1015552] [root18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done18 : ¬Viable cfg root18 :=
  close_chunk cfg root18 st18 [root6,root17] (by decide +kernel)
    (closed_cons done6 (closed_cons done17 (closed_nil _)))
private def root19 : St := ⟨31,[11,19,31],1,⟨13655762534400,6866599352613⟩⟩
private def st19 : List Step := FivePack.expand cfg 34 [594184,379,439,607,619,991,1279,1759,2089,1360899,757,991,3967,19230211,24223,46933,63487,36043522,63487,131071,40631553,131071,62914048,39845376,13516544,21331456,4151554,7927,8191,5833985,8191,14940161,16381,26209536,7601153,16381,10483712,1586688,0,0,712961,1237,1147906,2473,3343,1701121,3343,1444096,855808,776707,1279,1759,2089,1063938,2557,3343,1268225,3343,855808,855808,647168,534784,695553,2557,695296,450304,534784] [root19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done19 : ¬Viable cfg root19 :=
  close_chunk cfg root19 st19 [root4,root18] (by decide +kernel)
    (closed_cons done4 (closed_cons done18 (closed_nil _)))
private def root20 : St := ⟨43,[19,43],1,⟨18776673484800,9524637811689⟩⟩
private def st20 : List Step := FivePack.expand cfg 29 [123139,127,151,379,435204,379,607,859,1279,778753,757,2138882,5503,8191,2113025,8191,2752000,2096896,699140,859,1213,1279,2539,838145,1213,1532928,950786,1279,2539,1473282,2557,5503,2004482,5113,5503,2126850,5503,8191,2113025,8191,3014144,2358784,2113025,8191,2227712,1408768,731136,941057,2557,1063424,649984,439808,491008,273921,859,219904,97024] [root20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done20 : ¬Viable cfg root20 :=
  close_chunk cfg root20 st20 [] (by decide +kernel)
    (closed_nil _)
private def root21 : St := ⟨19,[11,19],1,⟨426742579200,221503204923⟩⟩
private def st21 : List Step := FivePack.expand cfg 78 [43014,31,37,43,109,127,151,0,184835,109,127,439,272629762,516223,524287,289739776,838863873,1048573,1677740800,2050310,1279,1627,1759,2539,5119,7039,4251907,2557,8191,9397,22028802,9397,37591,136844035,112507,131071,524287,197753857,524287,461372417,1048573,671086592,333846273,524287,603978497,1048573,721417984,150994432,22253569,75181,21651968,7207938,9397,16381,7818242,16381,18793,10483714,18793,40927,13831425,40927,15715840,10477312,10223104,8387072,3758592,2420740,2539,3253,5119,8191,4042242,5077,8191,15642368,11270657,16381,18870784,4475907,5119,8191,10159,10362113,8191,44811777,131071,60816896,9435907,10159,16381,20479,11703041,16381,22540032,12842498,20479,40639,17038336,10403584,12123392,3413248,3521537,8191,6028289,16381,7076352,3800577,10159,2600704,2223106,3517,8191,3657474,8191,9397,7207938,9397,16381,8269314,16381,18793,12056321,18793,19544576,11125248,8911104,2555904,3407361,9397,2405632,2112258,5077,8191,2111745,8191,3538432,2489856,2129409,8191,2489857,9397,2405632,1801984,119296,0,33025,127,87041,151,132608,75009,151,103680,48128] [root21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done21 : ¬Viable cfg root21 :=
  close_chunk cfg root21 st21 [root19,root20] (by decide +kernel)
    (closed_cons done19 (closed_cons done20 (closed_nil _)))
private def root22 : St := ⟨262111,[43,127,1951,12703,131071,262111],0,⟨132452584314499793437606539916019270418432000,66332452641959364955140839652495762546783363⟩⟩
private def st22 : List Step := FivePack.expand cfg 73 [1048383492,524221,524287,699007,3995647,2893869317,3995647,4194271,7928863,10738303,11184127,3707960322,4194271,11184127,5301558274,11184127,17479327,5010488832,4474707712,3221028352,3690958339,7928863,10738303,11184127,3552130560,3264443904,3221028352,2537235968,2749005568,2863136512,3336070918,1048573,3995647,4194271,7928863,10738303,11184127,27765810183,7928863,10738303,11184127,17479327,33292033,67108351,90166183,762904046339,2147477503,2147483647,2727528871,824631361026,2147483647,2727528871,1168231103745,2727528871,1047371086336,698247390976,996432412161,2727528871,872809238528,698247390976,90978885379,33292033,67108351,206499967,443545964544,146027771650,206499967,536866807,161895973889,536866807,163207508992,146027771392,79295987200,82705241090,67108351,255721471,129921767425,255721471,151387110658,511442941,536866807,155478653953,536866807,154617640192,154617640192,81830870528,46425092354,33292033,67108351,64453375744,55834147840,32493024001,90166183,27410519296,31138274817,90166183,27410519296,24525201664,4602985220,4194271,11184127,16777183,17479327,6241074947,11184127,16777183,17479327,6621003010,16777183,22368253,6710873089,22368253,7157840896,6442056704,6710873089,17479327,5873053696,5593384448,3936812544,4563393537,17479327,4474707712,4474707712,4294933507,7928863,10738303,11184127,4313301249,16777183,4294958848,3951695360,3936812544,3171545088,2920818176,2863136512,1688800770,3995647,4194271,1981840897,4194271,2483008256,1946141696,1086815745,4194271,1073733376] [root22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done22 : ¬Viable cfg root22 :=
  close_chunk cfg root22 st22 [] (by decide +kernel)
    (closed_nil _)
private def root23 : St := ⟨131071,[43,127,1951,8191,12703,131071],0,⟨505328196780383169933488508408692736000,253070083445408109370231847013272096733⟩⟩
private def st23 : List Step := FivePack.expand cfg 66 [460737797,249727,262111,524287,699007,1048447,1119172356,524287,699007,1048447,4194271,4041509122,4194271,11184127,5771316739,11184127,16777183,17479327,5547326977,16777183,5905568257,22368253,6084164608,5905568257,17479327,5034045952,4754376704,3757866496,1936611586,1048447,4194271,6359029506,4194271,22368223,14817027074,22368223,33554167,19684036097,33554167,24695866624,18253466624,6442048000,2281683200,1677515010,2096893,4194271,2415620609,4194271,2885658113,11184127,2863136512,1879033344,1140841472,0,780138755,699007,1048447,1048573,961833474,1048447,1048573,1325236740,1048573,2096893,3995647,4194271,2030037251,2096893,3995647,4194271,2885324546,3995647,4194271,3707960321,4194271,5301558272,3690958336,2365422849,4194271,2885658112,2483008256,1543313154,3995647,4194271,1726119425,4194271,1946141696,1677708288,1278606849,4194271,1342166528,1275058176,1325395970,3995647,4194271,1278606849,4194271,1342166528,1275058176,922633218,1048573,2096893,1207955971,2096893,3995647,4194271,1442662146,3995647,4194271,1534328321,4194271,1677708288,1543491584,1278606849,4194271,1275058176,1275058176,1040058881,3995647,1086815745,4194271,1073733376,922744064,480916481,1048447,620680449,2096893,603905024,536804865,2096893,536804608] [root23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done23 : ¬Viable cfg root23 :=
  close_chunk cfg root23 st23 [root22] (by decide +kernel)
    (closed_cons done22 (closed_nil _))
private def root24 : St := ⟨12703,[43,127,1951,8191,12703],0,⟨3855348181002679213970096652288000,1930786241391368871605708715225123⟩⟩
private def st24 : List Step := FivePack.expand cfg 40 [183983621,131071,249727,262111,524287,699007,0,255720451,262111,524287,699007,390020867,524221,524287,699007,545189634,524287,699007,1140848386,699007,1048573,1937583873,1048573,6367765249,22368223,6442048000,1677716736,648678400,662698498,699007,1048573,805255937,1048573,1207955968,822081024,413811968,360709123,699007,1048447,1048573,380259586,1048447,1048573,402603521,1048573,469760512,402651904,402603521,1048573,436206080,402651904,212497920,243238915,524221,524287,699007,310338562,524287,699007,461372418,699007,1048573,480916481,1048573,620754944,536869376,268418560,360709122,699007,1048573,357891585,1048573,385874688,385874688,201313792,243269121,699007,201313792,178945792] [root24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done24 : ¬Viable cfg root24 :=
  close_chunk cfg root24 st24 [root23] (by decide +kernel)
    (closed_cons done23 (closed_nil _))
private def root25 : St := ⟨8191,[43,127,397,1951,8191],0,⟨303475140192276386490089472000,151994508493377066173794278141⟩⟩
private def st25 : List Step := FivePack.expand cfg 46 [33661701,12703,15607,16381,34141,131071,0,107828226,131071,262111,150993667,262111,499423,524287,180332036,499423,524221,524287,699007,191778307,524221,524287,699007,209688066,524287,699007,310377730,699007,1048573,290786817,1048573,301988864,318766080,178945792,260046337,699007,223682048,178945792,192913154,524287,699007,260046337,699007,223682048,178945792,226491905,699007,190129664,178945792,151824385,524287,192937473,699007,178945792,176160256,117425664,97661187,34141,131071,249727,771635713,524287,2910274818,3995647,7928863,3899751424,2410374144,136313602,249727,524287,159825153,524287,184548865,699007,178945792,150994432,103886336,34960386,68281,131071,46977025,131071,71302402,249727,262111,71921153,262111,71293952,71293952,46136832,35651072] [root25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done25 : ¬Viable cfg root25 :=
  close_chunk cfg root25 st25 [root24] (by decide +kernel)
    (closed_cons done24 (closed_nil _))
private def root26 : St := ⟨1951,[43,127,397,1951],0,⟨37045305199252488585216000,18556282321252236134024451⟩⟩
private def st26 : List Step := FivePack.expand cfg 13 [11222021,5503,8191,12703,15607,34141,72052226,131071,249727,121633793,249727,135851265,524287,142605824,71921152,0,17479169,15607,33960705,131071,39845376,15981569,34141,14202368,8740096] [root26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done26 : ¬Viable cfg root26 :=
  close_chunk cfg root26 st26 [root25] (by decide +kernel)
    (closed_cons done25 (closed_nil _))
private def root27 : St := ⟨397,[43,61,127,397],0,⟨18978127663551479808000,9511164695670033897501⟩⟩
private def st27 : List Step := FivePack.expand cfg 22 [2987523,1951,5503,8191,0,4049923,8191,12703,15493,6421507,12703,15493,16381,8129795,15493,16381,31231,7932417,16381,10483712,9697281,31231,10493440,7995136,5701121,16381,6814208,7338496,4268033,15493,3966208,3966208,4455683,12703,15493,16381,4877826,15493,16381,3966208,5241856,3966208,4455424] [root27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done27 : ¬Viable cfg root27 :=
  close_chunk cfg root27 st27 [root26] (by decide +kernel)
    (closed_cons done26 (closed_nil _))
private def root28 : St := ⟨199,[43,61,127,199],0,⟨47683737848119296000,23957593691864065233⟩⟩
private def st28 : List Step := FivePack.expand cfg 11 [741379,397,487,1951,0,2225667,5503,6367,8191,2113026,6367,8191,2139137,8191,3538432,2752000,2139137,8191,2620928,2227712,811520] [root28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done28 : ¬Viable cfg root28 :=
  close_chunk cfg root28 st28 [root27] (by decide +kernel)
    (closed_cons done27 (closed_nil _))
private def root29 : St := ⟨127,[43,61,127],2,⟨238418689240596480,120389918049568167⟩⟩
private def st29 : List Step := FivePack.expand cfg 8 [337156,199,487,859,1279,0,451842,859,1279,425985,1279,491008,470528,274688,327424] [root29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done29 : ¬Viable cfg root29 :=
  close_chunk cfg root29 st29 [root28] (by decide +kernel)
    (closed_cons done28 (closed_nil _))
private def root30 : St := ⟨61,[43,61],2,⟨1862646009692160,947952110626521⟩⟩
private def st30 : List Step := FivePack.expand cfg 7 [132611,127,199,487,0,146178,397,487,177665,487,249344,155648,132352] [root30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done30 : ¬Viable cfg root30 :=
  close_chunk cfg root30 st30 [root29] (by decide +kernel)
    (closed_cons done29 (closed_nil _))
private def root31 : St := ⟨43,[31,43],2,⟨30042677575680,15540198534861⟩⟩
private def st31 : List Step := FivePack.expand cfg 6 [63747,61,127,199,0,105473,199,108033,397,114176,50944] [root31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done31 : ¬Viable cfg root31 :=
  close_chunk cfg root31 st31 [root30] (by decide +kernel)
    (closed_cons done30 (closed_nil _))
private def root32 : St := ⟨31,[11,31],2,⟨682788126720,361399965927⟩⟩
private def st32 : List Step := FivePack.expand cfg 12 [38916,43,61,109,127,0,53507,109,127,199,50433,127,99328,87041,199,76288,50944,33025,127,48640,52737,199,50944] [root32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done32 : ¬Viable cfg root32 :=
  close_chunk cfg root32 st32 [root31] (by decide +kernel)
    (closed_cons done31 (closed_nil _))
private def root33 : St := ⟨3,[11],2,⟨21337128960,11658063417⟩⟩
private def st33 : List Step := FivePack.expand cfg 5 [21763,19,31,43,0,0,33537,127,32512] [root33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done33 : ¬Viable cfg root33 :=
  close_chunk cfg root33 st33 [root21,root32] (by decide +kernel)
    (closed_cons done21 (closed_cons done32 (closed_nil _)))
end FiveLarge.ThreePacked.Tree11
namespace FiveLarge.ThreePacked
theorem closed_11 : ¬Viable (fiveCfg [3,7,11,13,79,157,313]) (fiveRoot [3,7,11,13,79,157,313] [11] 2) := Tree11.done33
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree23
open FivePreorder
private abbrev cfg := fiveCfg [3,7,13,23,79,157,313]
private def root0 : St := ⟨524287,[37,733,1279,15607,131071,262111,524287],0,⟨100013551071929735800371788440833450150299153989632000,50086833540683088302162424580957878634052138782026333⟩⟩
private def st0 : List Step := FivePack.expand cfg 59 [3840094213,2619391,3471487,4194271,6057343,10477567,6957102340,3471487,4194271,16777183,19396213,11537325058,4194271,16777183,101099336451,33554167,83820511,111087583,873454468867,1073733343,1777401343,2147483647,1236940811010,1777401343,2147483647,1478797917185,2147483647,2199023254528,1683627179008,1052221594881,2147483647,1477468748800,1168231103744,152888611841,111087583,268387600384,140414704640,14763920896,12146608643,16777183,19396213,33554167,13958616066,19396213,33554167,15206630913,33554167,17179733504,15569133312,11482557953,33554167,12347933184,11811066624,7247742977,19396213,6206788096,5896448512,4776765955,4194271,10477567,16777183,7650350082,10477567,16777183,9723182083,16777183,20955133,33554167,12348006402,20955133,33554167,15422977793,33554167,17179733504,12884800000,11399592193,33554167,12347933184,10200466432,9126787329,33554167,9126733312,5699796226,16777183,20955133,5905568257,20955133,6035078144,5699795968,4831828480,5301558276,6057343,10477567,16777183,19396213,5911966721,16777183,6174003200,6202719491,16777183,19396213,20955133,6442438146,19396213,20955133,5586109185,20955133,5364514048,6705642496,5275769856,6035078144,5368698369,19396213,4965430528,4965430528,4167451648,4191026688] [root0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done0 : ¬Viable cfg root0 :=
  close_chunk cfg root0 st0 [] (by decide +kernel)
    (closed_nil _)
private def root1 : St := ⟨262111,[37,733,1279,15607,131071,262111],0,⟨190760709899768325424903466111819172192190464000,95533235690915640292745051052110539902862628259⟩⟩
private def st1 : List Step := FivePack.expand cfg 68 [1100736008,378583,499423,524221,524287,867871,2619391,3471487,4194271,12795829504,3703857413,2619391,3471487,4194271,6057343,10477567,6957102339,3471487,4194271,19396213,15017940224,13845737730,19396213,33554167,15206630913,33554167,18253466625,63926143,18410728960,15569133312,5896448512,4776765954,4194271,10477567,8120108545,10477567,12070157058,20955133,33554167,15422977793,33554167,18253466625,63926143,18410728960,12884800000,5699796225,20955133,5699795968,5301558275,6057343,10477567,19396213,5911966720,6202719490,19396213,20955133,4965430528,6370360320,4965430528,3876699392,4023385600,3331197189,2619391,3471487,4194271,6057343,10477567,5699794690,3471487,4194271,9780050689,4194271,80113987587,33554167,83820511,111087583,792787447811,1073733343,1777401343,2147483647,1099502943234,1777401343,2147483647,1393482652673,2147483647,2233382992640,1580547963904,966906330369,2147483647,1374389533952,1065151888896,134112817409,111087583,227507369984,113753684992,10133358593,33554167,10200466432,3999152898,4194271,10477567,6241074945,10477567,8214412289,20955133,9387899393,33554167,9663599872,4526308864,4831800066,6057343,10477567,5039709184,5029232128,3585946880,3520462336,0,1582996482,2619391,4194271,2053602306,4194271,6942967,2483008257,6942967,2666099200,1999574272,1744816640,1257307650,3471487,4194271,1055331840,1275058176,944244224,1140841472] [root1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done1 : ¬Viable cfg root1 :=
  close_chunk cfg root1 st1 [root0] (by decide +kernel)
    (closed_cons done0 (closed_nil _))
private def root2 : St := ⟨2619391,[131071,499423,524287,867871,1048447,2619391],0,⟨454197167387523523792713081144369610721786596276090915047273847062528000,227462002091862758395043604582597875388758589810523336629898969896592323⟩⟩
private def st2 : List Step := FivePack.expand cfg 69 [11758510339,4194271,6942967,16777183,119377905410,63926143,83820511,267154405377,83820511,4437950057734,1777399807,2147483647,2682256351,8182546303,8588877823,10729025407,21775821028355,8182546303,8588877823,10729025407,143842697772802,137422045183,137437872127,219875272292610,137437872127,686657626111,432627769648642,686657626111,1099376361463,538339578870785,1099376361463,650830805985792,474930588151808,230716962373120,219900595403009,686657626111,230716962373120,113692004338177,137437872127,158328428690176,61722771091970,137422045183,137437872127,74757592579329,137437872127,87960238161152,74766202436864,15005938269187,8182546303,8588877823,10729025407,30447981886210,8588877823,10729025407,1551746167756289,686657626111,4137545113818369,14560431455263,3727470452547328,141499764344578,137422045183,137437872127,204484003232001,137437872127,332049899058689,1099376361463,351800435667968,204507553724672,28996051530241,10729025407,115392542798337,137437872127,158328428690176,25921325383168,9394506252803,8182546303,8588877823,21458050807,14924964456450,8588877823,21458050807,32951171577857,21458050807,67292447330561,137437872127,74766202436864,18883084709888,14704158832641,21458050807,18883084709888,10643193200128,5629591856130,8588877823,10729025407,6733680212993,10729025407,8411555918848,6351583040768,5496881806593,10729025407,6351583040768,4978267788800,202510354432,25564574724,16777183,63926143,67108351,83820511,52613245699,63926143,67108351,83820511,66483188482,67108351,83820511,99857225985,83820511,162276509185,536866807,163207508992,96561228544,65497750529,83820511,87173331200,61691895808,28638912002,67108351,83820511,34359475713,83820511,38892717056,30845947904,27917073921,83820511,30845947904,26822563328,15569225728] [root2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done2 : ¬Viable cfg root2 :=
  close_chunk cfg root2 st2 [] (by decide +kernel)
    (closed_nil _)
private def root3 : St := ⟨1048447,[1279,131071,499423,524287,867871,1048447],0,⟨173397936386582658797428212785398142287136326397916354271248384000,86837742853916333374835450141883313865229967504096691417928430653⟩⟩
private def st3 : List Step := FivePack.expand cfg 79 [4836006662,2096893,2619391,4194271,6942967,10477567,16777183,18277987845,6942967,10477567,16777183,63926143,67108351,122577104387,63926143,67108351,335279617,283726210561,335279617,327232905984,267076517633,536866807,317825149440,101925003520,41192435460,16777183,20955133,63926143,67108351,204287627266,63926143,67108351,3552869521155,1777399807,2147483647,8182546303,9798555012609,8182546303,15841409642496,8671348033281,8182546303,12175628898560,4058542966272,1930506656770,1777399807,2147483647,3042908469249,2147483647,6219112641536,3195455666432,118833586178,63926143,67108351,264443676672,249922251521,536866807,292055542784,53186550785,67108351,69792684800,52612946944,28722536962,63926143,67108351,32730185217,67108351,39728143616,32212008448,18410728961,67108351,19327204864,18253471232,0,7650350083,6942967,10477567,16777183,11886359299,10477567,16777183,33554167,19111081988,16777183,20955133,33554167,63926143,28722536963,20955133,33554167,63926143,50627601154,33554167,63926143,97172867329,63926143,185130109952,66483188480,38654400257,63926143,50118095872,32730185216,26487287810,33554167,63926143,34359467009,63926143,40912731392,28638912000,23085266689,63926143,24547638784,19433547264,15569225729,33554167,18253466625,63926143,18410728960,12884800000,10226105347,16777183,20955133,33554167,12348006402,20955133,33554167,15422977793,33554167,18253466625,63926143,18410728960,13421666560,12405438465,33554167,12884800000,10200466432,9126787329,33554167,9126733312,6109810690,10477567,16777183,7711489026,16777183,20955133,9126787329,20955133,10393745920,8382052864,6710873088,5699796226,16777183,20955133,6174003201,20955133,6370360320,5699795968,5100263424] [root3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done3 : ¬Viable cfg root3 :=
  close_chunk cfg root3 st3 [root2] (by decide +kernel)
    (closed_cons done2 (closed_nil _))
private def root4 : St := ⟨867871,[1279,8191,131071,499423,524287,867871],0,⟨165385347090730926853242328456345133270449584908280004608000,82825114530268419266625256347610622058368203165345211935299⟩⟩
private def st4 : List Step := FivePack.expand cfg 67 [2096776197,1048447,1048573,2619391,4194271,6942967,0,4835153668,2619391,4194271,6942967,10477567,11753461250,4194271,6942967,118896055554,63926143,83820511,264753218817,83820511,3818600833030,1777399807,2147477503,2147483647,2682256351,8182546303,10729025407,12125730652930,8182546303,10729025407,23696654093313,10729025407,72580607458561,137437872127,87960238161152,19569742342144,8819379068674,8182546303,10729025407,14008519270401,10729025407,21973044033536,12359837268736,10169245926402,8182546303,10729025407,15841409642497,10729025407,25921325383168,14763138959872,7124072868098,8182546303,21458050807,9426293340929,21458050807,11673179638784,7209905070848,4451305188609,10729025407,5149932195328,4119945756160,202510354432,25540712963,63926143,67108351,83820511,28638912002,67108351,83820511,34359475713,83820511,38892717056,30845947904,27917073921,83820511,30845947904,26822563328,7650350083,6942967,10477567,20952577,11886359299,10477567,20952577,33554167,19111081987,20955133,33554167,63926143,26487287810,33554167,63926143,34359467009,63926143,40912731392,28638912000,23085266689,63926143,24547638784,19433547264,12403925249,33554167,13421666560,12884800000,10226105346,20955133,33554167,12405438465,33554167,12884800000,10200466432,6704824576,6109810690,10477567,20952577,7711489025,20955133,8382052864,5363859712,5699796225,20955133,5699795968,2556525570,4194271,6942967,3288308225,6942967,3776973824,2777186560,2281683201,6942967,2443924224,1999574272] [root4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done4 : ¬Viable cfg root4 :=
  close_chunk cfg root4 st4 [root3] (by decide +kernel)
    (closed_cons done3 (closed_nil _))
private def root5 : St := ⟨2096893,[37,733,1279,131071,499423,524287,2096893],0,⟨418952440476714144178374731320315267888631549359620330847469568000,209811659942753222586489042212914278344136008980099373705785998999⟩⟩
private def st5 : List Step := FivePack.expand cfg 19 [2885324549,2619391,3471487,4194271,6057343,10477567,3897653506,3471487,4194271,4776765954,4194271,16777183,7650350081,16777183,9126787329,33554167,9126733312,4831828480,5301558273,16777183,5368698368,3054908418,4194271,10477567,3892283393,10477567,4358667777,16777183,4294958848,3185180160,3489633282,6057343,10477567,3585946880,3520462336,2616772096,2849897984] [root5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done5 : ¬Viable cfg root5 :=
  close_chunk cfg root5 st5 [] (by decide +kernel)
    (closed_nil _)
private def root6 : St := ⟨3471487,[1279,131071,499423,524287,1048447,3471487],0,⟨693591745546330635189712851141592569148545305591665417084993536000,347351271590724255561491733571805118041812186604799689124708757341⟩⟩
private def st6 : List Step := FivePack.expand cfg 2 [2055120129,4194271,2483008256] [root6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done6 : ¬Viable cfg root6 :=
  close_chunk cfg root6 st6 [] (by decide +kernel)
    (closed_nil _)
private def root7 : St := ⟨4194271,[37,733,1279,499423,524287,1048447,4194271],0,⟨838001582542154628193566361048446587799758321496305242088669184000,419671848186698845220550586783113007265863199753621372312435945853⟩⟩
private def st7 : List Step := FivePack.expand cfg 2 [2483008257,6057343,2132184576] [root7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done7 : ¬Viable cfg root7 :=
  close_chunk cfg root7 st7 [] (by decide +kernel)
    (closed_nil _)
private def root8 : St := ⟨1048447,[37,733,1279,131071,499423,524287,1048447],0,⟨199796670922189745489459520281099220031452018728471887872000,100058352974020716644334757287526964105529470974484331678243⟩⟩
private def st8 : List Step := FivePack.expand cfg 99 [2029793286,1048573,2096893,2619391,3471487,4194271,6057343,4268998918,2096893,2619391,3471487,4194271,6057343,10477567,9769267460,3471487,4194271,6057343,10477567,38206972931,63926143,67108351,111087583,47049640962,67108351,111087583,62276549633,111087583,76428256768,55099441152,49391746049,111087583,53322039808,40880230400,27452212739,10477567,33554167,63926143,106290967557,33554167,63926143,147829207,310377607,384303103,558436800774,310377607,384303103,732154117,1073733343,2147477503,2147483647,973344175364,384303103,732154117,1073733343,2147483647,4815552663041,2147483647,19486749175040,1417450370306,1073733343,2147483647,2851835758849,2147483647,6734508716800,2199023254528,1357198945281,2147483647,1992864824320,1374389533952,928476296707,1073733343,2147477503,2147483647,1236940811010,2147477503,2147483647,1477464521729,2147483647,2095944039424,1683627179009,4966041727,1509676684800,1065148841473,2147483647,1477468748800,1271310318849,4966041727,1271306682112,609152225283,1073733343,2147477503,2147483647,738728539650,2147477503,2147483647,790271720961,2147483647,1168231103744,962072673792,618473520641,2147483647,790273981952,755914243584,687189339394,2147477503,2147483647,687192800769,2147483647,858993458688,790273981952,584113880577,2147483647,687194766848,652835028480,185130109954,310377607,384303103,198641668353,384303103,227507436800,227507436800,108802296065,384303103,110679293440,89388750592,104530443776,38654400258,63926143,147829207,43981186048,37844276992,31707366912,16088302848,13243644417,20955133,16428824065,63926143,16365092608,8214409986,3471487,4194271,17696802306,63926143,67108351,18410728961,67108351,18253471232,18253471232,15940210177,33554167,19864066562,63926143,77585077,19433547264,19861779712,5554379010,4194271,10477567,10133358594,10477567,33554167,14417132034,20955133,33554167,17434670594,33554167,63926143,21474666753,63926143,22502002176,18410728960,15569133312,10200466432,6705642753,20955133,7040924416,6241074946,6057343,10477567,6978059008,7208565761,20955133,7376206592,4748956672,4693949952,0,2556525570,3471487,4194271,2721645569,4194271,3489633280,3086983168,0,0,1744514560] [root8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done8 : ¬Viable cfg root8 :=
  close_chunk cfg root8 st8 [root5,root6,root7] (by decide +kernel)
    (closed_cons done5 (closed_cons done6 (closed_cons done7 (closed_nil _))))
private def root9 : St := ⟨524287,[37,733,1279,8191,131071,499423,524287],0,⟨190564215795337246567745391551225449456198131646464000,95434822145535937099667181352540437528582246860818269⟩⟩
private def st9 : List Step := FivePack.expand cfg 20 [1392506118,867871,1048447,1048573,2619391,3471487,4194271,0,0,2030037252,2619391,3471487,4194271,6057343,2556525570,3471487,4194271,2721645569,4194271,3489633280,3086983168,2055120129,4194271,2483008256,2483008257,6057343,2132184576,1744514560,1550679298,3471487,4194271,1444138497,4194271,1610599936,1677708288,1221963265,4194271,1207949824,1409274880] [root9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done9 : ¬Viable cfg root9 :=
  close_chunk cfg root9 st9 [root4,root8] (by decide +kernel)
    (closed_cons done4 (closed_cons done8 (closed_nil _)))
private def root10 : St := ⟨499423,[37,733,1279,8191,131071,499423],0,⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987⟩⟩
private def st10 : List Step := FivePack.expand cfg 18 [687205892,524287,867871,1048447,2619391,0,763726338,1048447,2619391,1023284226,2096893,2619391,1241360386,2619391,4194271,1550679297,4194271,1744816640,1342166528,1173487105,4194271,1207949824,754384384,872307714,2096893,2619391,939407874,2619391,3471487,1047756289,3471487,888700672,888700672,880115200,670564096] [root10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done10 : ¬Viable cfg root10 :=
  close_chunk cfg root10 st10 [root9] (by decide +kernel)
    (closed_cons done9 (closed_nil _))
private def root11 : St := ⟨524287,[37,733,1279,8191,15607,131071,524287],0,⟨381567997924283267459604247195219792112910336000,191090162338410399800704375554470734284528840003⟩⟩
private def st11 : List Step := FivePack.expand cfg 68 [780138756,867871,1048447,1048573,2619391,888699907,1048447,1048573,2619391,1207810820,1048573,2096893,2619391,4194271,1912596996,2096893,2619391,4194271,6942967,2650472451,2619391,4194271,6942967,3897653506,4194271,6942967,5301558273,6942967,6776335616,4443498752,3288308226,6942967,10477567,3776973825,10477567,4023385600,3352821248,2777186561,10477567,2849897984,2430794754,4194271,6942967,2885658113,6942967,3332624128,2555011584,2147466753,6942967,2221749248,1888486912,1442662146,2619391,4194271,1802140674,4194271,6942967,2013250049,6942967,1999574272,1777399552,1543491584,1424948481,4194271,1476383232,1207949824,1207955970,2619391,4194271,1424948481,4194271,1476383232,1207949824,922025472,972958724,1048573,2096893,2619391,3471487,1325395972,2096893,2619391,3471487,4194271,1543313155,2619391,3471487,4194271,1802140674,3471487,4194271,1888488705,4194271,2147466752,2080358400,1444138497,4194271,1610599936,1677708289,6057343,1550679808,1550679298,3471487,4194271,1388594689,4194271,1476383232,1610599936,1166419457,4194271,1140841472,1342166528,1140709635,2619391,3471487,4194271,1215397378,3471487,4194271,1055331840,1275058176,944244224,1140841472,1047756289,3471487,888700672,888700672,973075714,2619391,3471487,1047756289,3471487,888700672,888700672,796294656] [root11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done11 : ¬Viable cfg root11 :=
  close_chunk cfg root11 st11 [] (by decide +kernel)
    (closed_nil _)
private def root12 : St := ⟨131071,[37,733,1279,8191,15607,131071],0,⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669⟩⟩
private def st12 : List Step := FivePack.expand cfg 85 [470572295,216967,262111,378583,499423,524287,867871,1048447,1292343045,499423,524287,1048447,2619391,4194271,50237214723,20952577,63926143,67108351,516495913729,1777393663,511889374720,73642916609,67108351,122405632000,69792684800,21213929732,10477567,16777183,20952577,67108351,59864028930,20955133,67108351,672330025475,1777393663,2147205121,2147483647,739395763714,2147205121,2147483647,618395074817,2147483647,927712935424,996432412160,584039792897,2147483647,755914243584,824633720320,84824955392,36507150082,20952577,67108351,65587054081,67108351,107373361408,42949344512,26484057089,67108351,30064541184,22548405760,2533047811,2096893,2619391,4194271,4294436867,2619391,4194271,10477567,10942528769,4194271,617357556226,1777393663,2147483647,654080867841,2147483647,927712935424,790273981952,6710833409,10477567,9220258818,20955133,33554167,10729028097,33554167,11274199808,9126733312,4861591040,3604281857,4194271,5771316736,3086983169,10477567,3185180160,1550679297,4194271,1744816640,1342166528,0,648133891,499423,524287,1048447,1326467331,524287,1048447,4194271,27732886531,16777183,63926143,67108351,58645357570,63926143,67108351,87962372609,67108351,146027771650,384303103,536866807,153721241089,536866807,163207508992,146027771392,84824955392,31707366913,67108351,39728143616,31138274816,2533047810,2096893,4194271,4562839041,4194271,7650350080,3288308224,1342166528,1518334979,1048447,1048573,4194271,2784675075,1048573,2096893,4194271,15082748672,4562839042,4194271,16777183,7180591617,16777183,8053047808,4563393536,3489633280,2785009665,4194271,3489633280,1610599936,872307713,2096893,972958208,0,0,472121601,1048447,570354945,2096893,570354688,570354945,2096893,570354688] [root12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done12 : ¬Viable cfg root12 :=
  close_chunk cfg root12 st12 [root1,root10,root11] (by decide +kernel)
    (closed_cons done1 (closed_cons done10 (closed_cons done11 (closed_nil _))))
private def root13 : St := ⟨15607,[37,733,1279,8191,15607],0,⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939⟩⟩
private def st13 : List Step := FivePack.expand cfg 92 [185813766,131071,216967,262111,378583,499423,524287,0,211759619,262111,499423,524287,360664579,499423,524221,524287,575335170,524221,524287,1073604610,524287,2619391,50899259905,63926143,73642916608,1299217920,1392506114,1048573,2619391,2785009666,2619391,10477567,4191025408,2682257152,1676410112,536802305,524287,1266677250,1048573,2619391,2533352193,2619391,3604281856,1550679296,662698497,1048573,872412673,2619391,922025472,271685890,524287,1048447,461372418,1048447,1048573,536804866,1048573,2096893,671086594,2096893,2619391,704555777,2619391,754384384,670564096,536804608,536869376,268402432,335543554,1048447,1048573,352278017,1048573,402651904,352320256,255820293,378583,499423,524221,524287,867871,278636803,499423,524221,524287,367575042,524221,524287,536802305,524287,1392506113,1048573,2533352192,662698497,1048573,872412672,360663809,524287,662698497,1048573,872412672,436206593,1048573,520092160,319630595,524221,524287,867871,410989058,524287,867871,662698498,867871,1048573,763726338,1048573,2619391,1023407105,2619391,1173487104,754384384,872412673,2619391,880115200,361034240,486538242,867871,1048573,513779457,1048573,620754944,570423552,249946624,310338562,524287,867871,461372418,867871,1048573,472121601,1048573,570423552,570423552,236060672,360709122,867871,1048573,333262337,1048573,369097472,385874688,222174976,175662338,499423,524287,207759873,524287,335543554,1048447,1048573,352278017,1048573,402651904,352320256,268434946,1048447,1048573,268402432,268434688,199769089,524287,310377731,867871,1048447,1048573,249946624,318727681,1048573,318766080,318766080,251657729,867871,222174976] [root13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done13 : ¬Viable cfg root13 :=
  close_chunk cfg root13 st13 [root12] (by decide +kernel)
    (closed_cons done12 (closed_nil _))
private def root14 : St := ⟨40927,[37,733,1951,8191,40927],0,⟨14560133796401208130355457756758016000,7292108271870037590046167895849173579⟩⟩
private def st14 : List Step := FivePack.expand cfg 25 [51731458,81853,131071,68101636,131071,216967,249727,262111,102759427,216967,249727,262111,100672514,249727,262111,119868929,262111,142588162,524221,524287,142587905,524287,150994432,150994432,117425664,115873281,262111,142588162,524221,524287,142587905,524287,142605824,142605824,113231872,55543552,71921153,262111,71293952,71293952,77593859,216967,249727,262111,62486272,75916801,262111,79681536,75487744] [root14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done14 : ¬Viable cfg root14 :=
  close_chunk cfg root14 st14 [] (by decide +kernel)
    (closed_nil _)
private def root15 : St := ⟨8191,[37,733,1279,1951,8191],0,⟨355749946159138197086480105472000,178173535120337126836713365158677⟩⟩
private def st15 : List Step := FivePack.expand cfg 80 [36952836,15607,16381,40927,131071,0,153338629,131071,216967,249727,378583,524287,348124421,216967,249727,378583,524287,867871,524192002,249727,524287,2463585794,2619391,4194271,3897653505,4194271,5771316736,3086983169,10477567,3185180160,1015019522,1048573,2619391,1442836227,2619391,3995647,4194271,1676410114,3995647,4194271,1917910529,4194271,2281683200,1946141696,1534328321,4194271,1677708288,1476383232,1089666562,3995647,4194271,1086815745,4194271,1073733376,1073733376,543405827,378583,524287,867871,914656257,524287,2754953986,1048573,4194271,16984811009,33548287,21470903553,67108351,21474672128,3489633280,956299268,867871,1048573,2619391,3471487,1194190339,1048573,2619391,4194271,1912596995,2619391,4194271,6942967,2430794754,4194271,6942967,3086983169,6942967,3443711488,2555011584,2147466753,6942967,2332836608,1888486912,1424948481,4194271,1476383232,1207949824,1325395971,2619391,3471487,4194271,1550679298,3471487,4194271,1388594689,4194271,1476383232,1610599936,1166419457,4194271,1207949824,1342166528,1047756289,3471487,888700672,888700672,597094912,369496833,524287,603978497,1048573,771749632,461372418,867871,1048573,472121601,1048573,570423552,536869376,277718528,170101762,249727,524287,243733505,524287,385874945,1048573,419428864,234880512,195785730,378583,524287,193834497,524287,310377729,1048573,301988864,285211906,867871,1048573,222174976,285211648,139318273,524287,192937472,192937472,0,44039680] [root15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done15 : ¬Viable cfg root15 :=
  close_chunk cfg root15 st15 [root13,root14] (by decide +kernel)
    (closed_cons done13 (closed_cons done14 (closed_nil _)))
private def root16 : St := ⟨1951,[37,733,1279,1951],0,⟨43426507099504174449033216000,21752354428071923676805440747⟩⟩
private def st16 : List Step := FivePack.expand cfg 6 [12050947,8191,15607,40927,0,17979137,40927,22264065,81853,23573504,11786752] [root16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done16 : ¬Viable cfg root16 :=
  close_chunk cfg root16 st16 [root15] (by decide +kernel)
    (closed_cons done15 (closed_nil _))
private def root17 : St := ⟨524287,[37,61,733,5113,8191,524287],0,⟨1249960275679194705897133089037605666816000,625981556287345624524222206066474725438809⟩⟩
private def st17 : List Step := FivePack.expand cfg 90 [1392506116,867871,1048447,1048573,3471487,2305065220,1048447,1048573,6942967,7995391,12606058501,6942967,7995391,10471423,16777183,31981567,39842982402,16777183,31981567,444387033600,77267465728,31020693506,15990781,16777183,125453636608,102093001217,255852511,118715565056,22785816323,16777183,31981567,83771383,47778765314,31981567,83771383,119071437825,83771383,242601924864,61655737600,31214009345,83771383,34848895232,22785816064,17179835393,31981567,22003317760,14327741952,12599203332,6942967,7995391,10471423,31981567,39774598657,31981567,77267465728,30979225345,15990781,124833852160,22785816322,31981567,83771383,31214009345,83771383,34848895232,22785816064,14327741952,2443924225,7995391,2558524928,2302672384,2281420548,1048573,2096893,3471487,7995391,7662605827,3471487,7995391,10471423,21914355714,10471423,31981567,112680116482,83771383,111087583,202391661058,111087583,511703623,557758631940,511703623,2046820351,2147477503,2147483647,761414990849,2147483647,1099511627264,556735135234,2147477503,2147483647,584113880577,2147483647,824633720320,721554505216,584113880577,2147483647,721554505216,687194766848,180119675136,165298323201,511703623,130996127488,29678894081,111087583,30215822336,11001657858,10471423,15990781,16754276609,15990781,25585249538,77585077,83771383,21103140864,25466500096,14071887104,10220108801,31981567,10234101248,3589880579,3471487,7995391,10471423,4387959299,7995391,10471423,16777183,5500828675,10471423,15990781,16777183,7204338690,15990781,16777183,8187279873,16777183,10737396992,8053047808,6140459777,16777183,6979308032,5905568256,5193825793,16777183,5368698368,4294958848,4093640194,10471423,15990781,4523654658,15990781,16777183,4861197313,16777183,4831828480,4563393536,4093639936,3853483520,2388382721,7995391,2558524928,2302672384,2281694722,3471487,7995391,2388382721,7995391,2558524928,2302672384,1221963264] [root17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done17 : ¬Viable cfg root17 :=
  close_chunk cfg root17 st17 [] (by decide +kernel)
    (closed_nil _)
private def root18 : St := ⟨8191,[37,61,733,5113,8191],0,⟨2384110022886647617143884828639232000,1193967342862488721872223049716042407⟩⟩
private def st18 : List Step := FivePack.expand cfg 89 [628773383,262111,357703,378361,499711,524287,867871,1048447,6495346180,3471487,7995391,10471423,19396213,18006227970,10471423,31981567,85841463554,83771383,111087583,171563792385,111087583,602281550594,2046820351,2147483647,556735135233,2147483647,618475290112,618475290112,140414704640,23538433024,9210690307,10471423,15990781,19396213,14408677890,15990781,19396213,22003314434,19396213,83771383,28861564673,83771383,32168210944,21445474048,15206630912,11769214721,19396213,12413576192,8689503232,8209595394,19396213,31981567,7448145664,8698985984,5275769856,1523308802,1048447,2861623,4584181250,2861623,10471423,17376909314,10471423,22892983,73202798594,77585077,83771383,98067537153,83771383,395157532928,124651817728,26372716290,77585077,96860671,19861779712,24796331776,5696453888,1968796416,1376252417,1048447,3468765955,2096893,7995391,12107551,14466535427,7995391,12107551,31981567,85858449409,255852511,94153723904,32083505409,31981567,58334377984,17397972224,4093640194,12107551,15990781,4649299457,15990781,4861197312,4093639936,3486974464,1207301636,524287,867871,1048447,3471487,9937469699,3471487,10471423,16777183,96538994434,63963007,111087583,243808777986,111087583,127926013,923422988546,2046816223,2147483647,1113468025089,2147483647,1683627179008,1374389533952,654003108098,1777401343,2147483647,710960537089,2147483647,1030792150528,824633720320,152856514048,14408677889,16777183,19327314689,63963007,20468162048,12348006400,2032351234,1048447,6942967,18616095490,10471423,63963007,101729351170,63963007,83771383,461427272961,1777399807,455014350592,255584581120,18421345792,1999574272,2029793282,2096893,3471487,3355028738,3471487,10471423,4387959297,10471423,5026283008,3518397952,2221751552,944244224,0,680410625,1048447,972958721,2096893,1342011392,821982209,2096893,905857537,3471487,888700672] [root18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done18 : ¬Viable cfg root18 :=
  close_chunk cfg root18 st18 [root17] (by decide +kernel)
    (closed_cons done17 (closed_nil _))
private def root19 : St := ⟨5113,[37,61,733,5113],0,⟨291029055528155226702134378496000,145765760329933917943135520658777⟩⟩
private def st19 : List Step := FivePack.expand cfg 8 [19127300,8191,31231,40903,72223,0,27483137,40903,34031105,131071,41942528,26177793,72223,18489088,18489088] [root19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done19 : ¬Viable cfg root19 :=
  close_chunk cfg root19 st19 [root18] (by decide +kernel)
    (closed_cons done18 (closed_nil _))
private def root20 : St := ⟨2557,[37,61,733,2557],0,⟨56908301824042867951140864000,28508852010548389975187858529⟩⟩
private def st20 : List Step := FivePack.expand cfg 8 [7503875,4513,5113,8191,19299840,0,14940162,16381,31231,22540034,31231,72223,30481408,18489088,18488576] [root20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done20 : ¬Viable cfg root20 :=
  close_chunk cfg root20 st20 [root19] (by decide +kernel)
    (closed_cons done19 (closed_nil _))
private def root21 : St := ⟨1279,[37,61,733,1279],0,⟨22247186014090253303808000,11149335944680637456076597⟩⟩
private def st21 : List Step := FivePack.expand cfg 8 [3050756,1951,2557,4513,8191,0,0,3321345,8191,6028289,16381,6814208,4848897,16381,4717568] [root21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done21 : ¬Viable cfg root21 :=
  close_chunk cfg root21 st21 [root16,root20] (by decide +kernel)
    (closed_cons done16 (closed_cons done20 (closed_nil _)))
private def root22 : St := ⟨733,[37,61,733],1,⟨17380614073508010393600,8717229041970787690443⟩⟩
private def st22 : List Step := FivePack.expand cfg 72 [1770757,739,1279,1951,4513,5119,12828162,8191,31231,132255236,131071,262111,357703,499711,209713412,262111,357703,499711,524287,301951748,357703,499711,524221,524287,366287874,524221,524287,536802305,524287,1266677251,1048573,2861623,4194271,2533352194,2861623,4194271,3617091329,4194271,5301558272,3086983168,1556722689,4194271,1744816640,1342166528,662698497,1048573,872412673,2861623,915719168,391773186,524221,524287,545189633,524287,1140848386,1048573,4194271,1677716737,4194271,1879033344,1140841472,662698497,1048573,822081024,385826562,524287,1442527,662698498,1048573,1442527,822081025,1442527,853975808,600091136,369286912,461372418,1048573,1442527,536869377,1442527,461608448,392367104,228929793,524287,335543554,1048447,1048573,352278017,1048573,402651904,352320256,247856641,524287,360709122,1048447,1048573,385828353,1048573,436206080,385874688,310377730,1048447,1048573,301952513,1048573,318766080,301988864,142588164,357703,499711,524221,524287,137357826,524221,524287,142587905,524287,176160256,150994432,135921154,524221,524287,142587905,524287,226491904,184548864,142587905,524287,184548864,167771648,97295104,127926016,16989440,0,2247426,5119,8191,2784513,8191,3931648,2883072,1299712,1883648] [root22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done22 : ¬Viable cfg root22 :=
  close_chunk cfg root22 st22 [root21] (by decide +kernel)
    (closed_cons done21 (closed_nil _))
private def root23 : St := ⟨367,[37,61,367],1,⟨23679310726850150400,11892536210055644871⟩⟩
private def st23 : List Step := FivePack.expand cfg 48 [798469,487,733,739,1279,1951,2695940,1279,5119,8191,9739,106606340,40927,108631,131071,378583,4533628416,137309442,131071,524287,253753345,524287,436206593,1048573,486537728,134217472,150993666,378583,524287,139318273,524287,192937472,192937472,96917248,3521538,8191,11743,5635075,11743,15583,16381,6951682,15583,16381,8476929,16381,10483712,7862784,6233089,16381,7076352,6028032,3757568,3800579,9739,11743,11839,3116289,11743,3193856,4133378,11839,15583,3030784,4238337,16381,4193536,3030784,2493184,0,1264897,1951,2247425,8191,2227712,1186819,1951,2557,4513,1623041,2557,2127362,5113,8191,2126849,8191,2883072,2358784,1513474,4513,5113,1155328,1554176,1155328,998912] [root23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done23 : ¬Viable cfg root23 :=
  close_chunk cfg root23 st23 [root22] (by decide +kernel)
    (closed_cons done22 (closed_nil _))
private def root24 : St := ⟨61,[23,37,61],1,⟨64345953062092800,32404730817590313⟩⟩
private def st24 : List Step := FivePack.expand cfg 34 [387335,229,367,487,739,919,1279,1471,1675267,1831,1951,4513,2519299,1951,4513,8191,11181058,8191,15607,58877697,131071,90176514,249727,262111,95895041,262111,113231872,96456704,19727104,2454785,8191,5242113,16381,5503744,3800576,2247425,8191,3538432,1155328,0,669956,739,919,1279,1471,851201,1471,1294336,720128,879618,1471,2557,1153025,2557,1513473,5113,1554176,940800,800000,401921,1471,399872,337920,429569,1471,446976,399872] [root24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done24 : ¬Viable cfg root24 :=
  close_chunk cfg root24 st24 [root23] (by decide +kernel)
    (closed_cons done23 (closed_nil _))
private def root25 : St := ⟨1074559,[127,131071,524287,1015423,1074559],0,⟨23205612468287946688527735549650771981887340544000,11621382172699756645186356459357142252850599830897⟩⟩
private def st25 : List Step := FivePack.expand cfg 31 [2854028547,2149117,4194271,8123383,5192266500,4194271,4298233,8123383,16777183,10133358596,4298233,8123383,16777183,33554167,54482227713,33554167,152845139969,257917441,152687124736,16636688386,16777183,33554167,26843492610,33554167,68771743,38654400257,68771743,50616002560,30809740800,21474666753,68771743,20906609664,12348006401,33554167,12884800000,9663599872,9352954883,8123383,16777183,33292033,15726869250,16777183,33292033,24964448002,33292033,67108351,29296988928,27917073920,14914830592,11542701569,33292033,9588105472,8522760448,6758654465,16777183,7516177920,5368698368,3489633281,8123383,4159172096,2859430656] [root25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done25 : ¬Viable cfg root25 :=
  close_chunk cfg root25 st25 [] (by decide +kernel)
    (closed_nil _)
private def root26 : St := ⟨1310719,[23,73,127,131071,524287,1015423,1310719],0,⟨28305595196577554983981418943230959510962044928000,14175458415981674649993174829908952543800838632177⟩⟩
private def st26 : List Step := FivePack.expand cfg 43 [3166696965,2991103,4194271,8123383,10485751,12058531,3780753923,4194271,8123383,10485751,5771316739,8123383,10485751,16777183,6758654467,10485751,16777183,23928823,8724144643,16777183,23928823,33554167,10737396995,23928823,33554167,38273023,11868696066,33554167,38273023,12884800001,38273023,14084472320,12859735552,10737333249,38273023,11022630400,10410262016,9571528961,33554167,9663599872,8589866752,7784612865,23928823,8422945536,6891500800,6710880514,16777183,23928823,7247742977,23928823,7657223168,6508639744,5637133312,4809042434,10485751,16777183,5200932353,16777183,5368698368,4563393536,4194300160,4093608450,8123383,10485751,4809042434,10485751,16777183,5200932353,16777183,5368698368,4831828480,4362072321,16777183,4294958848,3509301250,10485751,12058531,3690984193,12058531,3086983936,3086983936,3355440129,12058531,3086983936,3086983936] [root26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done26 : ¬Viable cfg root26 :=
  close_chunk cfg root26 st26 [] (by decide +kernel)
    (closed_nil _)
private def root27 : St := ⟨1015423,[23,73,127,131071,524287,1015423],1,⟨21595455319654506671128401903710143669862400,10815024742894300494608817625981581516557583⟩⟩
private def st27 : List Step := FivePack.expand cfg 91 [1965858821,1048573,1074559,1310719,2991103,4194271,3791639815,1074559,1310719,2991103,4194271,8123383,10403839,12058531,84438985989,33292033,34385887,67108351,137543551,257917441,1535153516546,2147477503,2147483647,2199016963073,2147483647,5703716566272,2714419329536,1119274521604,2147477503,2147483647,4126679071,4261412863,1374385601795,2147483647,4126679071,4261412863,2199023254531,4126679071,4261412863,8522760703,2244913414400,2727304232192,2181826739968,1122456707072,1431834721792,1683627179010,4126679071,4261412863,1452591032832,1840930356736,1056429842176,1090921692928,178239780099,137543551,257917441,536866807,332305219074,257917441,536866807,470441412353,536866807,618470561538,2147477503,2147483647,618473520641,2147483647,927712935424,790273981952,395133969664,177447199233,536866807,197566984704,180387246848,114436234241,257917441,103166976256,70153543936,18159096326,8123383,10485751,12058531,33292033,38273023,67108351,50718554115,33292033,38273023,67108351,68182083585,38273023,169971792384,74096572417,67108351,107373361408,62276549632,35399895044,12058531,33292033,38273023,67108351,162054738436,257917441,303792127,593007031,612366631,165067162113,612366631,156765857536,155541569024,151809799936,156765857536,45809837313,38273023,69809993728,48377100801,67108351,59055348736,42949344512,29133410561,38273023,35517365248,19708883201,38273023,22657629440,22657629441,67108351,22548405760,18253471232,5120768002,4194271,8123383,8120108546,8123383,23928823,12087593731,23928823,33554167,38273023,14165862914,33554167,38273023,16106000129,38273023,18371051008,15309209088,12884800001,38273023,13472103936,12247367168,8422945536,6368731905,23928823,6125778688,5301558274,8123383,10403839,5978809601,10403839,6159072512,4827381248,4419120130,10403839,12058531,3995074049,12058531,3086983936,3858729728,3495689729,12058531,3086983936,3279920384,0,0,2057878529,4194271,2483008257,8123383,2339534080,2147466753,8123383,2209560064] [root27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done27 : ¬Viable cfg root27 :=
  close_chunk cfg root27 st27 [root25,root26] (by decide +kernel)
    (closed_cons done25 (closed_cons done26 (closed_nil _)))
private def root28 : St := ⟨1048573,[23,73,127,7933,131071,1048573],1,⟨22300470509217237999271036431856013043302400,11168097373932740692827966004835802296738733⟩⟩
private def st28 : List Step := FivePack.expand cfg 79 [1912596998,1074559,1158217,1310719,2991103,4194271,4632871,2596134402,2149117,4194271,4676478466,4194271,4298233,8589867010,4298233,33554167,33248198146,33554167,128958847,53686667009,128958847,47456855552,33013464832,8589866752,8321379072,3489633280,3076224260,1310719,2991103,4194271,10403839,9783369732,4194271,10485751,12058531,33292033,38186403842,33554167,106555963,61202800385,106555963,63081129984,34097907968,14428393218,12058531,33292033,19293649408,12784140544,11190316544,8522760448,3445750529,4194271,5301558272,3690958337,10403839,3162766848,2663382784,3166696965,2991103,4194271,4632871,10485751,12058531,3780753923,4194271,4632871,10485751,5301558274,4632871,10485751,6893711875,9265741,10485751,23928823,9043363075,10485751,23928823,33554167,14428393218,23928823,33554167,17611613441,33554167,21474666753,74125927,22534281472,16106000128,10337251329,33554167,10737333248,9126733312,8724144642,23928823,33554167,9571528962,33554167,37062967,10200466433,37062967,10081126912,10081126912,8589866752,6891500800,6207564289,23928823,6125778688,4076926210,9265741,10485751,5040562945,10485751,6207564289,23928823,6125778688,4697616384,4026528256,3892283394,4632871,10485751,4299304194,9265741,10485751,5040562945,10485751,6207564288,4865388288,4194300160,3187415043,9265741,10485751,12058531,3409792514,10485751,12058531,3690984193,12058531,3086983936,3086983936,3355440129,12058531,3086983936,3086983936,3187667969,12058531,3086983936,3086983936,1914305794,4194271,4632871,2281683201,4632871,2223778048,1779022336,2147466753,4632871,2001400064,1704896256] [root28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done28 : ¬Viable cfg root28 :=
  close_chunk cfg root28 st28 [] (by decide +kernel)
    (closed_nil _)
private def root29 : St := ⟨524287,[23,73,127,7933,131071,524287],1,⟨21267426532812408088767255751006617600,10650758100707094968903420176597911921⟩⟩
private def st29 : List Step := FivePack.expand cfg 87 [1266677258,741679,942079,1015423,1048573,1074559,1158217,1310719,2991103,4194271,4632871,1791896324,1015423,1048573,1483357,4194271,4680554500,4194271,8123383,12058531,16777183,8120108546,8123383,16777183,12997412610,16777183,33554167,19327314689,33554167,23085266688,14495399936,9932092161,33554167,10200466432,5978809602,12058531,16777183,5595158273,16777183,6442438144,6442438144,3858729728,4831828480,4437105410,4194271,12058531,7180591616,3665793280,3037915138,2966713,4194271,4746740739,4194271,12058531,16777183,8589867010,16777183,33554167,10737396993,33554167,11274199808,8589866752,4244602624,5100263424,4093608448,1946141696,1718351877,1015423,1048573,1158217,4194271,4632871,3670995202,4194271,8123383,5301558274,8123383,16777183,6368731905,16777183,6979308032,5368698368,4419120129,16777183,4294958848,3541907971,1158217,4194271,4632871,131623828225,67108351,441639160577,536866807,558341479170,2147477503,2147483647,584113880577,2147483647,618475290112,618475290112,4831800065,4632871,6374830337,9265741,8153851904,3854548481,9265741,4595807488,2798252033,4194271,3489633280,1946141697,4632871,1704896256,1482518528,0,0,1358242306,2149117,4194271,1788065282,4194271,4298233,2013250049,4298233,2544553728,1994379776,1409274880,1593706499,1310719,2991103,4194271,2537551874,2991103,4194271,2775743490,4194271,10485751,3690958337,10485751,4026528256,2852124160,3086983169,10485751,3187667968,1531444737,4194271,1677708288,1677708288,1803549187,2991103,4194271,4632871,1770732802,4194271,4632871,1946141697,4632871,1779022336,1482518528,1879033345,4632871,1704896256,1556644352,1148583425,4194271,1207949825,4632871,1186014976,1275058177,4632871,1186014976,1186014976] [root29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done29 : ¬Viable cfg root29 :=
  close_chunk cfg root29 st29 [root27,root28] (by decide +kernel)
    (closed_cons done27 (closed_cons done28 (closed_nil _)))
private def root30 : St := ⟨741679,[23,7933,131071,741679],0,⟨30085801908218969023278995981991936000,15067021721641653310956250628298933057⟩⟩
private def st30 : List Step := FivePack.expand cfg 7 [617076738,1015423,1483357,844831745,1483357,1162951682,2966713,4194271,1376554497,4194271,1610599936,1207949824,735745024] [root30]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done30 : ¬Viable cfg root30 :=
  close_chunk cfg root30 st30 [] (by decide +kernel)
    (closed_nil _)
private def root31 : St := ⟨942079,[73,127,7933,131071,942079],0,⟨38214907051147295784503662677590016000,19138097150522594153983534164587686257⟩⟩
private def st31 : List Step := FivePack.expand cfg 3 [693369858,1015423,1158217,942312448,741258752] [root31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done31 : ¬Viable cfg root31 :=
  close_chunk cfg root31 st31 [] (by decide +kernel)
    (closed_nil _)
private def root32 : St := ⟨1015423,[23,73,127,131071,1015423],1,⟨41190062178906453459030917937679564800,20628062002098660646952561528288097009⟩⟩
private def st32 : List Step := FivePack.expand cfg 6 [844831747,1074559,1310719,2991103,739296257,2149117,790874880,1027603457,2991103,861437440,765722368] [root32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done32 : ¬Viable cfg root32 :=
  close_chunk cfg root32 st32 [] (by decide +kernel)
    (closed_nil _)
private def root33 : St := ⟨1158217,[23,127,131071,1158217],1,⟨46982414672815173476707140772665753600,23528886077905172956030595087573607111⟩⟩
private def st33 : List Step := FivePack.expand cfg 3 [685664257,1310719,838860033,2991103,765722368] [root33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done33 : ¬Viable cfg root33 :=
  close_chunk cfg root33 st33 [] (by decide +kernel)
    (closed_nil _)
private def root34 : St := ⟨1310719,[23,73,127,7933,131071,1310719],0,⟨53168566332031020221918139377516544000,26626925723889211081995399448108075377⟩⟩
private def st34 : List Step := FivePack.expand cfg 2 [775945473,2991103,765722368] [root34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done34 : ¬Viable cfg root34 :=
  close_chunk cfg root34 st34 [] (by decide +kernel)
    (closed_nil _)
private def root35 : St := ⟨131071,[23,73,127,7933,131071],1,⟨40564396920800033738646041395200,20314747649106491232671075530383⟩⟩
private def st35 : List Step := FivePack.expand cfg 102 [652256521,235519,429823,524287,741679,942079,1015423,1074559,1158217,1310719,4726200322,4194271,4632871,8120108545,4632871,20203487490,33554167,37062967,27917066753,37062967,42696537856,27278343424,6374830337,9265741,9043363073,33292033,8522760448,1038452228,524287,1015423,1310719,3438583,5463225605,3438583,4194271,8596459,10403839,16777183,11073360133,4194271,10403839,16777183,33292033,40616959,75387919876,33554167,40616959,128958847,167771839,225379913220,128958847,167771839,665845759,671083339,434064046083,167771839,671083339,1073733343,1721159023619,1073733343,2147483647,4126683103,6535821647105,4126683103,24015260140544,3435973835009,4126683103,4753938934528,1980807889408,429493336832,463852804096,324806280193,1073733343,343594669568,191763578368,193272001536,143640447232,76343637249,167771839,64424386048,64424386048,14315682305,16777183,21206359041,67108351,21474672129,83230711,21307062016,13958616066,33292033,40616959,12784140545,40616959,10397941504,12347555328,9588105472,10397941504,10133358596,8596459,10403839,16777183,33554167,11828727298,16777183,33554167,16374530561,33554167,19864066560,13421666560,10819992322,16777183,33554167,14763920897,33554167,17179733504,11811066624,11542701570,33554167,40616959,12347933185,40616959,10397941504,10397941504,9663599872,5914363649,16777183,6174003200,5659688193,16777183,5905568256,5905568256,1738403843,1310719,3438583,4194271,3620401412,3438583,4194271,8123383,10485751,5886853891,4194271,8123383,10485751,12995292675,8123383,10485751,33554167,32677070593,33554167,53686667008,25333574145,33554167,32748866816,14495399936,8318344193,10485751,12079585025,33292033,9588105472,7717512448,5301558274,8123383,10485751,7148576769,10485751,9730776833,33554167,9663599872,6710880512,4419120129,10485751,5033160448,3858756096,2200692994,4194271,8123383,2684333314,8123383,10403839,2859430657,10403839,2663382784,2663382784,2209560064,2013250048,1509948162,3438583,4194271,1870588929,4194271,2281683200,1677708288,1100346369,4194271,1140841472,0,0,0,0,532981248,0,0] [root35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done35 : ¬Viable cfg root35 :=
  close_chunk cfg root35 st35 [root29,root30,root31,root32,root33,root34] (by decide +kernel)
    (closed_cons done29 (closed_cons done30 (closed_cons done31 (closed_cons done32 (closed_cons done33 (closed_cons done34 (closed_nil _)))))))
private def root36 : St := ⟨524287,[23,73,127,7933,524287],1,⟨162257587683200134954584165580800,81259455567647267274251513886351⟩⟩
private def st36 : List Step := FivePack.expand cfg 12 [310377734,741679,942079,1015423,1048573,1074559,1158217,189869824,241172224,308688386,1048573,1074559,318766081,1074559,275087104,275087104,301988866,1074559,1158217,275087104,296503552,275087104,296503552] [root36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done36 : ¬Viable cfg root36 :=
  close_chunk cfg root36 st36 [] (by decide +kernel)
    (closed_nil _)
private def root37 : St := ⟨7933,[23,73,127,7933],1,⟨309481788031006116780441600,154990407100781189070588273⟩⟩
private def st37 : List Step := FivePack.expand cfg 92 [213547528,81919,94207,131071,149503,235519,429823,524287,741679,11536574980,4632871,11960173,30146191,38273023,168064934914,167770111,482339071,287222429696,123478802176,15117658368,9646780928,11634998784,1457365509,741679,1015423,1158217,1310719,4632871,3374297600,3170761731,1310719,8123383,10403839,35549189379,23928577,38273023,55016887,66094942466,38273023,47857153,355593644800,200884384001,593007031,151809799936,56950257920,37851618048,3509301249,10403839,2663382784,2663382784,2242308097,1310719,11094766850,10485751,23928577,21474818049,23928577,27565720577,47857153,42114294528,9188573440,2537551873,4632871,2520281601,9265741,2520281344,1186014976,0,462029573,235519,524287,942079,1015423,1310719,1448162817,1015423,4202556673,8123383,5588887296,838859014,942079,1015423,1048573,1310719,2990059,2991103,964688898,1015423,1048573,1510949121,1048573,3157375489,8123383,3509301248,1442836224,1169767172,1048573,1310719,2990059,2991103,1677716739,1310719,2990059,2991103,2852124419,2991103,8123383,10485751,3445750530,8123383,10485751,3769249537,10485751,4194300160,3355440128,2989404673,10485751,3019896064,2852124160,1770114817,2991103,1770732800,1770732800,1509948161,2991103,1483587072,956818689,2991103,765722368,957152768,1073738755,1310719,2990059,2991103,1509948161,2991103,1435729408,956818689,2991103,765722368,957152768,1027603457,2991103,861437440,765455104,765722368,437124609,1015423,601130240,552389889,1310719,650116608,503315968,271317762,524287,1015423,411040771,1015423,1048573,1158217,487403009,1048573,620754944,469760513,1158217,389160704,352097792,259948288,199437825,524287,335543554,1015423,1048573,341181954,1048573,1310719,369097473,1310719,377486848,335544064,335543296,0,189869824] [root37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done37 : ¬Viable cfg root37 :=
  close_chunk cfg root37 st37 [root35,root36] (by decide +kernel)
    (closed_cons done35 (closed_cons done36 (closed_nil _)))
private def root38 : St := ⟨1048447,[23,3967,74167,1048447],1,⟨24848278641817149006269549391328051200,12444042465440801271012826929374821779⟩⟩
private def st38 : List Step := FivePack.expand cfg 15 [1325236740,1310719,2031103,2096893,5077759,2243950594,2031103,2096893,3704731650,2096893,10485751,11142156290,10485751,16248823,19126009601,16248823,33277589504,15078907648,4026528256,3589880577,10485751,3858756096,1787370497,2096893,2650472448,1744614913,5077759,1462394368,1299906304] [root38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done38 : ¬Viable cfg root38 :=
  close_chunk cfg root38 st38 [] (by decide +kernel)
    (closed_nil _)
private def root39 : St := ⟨1310719,[23,3967,8191,74167,1310719],0,⟨31064140311586815507776850905530368000,15556955092875559376049205634660824083⟩⟩
private def st39 : List Step := FivePack.expand cfg 2 [1216347137,2031103,1592384512] [root39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done39 : ¬Viable cfg root39 :=
  close_chunk cfg root39 st39 [] (by decide +kernel)
    (closed_nil _)
private def root40 : St := ⟨2031103,[23,8191,74167,2031103],1,⟨48137283053150350437246393571187097600,24107209981700751477144734845666007571⟩⟩
private def st40 : List Step := FivePack.expand cfg 2 [1104919809,2621119,880695808] [root40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done40 : ¬Viable cfg root40 :=
  close_chunk cfg root40 st40 [] (by decide +kernel)
    (closed_nil _)
private def root41 : St := ⟨2621119,[23,3967,74167,2621119],0,⟨62120696604542872515673873478320128000,31110123967137802470392752240500476883⟩⟩
private def st41 : List Step := FivePack.expand cfg 1 [712944128] [root41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done41 : ¬Viable cfg root41 :=
  close_chunk cfg root41 st41 [] (by decide +kernel)
    (closed_nil _)
private def root42 : St := ⟨74167,[23,3967,8191,74167],1,⟨23700058221120312124463539814400,11869023866195240456611375614957⟩⟩
private def st42 : List Step := FivePack.expand cfg 100 [908235015,524287,912409,942079,1048447,1310719,2031103,2621119,3083594246,1048447,1048573,1310719,2031103,2621119,5077759,49618394116,16777183,60293119,120586009,167771839,871691064838,379735039,519962623,607576063,934307839,1342012159,2147483647,2754644644611,2147483647,3037880311,8588877823,6219112641538,3037880311,8588877823,18517696037377,8588877823,59257158537728,8382744755200,4180123307777,8588877823,5084615671040,2885862948352,1872921245445,607576063,1342012159,2147483647,3858284959,4159700983,110014946761475,137422045183,191346245263,246960619519,158310196050690,191346245263,246960619519,168384695831296,158054796492032,113276977195520,102735617719808,2920218457858,2147483647,4159700983,6764763543553,4159700983,14051642179329,27948498943,13862455475712,3860202512128,3195455666436,3858284959,4159700983,8588877823,10399252459,2839697729537,4159700983,3660536864768,3860202512129,8588877823,4260083400192,3160707038721,10399252459,2662208629504,2662208629504,1358116305409,4159700983,1530769961472,2262877334529,8588877823,2198752722688,1613722023173,934307839,1342012159,2147483647,3858284959,4860608503,2468773495043,2147483647,4860608503,8588877823,6388484637698,4860608503,8588877823,12909776183809,8588877823,28381270981376,8795010890752,3110789441793,8588877823,3572973174272,2473596812800,2147219454210,2147483647,4860608503,4157528340481,4860608503,6143809147648,2644171025408,2473901161219,3858284959,4860608503,8588877823,2098907017473,4860608503,2644171025408,2877480233473,8588877823,3023284993536,2473596812800,1111186067968,1710934192896,822190898177,2147483647,1271310318848,923304365057,2147483647,1374389533952,1168231103745,3858284959,987720949504,58846084096,34728770560,42949590784,49528579076,41937919,60293119,83885839,167751679,67100670208,55952014336,53686936833,167771677,53686936576,42944429824,12343838466,10485751,16777183,20300413697,16777183,32480626176,16374530560,5882074115,2621119,16248823,16777183,18556037634,16248823,16777183,33277589505,16777183,131718292992,32480626176,6499528961,16777183,7516177920,6442438144,4193790208,3249765633,10155517,3412253440,846715393,1048447,1829502209,2096893,4023558400,1190787586,1048447,2031103,2393649922,2031103,2096893,5221627393,16248823,5459604224,5034991872,1592384512,0,0,0,0] [root42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done42 : ¬Viable cfg root42 :=
  close_chunk cfg root42 st42 [root38,root39,root40,root41] (by decide +kernel)
    (closed_cons done38 (closed_cons done39 (closed_cons done40 (closed_cons done41 (closed_nil _)))))
private def root43 : St := ⟨2031103,[23,73,127,81919,524287,1048447,2031103],0,⟨29226160375036777117583739135762610532495917056000,14636473509217554262477016413271429463621023621883⟩⟩
private def st43 : List Step := FivePack.expand cfg 44 [4419680005,2096893,2991103,11960173,16248823,16777183,9776879109,2991103,11960173,16248823,16777183,30146191,95025605378,38273023,167770111,384713526017,167770111,911982013185,2147483647,1271310318848,107372870912,11099040514,16248823,16777183,14298963969,16777183,19327314688,13958616064,11959133443,16777183,30146191,38273023,14763920898,30146191,38273023,14470171649,38273023,15921577473,60292381,16399527424,15921577472,11093798145,38273023,11022630400,12247367168,12348006402,30146191,38273023,10611459073,38273023,11022630400,12247367168,8682102784,6125778948,11960173,16248823,16777183,23928823,6123608578,16248823,16777183,6759510274,16777183,23928823,8321482753,23928823,9188667904,7274361856,6710873089,23928823,6891500800,6759510274,16777183,23928823,7784612865,23928823,8422945536,6891500800,6710873089,23928823,6891500800,6125778688,3827255296,4419679745,16777183,4294958848,4294958848] [root43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done43 : ¬Viable cfg root43 :=
  close_chunk cfg root43 st43 [] (by decide +kernel)
    (closed_nil _)
private def root44 : St := ⟨1048447,[23,73,127,3967,81919,524287,1048447],0,⟨14389297827701967559309488404218893041664000,7206170001825389585105736347822552309568261⟩⟩
private def st44 : List Step := FivePack.expand cfg 86 [2784675076,1048573,2031103,2096893,2991103,9382102532,2991103,11960173,16121887,30146191,61382091268,23928823,37067647,38273023,167770111,388850071043,167770111,519962623,612366631,939294337284,519962623,612366631,2147477503,2147483647,2215531967493,2147477503,2147483647,4159700983,5368643551,8588877823,3435964004612,2147483647,4159700983,5368643551,8588877823,7765300867331,4159700983,5368643551,8588877823,15041478754307,5368643551,8588877823,39186755071,62921081025282,39186755071,137422045183,104080021468416,74757592579328,28996051530240,13793737784832,12970642819074,8588877823,39186755071,20750728820224,10658797379072,9894387251968,4791975532290,5368643551,8588877823,6184677370625,8588877823,7558212484096,5496881806592,4209016543745,8588877823,5084615671040,3572973174272,3917010171907,4159700983,5368643551,8588877823,5257862042370,5368643551,8588877823,7387253526017,8588877823,8932432935680,6321414077440,4724406324737,8588877823,5909147941888,4397505445376,2662208628994,5368643551,8588877823,3178236982017,8588877823,3435551129088,2748440903168,2491050607617,8588877823,2611018857984,2198752722688,1626445771778,2147483647,5368643551,2714419329538,5368643551,8588877823,2920542091521,8588877823,3160707038720,2611018857984,1546169342464,1065148841473,2147483647,1580547963905,5368643551,1546169342464,1271310318848,482525314049,612366631,538882635008,391914643712,120105596418,74135293,167770111,272609268993,167770111,569623892226,2147477503,2147483647,584113880577,2147483647,755914243584,687194766848,155690662912,135246897922,167770111,519962623,171796593665,519962623,183026843136,133110431488,67108044288,10524952065,16121887,11091857921,32243773,11865708288,9544156930,30146191,32243773,8199763712,10318007297,38273023,10410262016,8199763712,0,4294436867,2991103,11960173,16121887,6125778947,11960173,16777183,23928823,5740882945,16777183,6442438145,23928823,6508639744,6442438145,23928823,6508639744,6125778688,3827255296,4127203072,3062889473,11960173,3061804288] [root44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done44 : ¬Viable cfg root44 :=
  close_chunk cfg root44 st44 [root43] (by decide +kernel)
    (closed_cons done43 (closed_nil _))
private def root45 : St := ⟨524287,[23,73,127,3967,8191,81919,524287],0,⟨13724379108646272928470928843603968000,6873184816996366611860910802188906363⟩⟩
private def st45 : List Step := FivePack.expand cfg 79 [1644163845,655351,1048447,1048573,2031103,2991103,4714569733,2031103,2991103,5242807,16121887,16777183,13166300676,5242807,16248823,16777183,38273023,45957836035,16248823,16777183,38273023,172450291457,303792127,179844939008,158694728705,303792127,155541569024,65523415040,16898775810,16777183,38273023,24964448001,38273023,30006049792,19595787776,17179835393,38273023,18983419392,14084472320,7226504707,5242807,16777183,23928823,13924895237,10485613,16777183,23928823,37067647,38273023,21474535428,16777183,23928823,37067647,38273023,36507150083,23928823,37067647,38273023,75040788738,37067647,38273023,159299614465,74135293,566223511041,2147483647,687194766848,177411379201,519962623,183026843136,46853505537,74135293,58122069504,52663679488,30246032130,37067647,38273023,34398776321,74135293,43888093184,39803943680,21944046849,74135293,22537128960,26331839488,17179835395,23928823,37067647,38273023,22205947650,37067647,38273023,23723293953,74135293,24909458176,28168944640,16606305792,20820524288,16463030018,37067647,38273023,14233976320,17758682624,11268564480,14084472320,8321482753,23928823,9188667904,7657223168,6626907907,10485613,16121887,16777183,7717411074,16121887,16777183,7222605313,16777183,8589917697,32243773,8770306048,8589917696,5674904065,16777183,6174003200,6979308032,4127203072,4831828480,0,2785009666,2031103,2991103,4419680003,2991103,11960173,16248823,6125778947,11960173,16248823,23928823,6123608577,16248823,6759510273,23928823,7274361856,6759510273,23928823,6891500800,6125778688,3827255296,4419679744,3062889473,11960173,3061804288,2079849473,2991103,2201451520,1627159808] [root45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done45 : ¬Viable cfg root45 :=
  close_chunk cfg root45 st45 [root44] (by decide +kernel)
    (closed_cons done44 (closed_nil _))
private def root46 : St := ⟨655351,[23,73,127,3967,8191,655351],0,⟨17155264468402008545340118712451072000,8591379421964278830964070738212662099⟩⟩
private def st46 : List Step := FivePack.expand cfg 49 [1195360003,1048447,2031103,2991103,1794940932,2031103,2096893,2991103,5242807,2567313923,2096893,2991103,5242807,4294436867,2991103,5242807,16248823,6508640003,5242807,16248823,23928823,11408347908,10485613,16248823,23928823,38273023,20300146691,16248823,23928823,38273023,39257156098,23928823,38273023,96444220417,38273023,1882126796289,2147483647,3435973835008,61236836608,30246032129,38273023,44090522368,26331839488,15858851074,23928823,38273023,21057363969,38273023,28168944640,18371051008,14165862913,38273023,15921577472,12247367168,7019491329,23928823,7657223168,6508639744,6039713538,10485613,16248823,6710792193,16248823,7539453696,5979566592,4159698688,2919316481,5242807,3858705665,10485613,4026475264,3103741441,10485613,3187626240,2650472450,2991103,5242807,2919316481,5242807,3607051009,10485613,4026475264,3103741441,10485613,3019856384,1914305793,5242807,2097122560,1929352704,1494891522,2991103,5242807,1387871745,5242807,1426043392,1426043392,1052868096] [root46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done46 : ¬Viable cfg root46 :=
  close_chunk cfg root46 st46 [] (by decide +kernel)
    (closed_nil _)
private def root47 : St := ⟨81919,[23,73,127,3967,8191,81919],0,⟨26177175729076906067792756736000,13109584668314046718421228834949⟩⟩
private def st47 : List Step := FivePack.expand cfg 74 [746621958,262111,429823,524287,655351,1048447,2031103,8144129284,2991103,11960173,16121887,30146191,52347557892,23928823,37067647,38273023,167770111,323676855298,167770111,519962623,889288349955,519962623,2147483647,2449165183,2497548890884,2147483647,2449165183,4159700983,5368643551,5188320491011,2449165183,4159700983,5368643551,14017387022337,5368643551,826853767554049,1064883451903,1226745736592128,9051509338881,5368643551,18327105562112,7988541603584,3370051291650,4159700983,5368643551,5257862042369,5368643551,9191117758976,4466711434240,3261205570305,5368643551,4209016543744,2920542091520,1271310318849,2449165183,1214785930752,744546215424,432608902144,91582119170,74135293,167770111,235219795457,167770111,560464909569,2147483647,618475290112,123478801408,117677002241,167770111,147637697537,519962623,149749235200,56370757120,8802687233,16121887,8770306305,32243773,8770306048,7996455937,30146191,7717424896,7717424896,1417515012,655351,1048447,2031103,3438583,7636618755,3438583,5242807,16121887,46612552704,16910701314,10485613,16121887,43052920576,22183716353,32243773,33017623552,6964655104,2887249667,2031103,2096893,3438583,6211961602,3438583,16248823,19423059457,16248823,35357438720,6759510272,5995356930,3438583,16121887,17451648769,16121887,23989367553,32243773,37144826368,4901053440,4346368769,16121887,4127203072,1884863489,3438583,2365744896,1595502336,0,0,972958723,2031103,2096893,2991103,1202412802,2096893,2991103,1442662145,2991103,1292156416,1005010432,1140709633,2991103,957152768,813579776,812441089,2991103,765722368] [root47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done47 : ¬Viable cfg root47 :=
  close_chunk cfg root47 st47 [root45,root46] (by decide +kernel)
    (closed_cons done45 (closed_cons done46 (closed_nil _)))
private def root48 : St := ⟨23928577,[73,3967,262111,524287,23928577],1,⟨98990687687676663805216931833378601976070353715200,49574537790043299165254311481816434743237741341733⟩⟩
private def st48 : List Step := FivePack.expand cfg 40 [119883279109,37067647,38273023,47857153,167771839,382730239,2245101549058,2147483647,7657144639,4398046509057,7657144639,4533029626112,1960229027584,1542806294787,519962623,765460459,2147483647,28653813599490,10399252459,21474836479,199944871388419,196022902783,274842779713,549686607871,313636644452610,274842779713,549686607871,470530838868480,404569343392768,215476739294720,219874643148288,51883204933121,196022902783,50181863112448,3657110770689,2147483647,12033995245825,24494734687,14500882934528,2473901161217,7657144639,2082743341568,497714744837,167771839,382730239,519962623,1224734431,1530728239,2035670557442,2147483647,2449165183,3676492003329,2449165183,6504982725888,2390385218560,569502595330,519962623,2147483647,948411824129,2147483647,1374389533953,4159700983,1464214745856,721554505216,598996941571,1224734431,1530728239,2147483647,568276775937,2147483647,721554505216,514324688128,721554505217,2449165183,626986286848,450702270464,391866429184,123480073216,97978941184] [root48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done48 : ¬Viable cfg root48 :=
  close_chunk cfg root48 st48 [] (by decide +kernel)
    (closed_nil _)
private def root49 : St := ⟨524287,[73,127,3967,94207,262111,524287],1,⟨4136923125464315673301477916212931749478400,2071771246156564143586737793969797482869029⟩⟩
private def st49 : List Step := FivePack.expand cfg 69 [55123698441,16121887,16777183,20968879,23928577,37067647,38273023,55016887,73556113,167771839,456319000837,167771839,382730239,482339839,1224734431,1530728239,1352476391683,2147483647,2449165183,3521080831,2095944039426,2449165183,3521080831,2390385218561,8254406143,2509339467264,2253491731713,8254406143,2113127972608,1332345859328,1126745865728,569502595329,2147483647,618475290112,555655494402,1224734431,2147483647,470298021376,549755813632,391915017728,391866429184,395863633927,303792127,382730239,482339839,519962623,665845759,1530728239,1531428991,520092121090,482339839,519962623,555655494402,519962623,2147483647,890176010241,2147483647,1271310318849,4159700983,1264549098496,652835028480,598996941569,2147483647,755914243584,483771021826,519962623,1531428991,598996941570,1531428991,2147483647,563565868545,2147483647,584115551744,652835028480,392045821696,424459058177,519962623,598996941569,2147483647,584115551744,482525314051,665845759,1530728239,1531428991,522023074816,391866429184,416548685312,394180689152,391866429184,392045821696,151648292612,55016887,73556113,303792127,519962623,650056300034,519962623,2147483647,1256229697027,2147483647,4159700983,4261412863,1889785609218,4159700983,4261412863,2129766903297,4261412863,2522756414720,2113660780032,1264549098497,4261412863,1295469510144,1227286904320,824633720320,278759338496,140959546881,519962623,141429833216,149749235200,0,75914541058,74135293,167771839,110313315841,167771839,115427024896,69793084928,92467623425,167771839,83214832128,63379453697,167771839,53686988288,47075912193,167771839,42949590784,45633939968] [root49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done49 : ¬Viable cfg root49 :=
  close_chunk cfg root49 st49 [root48] (by decide +kernel)
    (closed_cons done48 (closed_nil _))
private def root50 : St := ⟨262111,[73,127,3967,94207,262111],1,⟨7890554667404776903727489311624396800,3951597590931234502451401224844021467⟩⟩
private def st50 : List Step := FivePack.expand cfg 43 [1585997318,524221,524287,741679,1310719,2031103,5077759,44985324038,16121887,23928577,37067647,38273023,55016887,73556113,408113137922,382730239,482339839,526636808704,447611370496,95126939907,37067647,38273023,47857153,2307816243970,2147483647,7657144639,5703716566274,7657144639,21474836479,6003201396736,5497558138624,1960229027584,1481710998530,765460459,2147483647,4476269453825,2147483647,129828264557826,196022902783,274842779647,172500154448897,274842779647,228669192666112,162706925550848,2473901161217,7657144639,1960229027584,446401346050,382730239,519962623,569502595330,519962623,2147483647,831940196609,2147483647,1271310318849,4159700983,1331104314368,618475290112,598996941569,2147483647,618475290112,63459811329,74135293,93707010048,74096572416,51055671040,37660729856,0,3459396097,2031103,15921824513,16248823,27817984768,2537551873,2031103,4419680002,10485751,16248823,4865388289,16248823,5199623168,4419679744,2079849472,1299906304] [root50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done50 : ¬Viable cfg root50 :=
  close_chunk cfg root50 st50 [root49] (by decide +kernel)
    (closed_cons done49 (closed_nil _))
private def root51 : St := ⟨1048573,[73,127,3967,8191,94207,1048573],1,⟨16549681164390105538153247102441165212876800,8288104623217365672303628649069640175362447⟩⟩
private def st51 : List Step := FivePack.expand cfg 7 [1325395972,1310719,2031103,2621119,5077759,1656748545,2031103,2339830528,1494891521,2621119,1551702272,1216199168,1299906304] [root51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done51 : ¬Viable cfg root51 :=
  close_chunk cfg root51 st51 [] (by decide +kernel)
    (closed_nil _)
private def root52 : St := ⟨1310719,[73,127,3967,8191,94207,524287,1310719],0,⟨20687140913077569280726228231971881877504000,10360152515503300501382488238091110205022341⟩⟩
private def st52 : List Step := FivePack.expand cfg 2 [1153432577,2031103,1397398528] [root52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done52 : ¬Viable cfg root52 :=
  close_chunk cfg root52 st52 [] (by decide +kernel)
    (closed_nil _)
private def root53 : St := ⟨2031103,[73,127,8191,94207,524287,2031103],1,⟨32056987500851061459625370076653302893772800,16054193808662497574430122709636137273322117⟩⟩
private def st53 : List Step := FivePack.expand cfg 2 [1104919809,2621119,964571648] [root53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done53 : ¬Viable cfg root53 :=
  close_chunk cfg root53 st53 [] (by decide +kernel)
    (closed_nil _)
private def root54 : St := ⟨2621119,[73,127,3967,94207,524287,2621119],0,⟨41369231254643156733014779162129317494784000,20717783599141765326422494972711262055007941⟩⟩
private def st54 : List Step := FivePack.expand cfg 1 [838757888] [root54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done54 : ¬Viable cfg root54 :=
  close_chunk cfg root54 st54 [] (by decide +kernel)
    (closed_nil _)
private def root55 : St := ⟨524287,[73,127,3967,8191,94207,524287],1,⟨15783035974943213867741568170144563200,7904175124876728346337001476358479739⟩⟩
private def st55 : List Step := FivePack.expand cfg 100 [956299270,741679,1048447,1048573,1310719,2031103,2621119,1020550148,1048447,1048573,1483357,2031103,1677515012,1048573,1483357,2031103,2096893,4220136706,2031103,2096893,19384064257,16248823,35357438720,17420159232,2871779075,2031103,2096893,2966713,6376182019,2966713,16248823,16777183,33418601986,16248823,16777183,161483036160,145733207040,7019491329,16777183,9126787328,6979308032,6148183042,2966713,16777183,27980290561,16777183,75199912192,6710873088,4746740737,16777183,4563393536,2567313921,2096893,4294436865,16248823,4419679745,16777183,4294958848,2415620608,1677716738,1483357,2031103,2871779074,2031103,2966713,6374428930,2966713,16248823,33370477825,16248823,160457585920,7019491328,4746740736,2567313920,1376555266,2031103,2966713,1884863489,2966713,2610707200,1756293888,1299905792,1325236741,1048573,1310719,2031103,2096893,5077759,1912596996,1310719,2031103,2096893,5077759,3166696963,2031103,2096893,10485751,5394609411,2096893,10485751,16248823,14730600453,10485751,16248823,23928577,38273023,55016887,25333574148,16248823,23928577,38273023,55016887,43156873731,23928577,38273023,55016887,69297158914,38273023,47857153,163519804160,127108598272,61236836608,45774049792,30245721090,38273023,47857153,39191575553,47857153,55131440128,37520007680,30006049792,22887024896,20538512131,23928577,38273023,55016887,22205719298,38273023,47857153,28168944641,47857153,32925721088,26034290944,24494734592,17605403648,15314289154,38273023,47857153,17146314241,47857153,19142861056,16080003328,16533945856,14084323072,6207564290,16248823,23928577,6239547905,23928577,6125715712,6125715712,5199623168,5066093314,10485751,16121887,5704248321,16121887,4901053440,4385153024,3019896064,2567313921,2096893,3589880577,10403839,3162766848,2415620609,5077759,2356080128,1624882688,1656748546,2031103,2096893,2339830529,2096893,3120176641,10485751,3187667968,2147218432,1494891521,2096893,1845265664,1543313153,5077759,1299906304,1299906304,0,0,0,0] [root55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done55 : ¬Viable cfg root55 :=
  close_chunk cfg root55 st55 [root51,root52,root53,root54] (by decide +kernel)
    (closed_cons done51 (closed_cons done52 (closed_cons done53 (closed_cons done54 (closed_nil _)))))
private def root56 : St := ⟨94207,[73,127,3967,8191,94207],1,⟨30103752088438441977961670246400,15076046373220637449215794929797⟩⟩
private def st56 : List Step := FivePack.expand cfg 27 [541389574,262111,524287,741679,1048447,1310719,2031103,0,0,474674434,1048447,1483357,620680451,1483357,2031103,2096893,735745026,2031103,2096893,844938754,2096893,2966713,1140709633,2966713,1329087232,901880576,838756865,2966713,901880576,617455105,2096893,671005696,637455360,498407680,671005955,1310719,2031103,2096893,775945474,2031103,2096893,844938753,2096893,972958208,838756864,682450433,2096893,738106112,671005696,608173569,2031103,649952768,552459776] [root56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done56 : ¬Viable cfg root56 :=
  close_chunk cfg root56 st56 [root50,root55] (by decide +kernel)
    (closed_cons done50 (closed_cons done55 (closed_nil _)))
private def root57 : St := ⟨2991103,[73,8191,126943,131071,2991103],1,⟨15903271143000331270986023436464724482457600,7964362696799031171410868078260408016157989⟩⟩
private def st57 : List Step := FivePack.expand cfg 32 [5455771650,4194271,16248703,10133358596,16248703,23928823,33554167,38273023,11959045124,23928823,33554167,38273023,41937919,14165862915,33554167,38273023,41937919,16106000130,38273023,41937919,18371051009,41937919,16104160768,13420133888,15309209089,41937919,12749127168,12078120448,12884800002,38273023,41937919,13472103937,41937919,10736107264,10736107264,12247367169,41937919,10736107264,10736107264,10720112643,33554167,38273023,40621759,11274199811,38273023,40621759,41937919,12247367170,40621759,41937919,10399170304,10736107264,10399170304,10736107264,11022630402,40621759,41937919,10399170304,10736107264,10399170304,9663599872,9797893888,5979522560] [root57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done57 : ¬Viable cfg root57 :=
  close_chunk cfg root57 st57 [] (by decide +kernel)
    (closed_nil _)
private def root58 : St := ⟨131071,[23,73,127,8191,126943,131071],1,⟨5316856633203102022191813937751654400,2662684199373619421133564467108089563⟩⟩
private def st58 : List Step := FivePack.expand cfg 82 [4016012550,1310719,2621119,2991103,4194271,10403839,12058531,26306808582,10485751,12058531,16248703,33292033,38273023,67108351,91618891525,33292033,38273023,67108351,259979263,303792127,280161961218,259979263,747440383,445084497920,251139968512,241614229763,67108351,259979263,747440383,3417609009668,2147483647,4159668223,4261412863,8254341631,7249904792068,4159668223,4261412863,8254341631,23731232191,12046399173633,4261412863,36003903585283,61740101887,85899272191,98783492671,36550140316928,38482873941505,98783492671,34771789420032,33191253537280,12341051651072,7660029033472,6075195440896,4791937792769,4261412863,6340982339840,4363686771712,3169667186176,328613788160,215262830080,137437902851,259979263,303792127,536866807,166386728194,303792127,536866807,165262916865,536866807,171797378048,171797378048,131238198784,137437902592,95672368641,303792127,77770784512,77770784512,57513778945,38273023,120024199937,259979263,133109382656,50955932419,33292033,38273023,67108351,72443463681,38273023,170969204736,74096572417,67108351,107373361408,62276549632,29296988929,38273023,39191575552,33680260097,67108351,39728143616,28990807552,6332623364,2991103,4194271,12058531,16248703,14391488003,16248703,23928823,38273023,22358215171,23928823,38273023,67108351,32926060290,38273023,67108351,48377100801,67108351,65497750528,39728143616,28168944641,67108351,31138274816,22548405760,18760196866,38273023,67108351,22657629441,67108351,24695873024,19327204864,15921577472,11139983619,16248703,33554167,38273023,14298858498,33554167,38273023,16642866689,38273023,18983419392,15921577472,11811066625,38273023,12247367168,11634998784,5981031169,16248703,6759460352,6499481088,0,5771316738,10403839,16248703,5659688193,16248703,5979522560,5719543296,3662151169,12058531,3086983936,3665793280] [root58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done58 : ¬Viable cfg root58 :=
  close_chunk cfg root58 st58 [root57] (by decide +kernel)
    (closed_cons done57 (closed_nil _))
private def root59 : St := ⟨524221,[23,73,127,126943,524221],1,⟨5573745963964949396225704875988502760652800,2791339814193803789050027135531465465868943⟩⟩
private def st59 : List Step := FivePack.expand cfg 46 [1140704774,524287,741679,942079,1074559,1310719,2991103,4019082755,1310719,2991103,10403839,26439078149,10485751,16248703,16777183,38273023,48228331,93140719620,38273023,48228331,259979263,303792127,252493872130,259979263,747440383,357731465728,227221876224,163367843586,259979263,303792127,203823741953,303792127,209008983040,165262916864,95672368641,303792127,82631458304,77770784512,50955932419,16777183,38273023,48228331,246877245697,303792127,281919093760,78383151105,48228331,116519647488,60960610048,48586721794,38273023,48228331,74096572418,48228331,259979263,104944848129,259979263,120630377984,74874027520,55559037184,33680260097,48228331,35496051456,28551171840,5455771650,16248703,16777183,5979522561,16777183,6442438145,23928823,6508639744,5905568256,3662151168,1435890433,1483357,2705643009,2966713,4746740737,16248703,4939605504,1507326208,1100348417,2149117,1478592257,4298233,1650521344,1509948161,2991103,1531444736,1005010432] [root59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done59 : ¬Viable cfg root59 :=
  close_chunk cfg root59 st59 [] (by decide +kernel)
    (closed_nil _)
private def root60 : St := ⟨262111,[23,73,127,126943,262111],1,⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683⟩⟩
private def st60 : List Step := FivePack.expand cfg 90 [696166663,429823,524221,524287,741679,942079,1074559,1310719,1141609732,524221,524287,1310719,3438583,5527329796,3438583,8596459,10403839,16248703,14000782339,10403839,16248703,40621759,23251517442,16248703,83230711,67911053825,83230711,114525458176,22638753280,20538360320,11049118208,5914363649,16248703,6499481088,5659688193,16248703,5979522560,5979522560,6522986502,3438583,8596459,10403839,16248703,16777183,20968879,16510146053,10403839,16248703,16777183,20968879,40621759,28307889411,16248703,16777183,83230711,82274827009,83230711,133169137408,77613929474,83230711,259979263,123847297793,259979263,153907723520,83193363968,30628901376,24178069762,16777183,20968879,48586721793,20968879,137212630528,33550206208,24964448002,20968879,40621759,33550206208,25997925632,18452613376,14948807168,7152253698,16248703,16777183,8839294209,16777183,10737396992,8589917696,7157840898,16248703,16777183,8059356673,16777183,9932092160,7784612864,7279418882,16777183,20968879,8589917697,20968879,7381045248,6039036928,7247742977,20968879,6039036928,5368033024,1656748545,3438583,2035640832,1155363584,0,1392506118,741679,942079,1048573,1074559,1310719,2991103,1791896322,1048573,1483357,5255971585,16248703,5459564032,3583790337,2966713,5743556354,16248703,16777183,6499481089,16777183,7516177920,6442438144,1823864833,1048573,3958895616,2030037251,1074559,1310719,2991103,2877547521,2149117,5802926850,4298233,16248703,11802023425,16248703,15858734080,6239501824,3481269506,2991103,10485751,4115757569,10485751,4697616385,16248703,4679626240,3523212032,2057878528,1478593025,2149117,1891222785,4298233,2200695296,1803549185,2991103,1914305792,1244298752,617076737,1483357,806946049,2966713,806945792,738589696,550174209,2149117,550173952,838860033,2991103,765722368] [root60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done60 : ¬Viable cfg root60 :=
  close_chunk cfg root60 st60 [root59] (by decide +kernel)
    (closed_cons done59 (closed_nil _))
private def root61 : St := ⟨429823,[127,8191,126943,429823],1,⟨17435551342085953701679796096650444800,8731778277630957423456692021467757019⟩⟩
private def st61 : List Step := FivePack.expand cfg 32 [419507203,524287,1048447,1310719,721418756,1048447,1048573,1310719,2621119,922633220,1048573,1310719,2096893,3438583,1325395971,1310719,2096893,3438583,1950349570,2096893,3438583,2885324546,3438583,10485751,3961247489,10485751,3858756096,2684352256,2365744896,1643963905,3438583,2035640832,1430450432,1216347138,2096893,3438583,1543313153,3438583,1705537024,1320415744,1073609217,3438583,1155363584,935294464,922744067,1310719,2621119,3438583,1216347137,3438583,1320415744,796819968,935294464,901774337,3438583,880277248,671006464,486479361,1310719,566230529,2096893,570354688,440401408] [root61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done61 : ¬Viable cfg root61 :=
  close_chunk cfg root61 st61 [] (by decide +kernel)
    (closed_nil _)
private def root62 : St := ⟨524287,[23,73,127,8191,126943,524287],1,⟨21267426532812408088767255751006617600,10650797741964254529589711788013358811⟩⟩
private def st62 : List Step := FivePack.expand cfg 52 [545258246,741679,942079,1048447,1048573,1074559,1310719,510274819,1048447,1048573,1483357,620680451,1048573,1483357,2096893,771749634,1483357,2096893,1020549378,2096893,2966713,1241360385,2966713,1376554496,1044282880,872307200,712011265,2096893,771656449,2966713,806945792,637455360,620754945,1483357,712011264,522141440,557710594,1048447,1048573,671005954,1048573,2096893,872412673,2096893,972958208,704555776,671086592,671005956,1048573,1074559,1310719,2096893,771749636,1074559,1310719,2096893,2991103,687717634,2096893,2149117,738106113,2149117,825260800,722103040,964688898,2096893,2991103,1040058881,2991103,909295104,813579776,838756865,2991103,765722368,765722368,550174210,2096893,2149117,570354689,2149117,550173952,550173952,775945474,2096893,2991103,805206785,2991103,765722368,765722368,671005696,671086595,1074559,1310719,2621119,550174209,2149117,550173952,775945473,2991103,765722368,671006464,447016448,608173568] [root62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done62 : ¬Viable cfg root62 :=
  close_chunk cfg root62 st62 [] (by decide +kernel)
    (closed_nil _)
private def root63 : St := ⟨1048447,[23,73,127,126943,1048447],1,⟨42529660822818953773215964808714649600,21299015501374622618498540980431027291⟩⟩
private def st63 : List Step := FivePack.expand cfg 3 [402603522,1074559,1310719,275087104,419429888] [root63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done63 : ¬Viable cfg root63 :=
  close_chunk cfg root63 st63 [] (by decide +kernel)
    (closed_nil _)
private def root64 : St := ⟨1074559,[127,8191,126943,1074559],0,⟨43588878355214884254199490241626112000,21829476166312281981169457013459892827⟩⟩
private def st64 : List Step := FivePack.expand cfg 1 [275087104] [root64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done64 : ¬Viable cfg root64 :=
  close_chunk cfg root64 st64 [] (by decide +kernel)
    (closed_nil _)
private def root65 : St := ⟨1310719,[23,73,127,8191,126943,1310719],0,⟨53168566332031020221918139377516544000,26627024827145524746502006429823897307⟩⟩
private def st65 : List Step := FivePack.expand cfg 1 [377486848] [root65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done65 : ¬Viable cfg root65 :=
  close_chunk cfg root65 st65 [] (by decide +kernel)
    (closed_nil _)
private def root66 : St := ⟨126943,[23,73,127,8191,126943],1,⟨40564396920800033738646041395200,20314823258948351817973193666853⟩⟩
private def st66 : List Step := FivePack.expand cfg 103 [367626764,131071,149503,163819,235519,262111,429823,524287,741679,942079,1048447,1074559,1310719,0,1703409158,942079,1048447,1310719,2621119,2990059,2991103,3407177728,3534632454,1310719,2096893,2990059,2991103,10403839,11960239,25233196802,10485751,16248703,116763247362,151895047,259979263,126376678913,259979263,153907723520,128949714432,50955932417,151895047,43745773312,7642726661,2990059,2991103,10403839,11960239,16248703,35001243138,16248703,23920471,201957636610,275085427,532610821,215666974465,532610821,170435462656,161913689344,77939262721,259979263,83193363968,34947483139,16248703,23928823,40621759,200326875650,239288239,324974059,222059485696,207983397632,77640067074,40621759,259979263,251882034432,83193363968,41596681216,8655993857,16248703,10399169792,8228644097,16248703,10399169792,8839294209,29911039,7657225984,4784094210,2991103,16248703,9960896771,16248703,23920471,23928823,13518920706,23920471,23928823,18753648897,23928823,30246032128,18760196864,11481826049,23928823,15314446592,11485835008,4939605504,4785764610,11960239,16248703,4018640128,4939605504,2996305408,3061821184,2852124418,2991103,10485751,3780753921,10485751,3858756096,3019896064,1803329537,2991103,1914305792,1770114817,2991103,1770732800,1770732800,1095012867,429823,524287,2991103,21979238401,16248703,58089956352,6051849475,2991103,16248703,16777183,14445484548,16248703,16777183,23928823,38273023,22358215171,16777183,23928823,38273023,44560197890,23928823,38273023,138399636993,382681183,104089281536,74096572416,32926060289,38273023,48377100800,28168944640,21206359042,23928823,38273023,32926060289,38273023,48377100800,28168944640,18760196865,38273023,22657629440,15921577472,6499481089,16777183,7516177920,6442438144,909295104,625538307,262111,524287,1048447,5666551809,16248703,5979522560,1392506114,1048447,1048573,2281420546,1048573,2096893,6685606913,16248703,7539398144,3355028736,2281694720,771656705,2096893,872307200,0,0,0,272937729,1048447,268402432,331611649,1048447,352278016,0,0,0] [root66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done66 : ¬Viable cfg root66 :=
  close_chunk cfg root66 st66 [root58,root60,root61,root62,root63,root64,root65] (by decide +kernel)
    (closed_cons done58 (closed_cons done60 (closed_cons done61 (closed_cons done62 (closed_cons done63 (closed_cons done64 (closed_cons done65 (closed_nil _))))))))
private def root67 : St := ⟨14598559,[127,8191,131071,149503,524287,14598559],0,⟨47926478593272370924598313279399753958306086912000,24001583197881435179249515051334185986018421698459⟩⟩
private def st67 : List Step := FivePack.expand cfg 8 [28262810115,16777183,33292033,67108351,58449426435,33292033,67108351,151895047,122628713216,84824955393,151895047,82630905344,53467056384,32493024000,31138274816] [root67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done67 : ¬Viable cfg root67 :=
  close_chunk cfg root67 st67 [] (by decide +kernel)
    (closed_nil _)
private def root68 : St := ⟨16121887,[23,8191,131071,149503,524287,16121887],1,⟨52927502446483400934121615534641467414824982937600,26506096398784505878812109226835946322070046402587⟩⟩
private def st68 : List Step := FivePack.expand cfg 61 [31211973127,16777183,30146329,32243773,41937919,60293119,67108351,120586009,60666293510,30146329,32243773,41937919,60293119,67108351,167751679,98537822976,132454374917,41937919,60293119,67108351,167751679,241172479,595389322242,880273663,2147483647,647881415681,2147483647,824633720320,721554505216,269513581312,271346052869,167751679,241172479,536866807,671006719,880273663,445548459266,536866807,880273663,558341479170,880273663,2147483647,563375144193,2147483647,618475290112,584115551744,408446979584,358864648450,482344957,536866807,447616120065,536866807,558341479169,2147483647,618475290112,446673183232,317825149442,671006719,880273663,311347117569,880273663,239434436096,281687571968,257666579969,880273663,225350057728,239434436096,139569396736,131197828353,482344957,131197828096,91256911617,67108351,162133775873,536866807,154617640192,76210502145,67108351,114889496576,84824955394,167751679,241172479,80520805888,73316433408,56364563968,30869840897,32243773,47978734080,44367431430,41937919,60293119,67108351,120586009,167751679,167771839,48312482561,67108351,65497750528,44375735297,67108351,55834147840,49391746051,120586009,167751679,167771839,36658146560,42944429824,42949590784,30870018304,42944429824,42949590784,32879328257,67108351,39728143616,29905387009,67108351,36506942720,36506942721,120586009,30870018304,30870018304] [root68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done68 : ¬Viable cfg root68 :=
  close_chunk cfg root68 st68 [] (by decide +kernel)
    (closed_nil _)
private def root69 : St := ⟨16777183,[23,127,3967,8191,131071,149503,16777183],1,⟨55078812556265256923849751480840102154817293516800,27583472697584881515011647154865629713416680523483⟩⟩
private def st69 : List Step := FivePack.expand cfg 19 [34359670791,29911039,30146329,33292033,41937919,46350427,60293119,67108351,37807553025,67108351,42949344512,38104959744,42081129474,41937919,60293119,48312482560,41481665536,36905368578,46350427,67108351,34113914113,67108351,42949344512,46170545153,151895047,38885132032,31889093633,67108351,36506942720,35693526273,67108351,42949344513,151895047,38885132032,39728143617,151895047,38885132032] [root69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done69 : ¬Viable cfg root69 :=
  close_chunk cfg root69 st69 [] (by decide +kernel)
    (closed_nil _)
private def root70 : St := ⟨33292033,[23,3967,8191,149503,524287,33292033],1,⟨109296393262588635049096519248503147459171372236800,54735642050432119367050937720840420885010831123333⟩⟩
private def st70 : List Step := FivePack.expand cfg 3 [24502936066,41937919,60293119,24827247872,22187867648] [root70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done70 : ¬Viable cfg root70 :=
  close_chunk cfg root70 st70 [] (by decide +kernel)
    (closed_nil _)
private def root71 : St := ⟨41937919,[23,127,3967,131071,149503,524287,41937919],0,⟨137680485275696317311168368280597848659259817984000,68950397914240206869124318572273738374628324733819⟩⟩
private def st71 : List Step := FivePack.expand cfg 4 [24827247874,46350427,67108351,17798563841,67108351,17179737856,24695873024] [root71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done71 : ¬Viable cfg root71 :=
  close_chunk cfg root71 st71 [] (by decide +kernel)
    (closed_nil _)
private def root72 : St := ⟨60293119,[127,3967,8191,131071,149503,524287,60293119],0,⟨197939860164399930735724417637934350605718913024000,99128298343573904736301530971815998032623701809019⟩⟩
private def st72 : List Step := FivePack.expand cfg 2 [21223177729,67108351,22548405760] [root72]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done72 : ¬Viable cfg root72 :=
  close_chunk cfg root72 st72 [] (by decide +kernel)
    (closed_nil _)
private def root73 : St := ⟨67108351,[23,127,3967,8191,149503,524287,67108351],1,⟨220313989568682602933611881319817368106676151910400,110333264385829437576189839876984952518190688259451⟩⟩
private def st73 : List Step := FivePack.expand cfg 1 [24695873024] [root73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done73 : ¬Viable cfg root73 :=
  close_chunk cfg root73 st73 [] (by decide +kernel)
    (closed_nil _)
private def root74 : St := ⟨524287,[23,127,3967,8191,131071,149503,524287],1,⟨3282959318814483820636988393334668210995200,1644106325691558679130557683901142981716101⟩⟩
private def st74 : List Step := FivePack.expand cfg 103 [23239704590,10076179,10403839,11960239,12058531,14598559,16121887,16777183,29911039,30146329,33292033,41937919,46350427,60293119,67108351,38005704450,16777183,67108351,147364614657,67108351,451554779906,536866807,880273663,558341479170,880273663,2147483647,563375144193,2147483647,652835028480,618475290112,436615736832,46170545152,45025933572,12058531,16777183,67108351,83230711,1156901490178,519962623,2147483647,3982355160835,2147483647,4159700983,9796632583,11236359231490,4159700983,9796632583,44416859361536,14577389283328,5723748552449,9796632583,5799606488832,3605160790272,1683627179008,148109642499,67108351,83230711,519962623,367898972163,519962623,536866807,880273663,457567108098,536866807,880273663,558341479170,880273663,2147483647,563375144193,2147483647,584115551744,584115551744,436615736832,446673183233,880273663,422531358208,323940707840,280986880003,519962623,880273663,1039917313,332776078593,880273663,295771950592,239434436096,266218832128,149749235200,52612946945,83230711,65252877056,53267654912,37507309318,12058531,16121887,16777183,33292033,46350427,67108351,221832581121,519962623,249582059008,93466102786,32243773,67108351,614142690050,2147205121,2147483647,584039792897,2147483647,652835028480,755914243584,162133775873,536866807,154617640192,100044721923,33292033,46350427,67108351,425134407169,519962623,598996941569,2147483647,549755813632,170674334977,67108351,1285132940802,536866807,2147483647,13016235064834,6123642367,24494569471,65175742061056,16852263795713,48989138941,17244176907008,1992864824321,6123642367,2057543835136,162133775874,519962623,536866807,166388039169,536866807,171797378048,163207508992,45809837312,34113914113,67108351,42949344512,46170545152,37815553027,16121887,16777183,41937919,91735203844,32243773,41937919,167751679,167771839,583292528642,671006719,2147483647,622694235138,1342013437,2147483647,730055309569,2147483647,996432412160,790273981952,652835028480,223511901440,85888859648,85899181568,98306429443,41937919,151895047,167751679,219512691970,151895047,519962623,330523622145,519962623,432608902144,249582059008,97212829953,167751679,107361074432,99308993792,42944429057,151895047,38885132032,0,0,0,22014524417,67108351,22548405760,22187697920,0,0,19281777409,67108351,19327204864,0,0] [root74]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done74 : ¬Viable cfg root74 :=
  close_chunk cfg root74 st74 [root67,root68,root69,root70,root71,root72,root73] (by decide +kernel)
    (closed_cons done67 (closed_cons done68 (closed_cons done69 (closed_cons done70 (closed_cons done71 (closed_cons done72 (closed_cons done73 (closed_nil _))))))))
private def root75 : St := ⟨4194271,[23,127,149503,1048447,2031103,4194271],1,⟨55928250171140103038250746775047700426529676228925849600,28008879016794995021202497002983410335709926845864646053⟩⟩
private def st75 : List Step := FivePack.expand cfg 14 [9126733573,10403839,11960239,16248823,29911039,33554167,10154146818,16248823,33554167,12739076865,33554167,13958533376,10737333248,9950918658,16248823,33554167,11959133441,33554167,12884800000,10200466432,11179190018,29911039,33554167,7657225984,11274199808,7657225984,9126733312] [root75]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done75 : ¬Viable cfg root75 :=
  close_chunk cfg root75 st75 [] (by decide +kernel)
    (closed_nil _)
private def root76 : St := ⟨2031103,[23,127,131071,149503,1048447,2031103],1,⟨13334435671110529559897580980691691055451262156800,6677889677799788096954750182566508061999314504443⟩⟩
private def st76 : List Step := FivePack.expand cfg 96 [5882074120,2096893,2990059,2991103,4194271,10403839,11960239,12058531,16248823,21772897801,10403839,11960239,12058531,16248823,29911039,30146329,33292033,60293119,67108351,44825846019,16248823,67108351,83230711,429621187073,880273663,394362600960,59055348737,83230711,73243025408,57262728960,38027038723,16248823,33292033,67108351,161340329474,67108351,532610821,560477331459,532610821,536866807,2147483647,673220077570,536866807,2147483647,1168222171905,2147483647,1786706394114,5979566863,6123642367,1530769116928,1763609001472,824633720320,738728726273,2147483647,962072673792,618475290112,136348370176,53267252736,46170545152,37815553025,16248823,156251151362,151895047,532610821,191995339264,136348370176,35357438725,29911039,30146329,33292033,60293119,67108351,37807553025,67108351,49391746048,38104959744,42081129473,60293119,47269805056,35693526273,67108351,42949344513,151895047,38885132032,42949344513,151895047,38885132032,20578794497,67108351,20400938496,20740674048,22904918529,60293119,20258487808,20258487809,67108351,20400938496,23622139392,10164243205,4194271,12058531,16248823,23920471,33292033,44728429315,16248823,23920471,33554167,421981906178,275085427,1530910207,563374954497,2147483647,652835028480,416407576064,119264586496,81066867201,275085427,70421869312,11769126146,16248823,23920471,15858851073,23920471,22198196992,14160918528,12739076866,23920471,33292033,15309101313,33292033,14382158080,11186123008,11481826049,33292033,9588105472,8522760448,10160401668,4194271,11960239,16248823,23928823,44654081027,16248823,23928823,33554167,416310741507,239288239,1299905839,1342012159,578120385281,2147483647,721554505216,332775894784,343555112704,118713839360,81066867201,239288239,68915012608,11673193218,16248823,23928823,15858851073,23928823,22205947649,67108351,22548405760,14165862912,12739076865,23928823,15314446592,11485835008,0,5659688194,12058531,16248823,5402221825,16248823,5979566592,6239547904,5549550850,12058531,16248823,5016348673,16248823,5719585536,5979566592,5402221825,16248823,5979566592,5979566592] [root76]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done76 : ¬Viable cfg root76 :=
  close_chunk cfg root76 st76 [root75] (by decide +kernel)
    (closed_cons done75 (closed_nil _))
private def root77 : St := ⟨2096893,[23,127,3967,131071,149503,2096893],1,⟨13766354727349088363260511609906003249478814924800,6894194986739043299127487367490685006939543976433⟩⟩
private def st77 : List Step := FivePack.expand cfg 95 [5569347594,2990059,2991103,4194271,5077759,10076179,10403839,11960239,12058531,14598559,16121887,9679615237,4194271,12058531,16121887,23920471,33292033,36652953348,16121887,23920471,33554167,46350427,123067567105,275085427,101231436800,75014596866,33554167,46350427,241980944131,519962623,532610821,741606847,282859666690,532610821,1073733343,289740286465,1073733343,292055469056,292055469056,221566101248,189851352832,100858529024,57444733697,46350427,63778187264,34113914112,11190316546,16121887,23920471,11865708546,23920471,32243773,15309101313,32243773,20636014592,13413409280,13012736000,10318007554,23920471,32243773,11864553473,32243773,13413409280,10318007296,10716370945,33292033,9055432960,8522760448,9676128004,4194271,5077759,11960239,23928823,36603015683,11960239,23928823,33554167,1285805636610,519962623,2147483647,18649609901313,24494569471,25474352249601,48989138941,33704527591168,1992864824322,6123642367,6125778943,2057543835137,6125778943,2254286650880,2058261724672,75040788737,33554167,239724456194,519962623,671083339,282859666690,671083339,1073733343,246958668544,274875735808,204009334784,57444733696,20887203587,10155517,23928823,67108351,92574093825,67108351,210018571521,536866807,231926460416,32926060289,67108351,39728143616,21474672128,11099101697,23928823,13017279488,10720112640,8589867016,5077759,10076179,10403839,11960239,14598559,16121887,29911039,33554167,14705189890,10155517,33554167,26973052929,33554167,32748866816,16106000128,8383380736,9654762497,33554167,10200466432,9376827138,16121887,33554167,9544156930,32243773,33554167,9802106881,33554167,10200466432,9663599872,9663599872,7474462208,8770306306,32243773,33554167,8770306049,33554167,9126733312,9126733312,7657225984,8589866752,6986996226,10155517,12058531,8936854786,12058531,33292033,9453888000,8522760448,7138650112,4514128129,12058531,3665793280,5659688193,12058531,5209285120,5358187010,12058531,16121887,4823412225,16121887,4127203072,4385153024,5209285121,16121887,4385153024,3970807808,4901053440] [root77]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done77 : ¬Viable cfg root77 :=
  close_chunk cfg root77 st77 [] (by decide +kernel)
    (closed_nil _)
private def root78 : St := ⟨4194271,[23,127,3967,149503,1048447,4194271],1,⟨27535886971390979013507307737588868136013555302400,13789984563458866941362647292128173871886323266651⟩⟩
private def st78 : List Step := FivePack.expand cfg 7 [4093608453,5077759,10076179,10403839,11960239,14598559,4468427777,10155517,5199624704,3063158272,3662151168,3635912448,3737231104] [root78]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done78 : ¬Viable cfg root78 :=
  close_chunk cfg root78 st78 [] (by decide +kernel)
    (closed_nil _)
private def root79 : St := ⟨10076179,[23,131071,149503,1048447,10076179],0,⟨66151301962149892738554405646400186095402745856000,33128606346287209967680328245206084889662508904799⟩⟩
private def st79 : List Step := FivePack.expand cfg 1 [2579501824] [root79]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done79 : ¬Viable cfg root79 :=
  close_chunk cfg root79 st79 [] (by decide +kernel)
    (closed_nil _)
private def root80 : St := ⟨10403839,[23,3967,131071,149503,1048447,10403839],0,⟨68302428242239969916087432701702838983304675328000,34205891610416049602030823244632377909560906667259⟩⟩
private def st80 : List Step := FivePack.expand cfg 1 [2829843968] [root80]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done80 : ¬Viable cfg root80 :=
  close_chunk cfg root80 st80 [] (by decide +kernel)
    (closed_nil _)
private def root81 : St := ⟨11960239,[23,127,3967,131071,1048447,11960239],0,⟨78520376549424844844709795238701706573888094208000,39323045932243938288178386014293253378552746615659⟩⟩
private def st81 : List Step := FivePack.expand cfg 1 [3061821184] [root81]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done81 : ¬Viable cfg root81 :=
  close_chunk cfg root81 st81 [] (by decide +kernel)
    (closed_nil _)
private def root82 : St := ⟨12058531,[127,3967,149503,1048447,12058531],1,⟨79165675042749064663833509745567995891038971494400,39646211784596230009290449905166747834732485713711⟩⟩
private def st82 : List Step := FivePack.expand cfg 1 [3086983936] [root82]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done82 : ¬Viable cfg root82 :=
  close_chunk cfg root82 st82 [] (by decide +kernel)
    (closed_nil _)
private def root83 : St := ⟨1048447,[23,127,3967,131071,149503,1048447],1,⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781⟩⟩
private def st83 : List Step := FivePack.expand cfg 103 [3287929611,1310719,2031103,2096893,2990059,2991103,4194271,5077759,10076179,10403839,11960239,12058531,9710576134,2991103,4194271,10485751,12058531,16121887,33292033,88719247361,67108351,146027771650,519962623,536866807,141429833217,536866807,146027771392,146027771392,26993740036,10485751,16121887,33554167,46350427,99923659011,33554167,46350427,151895047,466148392965,151895047,519962623,741606847,880273663,1073733343,1423249612548,519962623,1073733343,2147483647,3086983363,11192280242178,4159700983,8588877823,78811332599555,61740101887,85899272191,137422045183,112613945841665,137422045183,158310196050688,118197398534657,137422045183,158310196050688,94546367085568,20750728820225,61740101887,15805466083072,2594139756546,2147483647,8588877823,4672924415745,8588877823,5496881806592,2473596812800,2095944039425,3086983363,2272019755009,8588877823,2198752722688,1333576812544,598996941571,880273663,1073733343,2147483647,563375144194,1073733343,2147483647,687189339393,2147483647,824633720320,652835028480,635650138881,2147483647,721554505216,618475290112,403434124545,1073733343,446673070592,478868872449,1073733343,532571738112,515392004608,170205912832,104503792128,46688984578,32243773,33554167,77900955393,33554167,303783049986,880273663,1073733343,267603193344,309235202560,81066867200,34896333569,46350427,31889093632,22989811712,13253989124,12058531,16121887,33292033,46350427,16592538369,16121887,20378064897,32243773,26826819072,14961111041,32243773,17540612353,67108351,17179737856,12251468032,11865709312,11190316545,16121887,11865708545,32243773,12897508864,10318007553,32243773,10833907456,8522760448,0,0,4114320899,2991103,4194271,12058531,5790775297,4194271,11642459139,23920471,23928823,33554167,14160918530,23928823,33554167,18760196865,33554167,23085266688,16642866688,14165862913,33554167,16642866688,12347933184,5771316737,16121887,4901053440,3279920384,4115757571,4194271,5077759,11960239,5771316738,5077759,11960239,7555705090,10155517,23928823,9911784450,23928823,33554167,11485835009,33554167,12884800000,10200466432,7657223168,5358187008,4468427777,10155517,5199624704,3253184768,0,3493497858,10155517,12058531,3574741761,12058531,3086983936,3086983936,0,0,0,0] [root83]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done83 : ¬Viable cfg root83 :=
  close_chunk cfg root83 st83 [root76,root77,root78,root79,root80,root81,root82] (by decide +kernel)
    (closed_cons done76 (closed_cons done77 (closed_cons done78 (closed_cons done79 (closed_cons done80 (closed_cons done81 (closed_cons done82 (closed_nil _))))))))
private def root84 : St := ⟨4194271,[23,127,3967,8191,149503,4194271],1,⟨26263474174580884329511151471116229070028800,13152772208284125894167895269983293263165733⟩⟩
private def st84 : List Step := FivePack.expand cfg 2 [1946141697,5077759,1706126848] [root84]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done84 : ¬Viable cfg root84 :=
  close_chunk cfg root84 st84 [] (by decide +kernel)
    (closed_nil _)
private def root85 : St := ⟨149503,[23,127,3967,8191,131071,149503],1,⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523⟩⟩
private def st85 : List Step := FivePack.expand cfg 99 [1730877963,524287,912409,942079,1048447,1310719,2031103,2621119,2990059,2991103,4194271,5077759,0,2674427138,1048447,4194271,67551705348,29197087,33292033,67108351,151895047,571424422146,934306783,2147483647,642803066369,2147483647,858993458688,652835028480,260322038016,114889496577,151895047,126376678912,63188339456,3489633280,3051688451,1048447,2031103,4194271,42472735748,16121887,33292033,67108351,151895047,245254956288,60724668160,55834147841,151895047,46176093952,38885132032,5882074114,4194271,16248823,11139983618,16248823,33554167,13519020545,33554167,15032266752,11274199808,6239547904,4093608448,0,2852124420,2031103,2991103,4194271,10485751,4419680005,2991103,4194271,10485751,12058531,16248823,6508640004,4194271,10485751,16248823,23928823,12146608644,10485751,16248823,23928823,33554167,19126009603,16248823,23928823,33554167,31457721090,23928823,33554167,52069118721,33554167,97172867328,42412466944,27566003969,33554167,34359467008,23085266688,15858851074,23928823,33554167,19908780545,33554167,24695866624,18253466624,14165862913,33554167,16642866688,12884800000,7717512450,16248823,23928823,9619302913,23928823,9954390272,8040084224,7019491329,23928823,7274361856,6508639744,6241074946,10485751,16248823,7214196481,16248823,8319397376,6759510272,4865388290,12058531,16248823,4437539073,16248823,4419679744,4939641856,3858729728,4419679744,3110746882,4194271,10485751,4093608449,10485751,4697616384,3355440128,3489633281,10485751,3523212032,2852124160,2339830532,2621119,2990059,2991103,4194271,2558212098,2991103,4194271,2919316481,4194271,4093608448,3288308224,2487728898,2991103,4194271,2775743489,4194271,3892283392,3086983168,2488597505,4194271,3086983169,11960239,3061821184,2684333313,10403839,2663382784,1803329538,2991103,4194271,1914305793,4194271,2281683200,2147466752,1770114818,2991103,4194271,1914305793,4194271,2281683200,2013250048,1770732802,4194271,5077759,2013250049,5077759,1787371008,1543638528,0,1543638528] [root85]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done85 : ¬Viable cfg root85 :=
  close_chunk cfg root85 st85 [root74,root83,root84] (by decide +kernel)
    (closed_cons done74 (closed_cons done83 (closed_cons done84 (closed_nil _))))
private def root86 : St := ⟨2991103,[73,3967,131071,163819,524287,2991103],0,⟨10759971572407666493630212000953186963123339264000,5388596091120977616834695668604928138060056586519⟩⟩
private def st86 : List Step := FivePack.expand cfg 35 [7226504707,4194271,16777183,23928823,16203373317,16777183,23928823,33554167,37067647,38273023,24964448004,23928823,33554167,37067647,38273023,35606088451,33554167,37067647,38273023,53686667010,37067647,38273023,75914541057,74135293,126919621376,92467623424,42701929217,74135293,51005081344,48377100800,31138266882,37067647,38273023,34398776321,74135293,43888093184,44090522368,25502540801,74135293,26095622912,30006049792,21057363971,33554167,37067647,38273023,26306466562,37067647,38273023,27281787905,74135293,30840281600,33680260096,21944046849,74135293,21350964224,26331839488,19864066562,37067647,38273023,18978635265,74135293,18978635008,22657629440,14827058688,18371051008,8321482753,23928823,9188667904,7657223168] [root86]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done86 : ¬Viable cfg root86 :=
  close_chunk cfg root86 st86 [] (by decide +kernel)
    (closed_nil _)
private def root87 : St := ⟨4194271,[23,73,127,3967,163819,524287,4194271],0,⟨15088157244597796719730031637034996238911537152000,7556153136719823392888468179348976129056502433783⟩⟩
private def st87 : List Step := FivePack.expand cfg 4 [7180591618,16121887,16777183,6448754689,16777183,7247742976,7784612864] [root87]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done87 : ¬Viable cfg root87 :=
  close_chunk cfg root87 st87 [] (by decide +kernel)
    (closed_nil _)
private def root88 : St := ⟨16121887,[23,73,131071,163819,524287,16121887],0,⟨57995661994213604592705232347528930275421585408000,29044247981327993207902991387671403855007544541751⟩⟩
private def st88 : List Step := FivePack.expand cfg 1 [4127203072] [root88]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done88 : ¬Viable cfg root88 :=
  close_chunk cfg root88 st88 [] (by decide +kernel)
    (closed_nil _)
private def root89 : St := ⟨16777183,[23,73,127,3967,131071,163819,16777183],0,⟨60352974321539051726141549975861686209079148544000,30224790899484677263383965708132496297881695930359⟩⟩
private def st89 : List Step := FivePack.expand cfg 1 [4831828480] [root89]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done89 : ¬Viable cfg root89 :=
  close_chunk cfg root89 st89 [] (by decide +kernel)
    (closed_nil _)
private def root90 : St := ⟨524287,[23,73,127,3967,131071,163819,524287],0,⟨3597324456925491889827372101054723260416000,1801541468522139697908997339310925815012073⟩⟩
private def st90 : List Step := FivePack.expand cfg 100 [4718865414,2031103,2991103,4194271,12058531,16121887,16777183,13199875334,4194271,12058531,16248823,16777183,33292033,38273023,108554061829,33554167,38273023,241141567,303792127,382681183,632287941639,241141567,303792127,382681183,1073733343,1224734431,1760559103,2147483647,1994946743558,1073733343,1224734431,2147483647,4261412863,4898908381,4898937727,4895090723587,2147483647,4261412863,4898937727,20665151913216,7772817061889,4898937727,13158154600192,6192257286656,3515700387843,2147483647,4261412863,8522758417,10820996284930,4261412863,8522758417,56870318352384,15545511352576,5386425858560,3000010962688,3435973835012,4261412863,4898908381,4898937727,8522758417,4159138954242,4898908381,4898937727,4781334579712,4781363221504,3605596568320,3605618166785,8522758417,3136375097344,3000010962688,2318208597250,4898908381,4898937727,2273093488640,2273107105280,1802798284032,1802809083392,1292029660419,1073733343,2147483647,3086983363,2078747751937,2147483647,3676492003328,1889785609217,3086983363,1975669352192,1185401611264,1016401221891,1073733343,2147483647,3086983363,1477457079810,2147483647,4261412863,2199023254529,4261412863,2522756414720,1568199933440,1374389533954,3086983363,4261412863,1333576812545,4261412863,1363652115968,1431834721792,839659474688,790267740163,1224734431,1760559103,2147483647,783830035713,2147483647,1030792150528,704223641089,2147483647,962072673792,962072673792,627064028673,2147483647,790273981953,3086983363,790267740928,563378912769,2147483647,721554505216,755914243584,436050518017,241141567,640472001793,2147483647,721554505216,100314891777,303792127,82631458304,92352806400,97966382848,16592538371,16248823,16777183,38273023,24178248450,16777183,38273023,48586721793,38273023,74096572416,30006049792,24964448001,38273023,30006049792,18983419392,18718643972,16777183,33292033,38273023,67108351,24964448003,33292033,38273023,67108351,26100953601,38273023,33680260096,30006049793,67108351,32212008448,25769606656,17045520897,38273023,20820524288,19595787777,67108351,20400938496,17179737856,17179835395,33292033,38273023,67108351,17045520897,38273023,19595787776,19595787777,67108351,20400938496,17179737856,12251468033,38273023,12859735552,14084472320,0,0,4437539074,16121887,16777183,4127203072,4294958848,0,0] [root90]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done90 : ¬Viable cfg root90 :=
  close_chunk cfg root90 st90 [root86,root87,root88,root89] (by decide +kernel)
    (closed_cons done86 (closed_cons done87 (closed_cons done88 (closed_cons done89 (closed_nil _)))))
private def root91 : St := ⟨163819,[23,73,127,3967,131071,163819],0,⟨6861351884699806003241295053586432000,3436174210922909967077187378880128279⟩⟩
private def st91 : List Step := FivePack.expand cfg 18 [1172932869,429823,524287,2031103,2991103,4194271,7651988995,3438583,4194271,16121887,47191122690,33292033,67108351,82912443392,65497750528,24438992642,16121887,33554167,46643937282,32243773,33554167,154499899648,129149175040,34359467008,6964655104,0,1494891522,2991103,4194271,1387871745,4194271,1543491584,1543491584,1052868096,1207949824] [root91]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done91 : ¬Viable cfg root91 :=
  close_chunk cfg root91 st91 [root90] (by decide +kernel)
    (closed_cons done90 (closed_nil _))
private def root92 : St := ⟨1048573,[73,127,3967,8191,131071,235519,1048573],0,⟨5422999523947349782742056010527921016955469824000,2715842699639943638790233253688709810076877436529⟩⟩
private def st92 : List Step := FivePack.expand cfg 4 [2147477506,2031103,4194271,3249764609,4194271,3892283392,2684333312] [root92]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done92 : ¬Viable cfg root92 :=
  close_chunk cfg root92 st92 [] (by decide +kernel)
    (closed_nil _)
private def root93 : St := ⟨4194271,[73,127,3967,8191,235519,524287,4194271],0,⟨21691873972943920665552539684742292236530614272000,10863316407786130336955415044238406466522554750683⟩⟩
private def st93 : List Step := FivePack.expand cfg 1 [1476383232] [root93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done93 : ¬Viable cfg root93 :=
  close_chunk cfg root93 st93 [] (by decide +kernel)
    (closed_nil _)
private def root94 : St := ⟨524287,[73,127,3967,8191,131071,235519,524287],0,⟨5171785228269392320181557057992970469376000,2590036840200866929427167449179704045475973⟩⟩
private def st94 : List Step := FivePack.expand cfg 98 [1392506116,1048447,1048573,2031103,4194271,2147219460,1048573,2031103,2096893,4194271,5042081540,2031103,2096893,4194271,16121887,16083931651,16248823,33292033,38273023,22358380291,33292033,38273023,67108351,24502936065,38273023,30006049792,26331839489,67108351,28990807552,23622139392,15980175617,38273023,18371051008,18371051009,67108351,18253471232,15049867781,4194271,16121887,33292033,37067647,38273023,1957326466053,612366631,2147477503,2147483647,4261412863,4898342047,14626232499202,7717486591,16636749061,36966564950275,16636749061,61739892727,137437872127,107419381432322,61739892727,137437872127,311425068720641,137437872127,2120522602662401,4225734261493,2028352445516544,158328428690176,45440561046785,137437872127,48378130988544,37383101218304,17036031038464,2714411563524,2147483647,4261412863,4898342047,7717486591,4672924415748,4261412863,4898342047,7717486591,16636749061,6340982339843,4898342047,7717486591,16636749061,7837347275009,7717486591,10619261549056,7532266912769,16636749061,7187075593984,5589947684352,5094275728641,7717486591,6420948843520,5309630774273,16636749061,4791383729408,4259007759616,3136399866882,4898342047,7717486591,3370059328001,7717486591,3827873349120,3580913778176,2664698073345,7717486591,2840035065344,2840035065344,3195455666435,4261412863,4898342047,7717486591,3750043319298,4898342047,7717486591,3840300164609,7717486591,4568752061696,4198312705280,3134938909953,7717486591,3457433992704,3210474421760,2318208597250,4898342047,7717486591,2116083764225,7717486591,2222636137984,2346115923456,1802589873152,18572413699,32243773,38273023,67108351,22183715586,38273023,67108351,26331839489,67108351,28990807552,22548405760,20820524289,67108351,21474672128,18253471232,14382158082,37067647,38273023,12454729216,16533945856,14233976320,16533945856,7650350081,16121887,7480555520,4385153024,3249764610,2096893,4194271,5569347587,4194271,16248823,16777183,8120108546,16248823,16777183,9619302914,16777183,33554167,10737396994,33554167,38273023,11274199809,38273023,11634998784,11022630400,9126733312,9126787329,33554167,9126733312,5459604225,16777183,5637133312,5368698368,3892283392,3120176641,4194271,3892283392,2684333312,0,1689877505,4194271,1879033344,0] [root94]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done94 : ¬Viable cfg root94 :=
  close_chunk cfg root94 st94 [root92,root93] (by decide +kernel)
    (closed_cons done92 (closed_cons done93 (closed_nil _)))
private def root95 : St := ⟨235519,[73,127,3967,8191,131071,235519],0,⟨9864397484339508667338480106340352000,4940112648608237338379871042348377979⟩⟩
private def st95 : List Step := FivePack.expand cfg 22 [682062852,262111,524287,1048447,2031103,4374923779,2031103,4194271,16121887,13970773251,16248823,33292033,38273023,20538512131,33292033,38273023,67108351,19708883201,38273023,24494734592,22657629441,67108351,24695873024,20400938496,12784140545,38273023,14084472320,15309209088,6710833409,16121887,5932854272,4127203072,0,872307714,2031103,2096893,1007427073,2096893,1241360385,4194271,1207949824,1006508544,747445760] [root95]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done95 : ¬Viable cfg root95 :=
  close_chunk cfg root95 st95 [root94] (by decide +kernel)
    (closed_cons done94 (closed_nil _))
private def root96 : St := ⟨3438583,[127,3967,131071,262111,524287,3438583],1,⟨8506871888256745115623008724174015058738673457142169600,4260243307797506658517867890457818390084810365178662733⟩⟩
private def st96 : List Step := FivePack.expand cfg 80 [8307616263,4194271,5077759,10076179,10403839,16121887,16777183,20968879,18114409735,5077759,10076179,10403839,16121887,16777183,20968879,33554167,1168935946754,2147483647,4261412863,1683627179009,4261412863,1772747750912,1159104298496,26762331138,16777183,33554167,65143847169,33554167,264022756608,38654400256,30129517571,16777183,33554167,83230711,76907457282,33554167,83230711,239528519682,83230711,519962623,1508012001540,519962623,1073733343,2147483647,2663382751,20058347749888,2851835758850,2147483647,2663382751,5703716566273,2663382751,11774457030400,4261412401408,2233382992641,2663382751,3068216929024,1832407332352,282859666689,1073733343,274875735808,105203618560,42412466945,83230711,53267654912,33292284160,23989367556,16777183,20968879,32243773,33554167,40533673987,20968879,32243773,33554167,87662328833,33554167,5360039595010,2147483647,8254406143,105032447896577,132070498303,152145214044928,6867665910784,70162449921,33554167,196604844033,671083339,171797334784,68718934016,28853177346,32243773,33554167,44367431425,33554167,91313712640,46170533632,29922221313,33554167,42412466944,29527666688,26843492610,20968879,33554167,35898720513,33554167,49928600320,34359467008,20465625857,33554167,26306466560,21474666752,13486527747,10155517,16777183,33292033,22098404867,16777183,33292033,67108351,40533673986,33292033,67108351,49538544896,46170545152,24502936064,23622139392,17179835394,33292033,67108351,17045520896,17179737856,11718795520,7899724033,16777183,9932092160,9155378177,16777183,11542701568,8254406147,16777183,20968879,32243773,9932092162,20968879,32243773,9394057729,32243773,9802106880,10318007296,7381045248,8254405888,9932092162,20968879,33292033,9394057729,33292033,8522760448,8522760448,7716547328] [root96]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done96 : ¬Viable cfg root96 :=
  close_chunk cfg root96 st96 [] (by decide +kernel)
    (closed_nil _)
private def root97 : St := ⟨16121887,[131071,262111,429823,524287,16121887],1,⟨39884683873601389408727894061670839882724492042253107200,19974263003341091731789709194423786295537793656235471237⟩⟩
private def st97 : List Step := FivePack.expand cfg 2 [4385153025,16777183,4294958848] [root97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done97 : ¬Viable cfg root97 :=
  close_chunk cfg root97 st97 [] (by decide +kernel)
    (closed_nil _)
private def root98 : St := ⟨16777183,[127,3967,131071,262111,429823,16777183],1,⟨41505850935649922190619304922919637461009977510042009600,20786144059760691003728215479467784523804790815547931333⟩⟩
private def st98 : List Step := FivePack.expand cfg 1 [5100263424] [root98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done98 : ¬Viable cfg root98 :=
  close_chunk cfg root98 st98 [] (by decide +kernel)
    (closed_nil _)
private def root99 : St := ⟨524287,[127,3967,131071,262111,429823,524287],1,⟨2473946219797668201685056617541992593096074854400,1238953169895130249442246381854914768695363865051⟩⟩
private def st99 : List Step := FivePack.expand cfg 99 [4961184521,2031103,3438583,4194271,5077759,8596459,10076179,10403839,16121887,16777183,15288686598,8596459,10403839,16248823,16777183,20968879,33292033,26958495236,16248823,16777183,33292033,67108351,53474466562,33292033,67108351,92842490369,275086687,101231900672,77308820225,275086687,74823578624,52613245698,33292033,67108351,88423639553,275086687,92429126656,68718951424,29296988928,28990807552,22638753540,16248823,16777183,67108351,83230711,43156873731,16777183,67108351,83230711,175388966146,67108351,83230711,721355659010,536866807,2147483647,1297070205441,2147483647,1786706394112,927712935424,499872173312,49391746049,83230711,61257803008,49272580608,40533673986,67108351,83230711,49391746049,83230711,61257803008,49272580608,23622139393,83230711,23970444544,22638753280,22358380292,16777183,20968879,33292033,67108351,32480626179,20968879,33292033,67108351,50660811522,33292033,67108351,72443463680,62276549632,38352421888,36506942720,26504662786,33292033,67108351,27698971392,26843340288,22904918528,21474672128,21206359043,20968879,33292033,67108351,24156148482,33292033,67108351,26100953600,26843340288,21306900992,21474672128,16439600897,33292033,16512848128,14914830592,0,7650350087,5077759,8596459,10076179,10403839,16121887,16777183,20968879,11049203459,10155517,16777183,33554167,16248827138,16777183,33554167,23085403649,33554167,29527666688,19864066560,13958616065,33554167,15032266752,11274199808,8390143746,16121887,16777183,8254406146,16777183,32243773,10737396994,32243773,33554167,10833907457,33554167,12347933184,10737333248,8254405888,9932092161,33554167,10200466432,6932410881,16777183,7784612864,8156609537,16777183,9932092161,33554167,9663599872,7222605314,16777183,20968879,8321482754,20968879,32243773,7045543168,8770306049,33554167,8589866752,5703534848,8321482753,20968879,7716547328,6710041088,5849578242,10155517,16777183,7474460417,16777183,8321482752,6442438144,5089103618,16121887,16777183,4385153025,16777183,4294958848,5368698368,3869252608,4827381249,16777183,5100263424,0,0] [root99]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done99 : ¬Viable cfg root99 :=
  close_chunk cfg root99 st99 [root96,root97,root98] (by decide +kernel)
    (closed_cons done96 (closed_cons done97 (closed_cons done98 (closed_nil _))))
private def root100 : St := ⟨429823,[127,3967,131071,262111,429823],1,⟨4718677939982735064859498248180375276748800,2363120142012161753852844685935212524238373⟩⟩
private def st100 : List Step := FivePack.expand cfg 83 [1244767238,524221,524287,1310719,2031103,3438583,4194271,4304037640,2031103,3438583,4194271,5077759,8596459,10076179,10403839,16121887,13272690180,8596459,10403839,16248823,33292033,22832194819,16248823,33292033,67108351,45475814146,33292033,67108351,76707625217,275086687,79224965632,62276549632,24502936064,23622139392,18976602114,16248823,67108351,33277589506,67108351,83230711,42949344513,83230711,53267654912,38619049728,19327204864,18718643970,33292033,67108351,18110865664,18253471232,11718795520,7042217989,4194271,5077759,10076179,10403839,16121887,15728764677,5077759,10076179,10403839,16121887,33554167,1087346139906,2130434143,2147483647,1022608388609,2147483647,1786706394112,1580547963905,4261412863,1704565145088,21925765377,33554167,29527666688,25135674882,33554167,83230711,38654400257,83230711,42614124032,26633827328,20378064898,32243773,33554167,25279117825,33554167,34359467008,24695866624,18253466624,11049203458,10155517,33292033,18523662850,33292033,67108351,19708883200,19327204864,9055432960,6448754432,7657225216,6706704896,6710833413,5077759,8596459,10076179,10403839,16121887,9261832194,10155517,33554167,13973991169,33554167,15569133312,9126733312,7152253697,16121887,6190804480,5481441280,6658456832,5674904064,4955892737,10155517,6012065792,4263843585,16121887,4127203072,3063158272,3828612608,4127203072,0,1656748547,2031103,3438583,4194271,2339830530,3438583,4194271,2860900866,4194271,10485751,3690958337,10485751,4026528256,2852124160,2885658113,10485751,2852124160,2035640833,4194271,2483008256,1879033344,1494891522,3438583,4194271,1650519809,4194271,1879033344,1543491584,1265398273,4194271,1342166529,5077759,1299906304,1207949824] [root100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done100 : ¬Viable cfg root100 :=
  close_chunk cfg root100 st100 [root99] (by decide +kernel)
    (closed_cons done99 (closed_nil _))
private def root101 : St := ⟨942079,[73,127,3967,131071,524221,524287,942079],0,⟨2842514049829639934298616438709256857288790251667456000,1423531159036894098694492091010278500381039555526724783⟩⟩
private def st101 : List Step := FivePack.expand cfg 45 [44669893639,16121887,16777183,33292033,37067647,38273023,67108351,73556113,138960717313,67108351,384952768002,536866807,1224734431,472442789889,1224734431,431106519552,313532014336,144325680133,38273023,67108351,73556113,303792127,519962623,6136222160132,2130434143,2147483647,4261412863,8522760703,26155180768513,68718952447,28587084217856,34167466996482,8522760703,68718952447,574561116151554,274842779647,2129762718751,1361930069078785,2129762718751,1465276750500352,545219256000256,40681619848448,10295573476864,6681844390912,346646364163,303792127,519962623,536866807,418017966594,519962623,536866807,598996941570,536866807,2147483647,678599643905,2147483647,824633720320,549755813632,549751610368,407650696193,536866807,523982003456,420903576320,220693209856,136098872833,519962623,141429833216,141429833216,56995960322,37067647,38273023,98451670273,74135293,179110867712,110838674432,55156658434,67108351,74135293,77308820225,74135293,110313315840,68797551872,61236836609,67108351,84824955392,52612946945,73556113,47075912192,35306934016] [root101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done101 : ¬Viable cfg root101 :=
  close_chunk cfg root101 st101 [] (by decide +kernel)
    (closed_nil _)
private def root102 : St := ⟨12058531,[73,127,3967,524221,1048573,12058531],1,⟨38151213916378106235408718521464314533679835509522418997657600,19106130053889798028831744827949842544676087308469917792718151⟩⟩
private def st102 : List Step := FivePack.expand cfg 27 [34921505541,16121887,37067647,38273023,73556113,83885839,63777750787,32243773,38273023,83885839,185933702915,83885839,382730239,612366631,502882744321,167771677,9638396880130,4127202943,24494664841,79832513870337,274842779647,79154720538112,8230207386368,171463147008,156765857536,146510699009,83885839,260391326209,167771677,561105418241,2147483647,618475290112,73819538177,167771677,85899098624,37957270530,74135293,83885839,47446587393,83885839,45633896193,167771677,45633895936,34896508928,44090522369,83885839,42949549569,167771677,42949549312,24714853889,83885839,21474774784,30869988608] [root102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done102 : ¬Viable cfg root102 :=
  close_chunk cfg root102 st102 [] (by decide +kernel)
    (closed_nil _)
private def root103 : St := ⟨16121887,[23,73,131071,524221,1048573,16121887],1,⟨51007004652298405343151305169366658802975232469669058602598400,25544311304263780909436492067652502877262606132478836564212627⟩⟩
private def st103 : List Step := FivePack.expand cfg 52 [27600670215,30146329,32243773,38273023,48228331,60293119,67108351,83885839,26528769282,32243773,38273023,40756128769,38273023,65523415040,37354470400,37144826373,38273023,48228331,60293119,67108351,83885839,52663679492,48228331,60293119,67108351,83885839,60960610050,67108351,83885839,84824955393,83885839,106031700225,167771677,131532994560,65766497537,167771677,69793017344,55952014337,67108351,77308820224,62276549634,83885839,241172479,65766497537,167771677,75161711104,61740154624,49660416513,167771677,53686936576,40125971202,67108351,83885839,49391746049,83885839,49660416513,167771677,51002589696,37580855808,38587596033,67108351,46170545152,42949344513,83885839,42949549569,167771677,42949549312,33554335488,35517365252,48228331,60293119,67108351,83885839,37811011330,67108351,83885839,46170545153,83885839,45633896193,167771677,45633895936,34896508928,35693526273,67108351,42949344512,42949344513,83885839,38923029248,32212162048,28551171842,67108351,83885839,32212008449,83885839,28185641728,24159121408,27011317249,67108351,30064541184,31138274817,83885839,26843468288,24159121408] [root103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done103 : ¬Viable cfg root103 :=
  close_chunk cfg root103 st103 [] (by decide +kernel)
    (closed_nil _)
private def root104 : St := ⟨30146329,[73,127,3967,524221,1048573,30146329],0,⟨95378034790945265588521796303660786334199588773806047494144000,47765327511398327136258410350931166395807459999386212829923909⟩⟩
private def st104 : List Step := FivePack.expand cfg 5 [19293650435,37067647,38273023,73556113,20164799745,74135293,20164799488,24494734592,18830364928] [root104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done104 : ¬Viable cfg root104 :=
  close_chunk cfg root104 st104 [] (by decide +kernel)
    (closed_nil _)
private def root105 : St := ⟨33292033,[23,73,3967,524221,1048573,33292033],1,⟨105330525377826510693411027222303650995159545863246678537011200,52749535764878071328854352181014874891656394380415133705959693⟩⟩
private def st105 : List Step := FivePack.expand cfg 20 [22904918533,37067647,38273023,48228331,60293119,83885839,23723293956,48228331,60293119,74135293,83885839,22377945346,74135293,83885839,23723293697,83885839,21474774784,21474774784,20258487809,74135293,21350964224,23723293697,83885839,21474774784,21474774784,26331839491,48228331,60293119,83885839,28551171841,83885839,21474774784,25081937408,22816947968,21606292225,83885839,21474774784,20258487808,21474774784] [root105]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done105 : ¬Viable cfg root105 :=
  close_chunk cfg root105 st105 [] (by decide +kernel)
    (closed_nil _)
private def root106 : St := ⟨37067647,[23,127,131071,524221,1048573,37067647],1,⟨117275947704497120946458118972087121027313132922388701668966400,58731804427394846870985440902919310581996673864465167677513587⟩⟩
private def st106 : List Step := FivePack.expand cfg 18 [21944046853,48228331,60293119,67108351,74135293,83885839,20834638850,67108351,74135293,22548405762,74135293,83885839,23723293697,83885839,21474774784,21474774784,21350964224,19293797890,67108351,74135293,20400938497,74135293,20164799488,20164799488,22548405762,74135293,83885839,23723293697,83885839,21474774784,21474774784,22537128961,83885839,21474774784,21474774784] [root106]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done106 : ¬Viable cfg root106 :=
  close_chunk cfg root106 st106 [] (by decide +kernel)
    (closed_nil _)
private def root107 : St := ⟨38273023,[23,127,3967,131071,524221,1048573,38273023],1,⟨121089559313743435189486376432989374269693620481498392245043200,60641661492060308127319325457657766651573596908867030195370483⟩⟩
private def st107 : List Step := FivePack.expand cfg 13 [26331839493,46350427,48228331,60293119,67108351,83885839,20764991233,67108351,22548405761,83885839,21474774784,24692905474,67108351,83885839,26843340289,83885839,21474774784,21474774784,23152557569,67108351,24695873024,26843340289,83885839,22816947968,21474774784] [root107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done107 : ¬Viable cfg root107 :=
  close_chunk cfg root107 st107 [] (by decide +kernel)
    (closed_nil _)
private def root108 : St := ⟨48228331,[73,127,3967,131071,1048573,48228331],1,⟨152586518073850411066003874480552863937561909580588780198297600,76415341501219760255842517871364518417916794881382010698483951⟩⟩
private def st108 : List Step := FivePack.expand cfg 4 [20834638850,67108351,73556113,21474672129,73556113,18830364928,18830364928] [root108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done108 : ¬Viable cfg root108 :=
  close_chunk cfg root108 st108 [] (by decide +kernel)
    (closed_nil _)
private def root109 : St := ⟨60293119,[73,127,3967,131071,524221,1048573,60293119],0,⟨190757524946308151325903195750599699191983100758524864495616000,95531385453887708663544325746578449943647211135748331318016499⟩⟩
private def st109 : List Step := FivePack.expand cfg 4 [19293797890,67108351,73556113,20400938497,73556113,18830364928,18830364928] [root109]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done109 : ¬Viable cfg root109 :=
  close_chunk cfg root109 st109 [] (by decide +kernel)
    (closed_nil _)
private def root110 : St := ⟨67108351,[23,73,127,3967,524221,1048573,67108351],1,⟨212319799186799895570970259597714446100479084574733462247833600,106329774489785321399260726854414741222032438976476033123344371⟩⟩
private def st110 : List Step := FivePack.expand cfg 3 [22548405762,73556113,83885839,18830364928,21474774784] [root110]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done110 : ¬Viable cfg root110 :=
  close_chunk cfg root110 st110 [] (by decide +kernel)
    (closed_nil _)
private def root111 : St := ⟨1048573,[23,73,127,3967,131071,524221,1048573],1,⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021⟩⟩
private def st111 : List Step := FivePack.expand cfg 105 [21758939152,10076179,10403839,12058531,14598559,16121887,29911039,30146329,33292033,37067647,38273023,46350427,48228331,60293119,67108351,73556113,83885839,33051194628,12058531,38273023,48228331,67108351,242256707329,612366631,205755187712,48377100802,48228331,67108351,55559037185,67108351,84824955392,59055348736,35496051457,67108351,46170545152,39728143616,37620281607,12058531,37067647,38273023,48228331,67108351,83230711,106569487,223874682883,83230711,519962623,612366631,1023141744901,519962623,612366631,2147477503,2147483647,2663382751,2746411182596,2147477503,2147483647,2663382751,4159700983,4672911046403,2147483647,2663382751,4159700983,17175709616896,10428000501505,4159700983,51983445896192,7121408082688,5703716566274,2663382751,4159700983,12024069760001,4159700983,59938772079872,8519067613184,4261412401409,4159700983,6189635062528,3460871217664,1854670500098,2147483647,2663382751,3195455666433,2663382751,5454607874048,2471619192832,1271306681602,2147483647,2663382751,1683627179009,2663382751,2088092076544,1448880216320,1477468748801,2663382751,1704564960512,1107967224320,249582059009,612366631,225350919936,195957321728,46853505540,48228331,67108351,74135293,83230711,55559037187,67108351,74135293,83230711,77308820226,74135293,83230711,126919621377,83230711,292780297217,536866807,369364363008,114525458176,72356045825,83230711,114525458176,69247951360,55834147842,74135293,83230711,75914540033,83230711,105203618560,73243025408,54563575553,83230711,69247951360,53267654912,52663679491,48228331,67108351,83230711,66362183170,67108351,83230711,92341090817,83230711,133169137409,519962623,133110431488,81233173760,65497750529,83230711,85228248064,61257803008,42440931074,67108351,83230711,52612946945,83230711,65252877056,49272580608,46170545154,83230711,106569487,53267654913,106569487,39217571072,32397123840,42614124033,106569487,28986900224,27281788672,0,24992732675,33292033,38273023,67108351,27698971393,38273023,39191575552,31843154945,67108351,39728143616,27917073920,0,20578794499,37067647,38273023,67108351,20164799746,67108351,74135293,20400938497,74135293,21350964224,20164799488,24494734593,67108351,24695873024,20400938496,0,0,0,0,17798563841,67108351,17179737856,0,0,0,18830364928,21474774784] [root111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done111 : ¬Viable cfg root111 :=
  close_chunk cfg root111 st111 [root102,root103,root104,root105,root106,root107,root108,root109,root110] (by decide +kernel)
    (closed_cons done102 (closed_cons done103 (closed_cons done104 (closed_cons done105 (closed_cons done106 (closed_cons done107 (closed_cons done108 (closed_cons done109 (closed_cons done110 (closed_nil _))))))))))
private def root112 : St := ⟨16121887,[23,73,524221,524287,1310719,4194271,16121887],0,⟨267422074338384044668835478461441463363256811708467586677440774144000,133924986134074688578444216101436351630686571267196382909913111064751⟩⟩
private def st112 : List Step := FivePack.expand cfg 75 [46688984581,16777183,32243773,33554167,38273023,48228331,155413392129,48228331,769278794242,2147483647,2684352511,996432412161,2684352511,1073741004288,773093522944,70162449923,33554167,38273023,48228331,163391841793,48228331,1094586570501,1073733343,1224734431,2147483647,2684352511,4127202943,1597715214085,1224734431,2147483647,2684352511,4127202943,4898937727,2371085858307,2147483647,2684352511,4127202943,5188320491010,2684352511,4127202943,11240764768513,4127202943,85473507632386,85899280351,98771621887,127818129161986,98771621887,171798560701,214927049225985,171798560701,351843452315648,167675395244032,124847330064896,7528018167808,3693669054977,4127202943,5216784519680,3037621365760,2473901161219,2684352511,4127202943,4898937727,3393021573634,4127202943,4898937727,4226255813633,4898937727,4781363221504,3605618166784,3037621365761,4898937727,3135320145152,2429873112576,1975683447810,4127202943,4898937727,2443304142081,4898937727,2273107105280,1802809083392,1782951671297,4898937727,1489277068800,1410894065152,1254128057347,2147483647,2684352511,4127202943,1992864824322,2684352511,4127202943,2619928050689,4127202943,3235727107072,2443304142080,1589136686337,4127202943,1782951671296,1320704941568,1580547963908,2684352511,4127202943,4898908381,4898937727,1846834527235,4127202943,4898908381,4898937727,2047092659714,4898908381,4898937727,1881180818176,1881192087040,1646033215744,1646043076096,1650881177090,4898908381,4898937727,1410885613568,1410894065152,1332503079424,1332511061504,1245539565057,4127202943,1254669694466,4898908381,4898937727,1254120545536,1254128058112,1122599200256,138395250945,48228331,552947286017,2147483647,549755813632,98771621888,68718934018,38273023,48228331,138395250945,48228331,466539429633,1073733343,532571738112,93370048768,65523415041,48228331,87968475648,49385810944] [root112]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done112 : ¬Viable cfg root112 :=
  close_chunk cfg root112 st112 [] (by decide +kernel)
    (closed_nil _)
private def root113 : St := ⟨33554167,[23,73,127,3967,524221,524287,1310719,33554167],0,⟨556580296877054789323533943955918089981555763643209060001496694784000,278735445187987391986689264553937407109154129225500033212934099101191⟩⟩
private def st113 : List Step := FivePack.expand cfg 13 [38654400262,37067647,38273023,46350427,48228331,73556113,106569487,42701929218,48228331,74135293,47070850817,74135293,58122069504,51005081344,48377100802,46350427,48228331,45238016512,55559037184,34113914112,37811011329,73556113,30599342848,29422445056,27281788672] [root113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done113 : ¬Viable cfg root113 :=
  close_chunk cfg root113 st113 [] (by decide +kernel)
    (closed_nil _)
private def root114 : St := ⟨38273023,[23,127,3967,524221,524287,1310719,4194271,38273023],0,⟨634854396041130955805387825495762791671611207861117813752816730112000,317935119789893183079662621817610048935174564112783218777548275073679⟩⟩
private def st114 : List Step := FivePack.expand cfg 3 [35517365250,46350427,48228331,31889093632,37811011328] [root114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done114 : ¬Viable cfg root114 :=
  close_chunk cfg root114 st114 [] (by decide +kernel)
    (closed_nil _)
private def root115 : St := ⟨46350427,[73,524221,524287,1310719,4194271,46350427],0,⟨768838463722854128422902000576644207169363333661844311697642225664000,385034350711144487335937313788506904396766264482593349074458543888171⟩⟩
private def st115 : List Step := FivePack.expand cfg 1 [25214632192] [root115]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done115 : ¬Viable cfg root115 :=
  close_chunk cfg root115 st115 [] (by decide +kernel)
    (closed_nil _)
private def root116 : St := ⟨48228331,[73,127,3967,524287,1310719,4194271,48228331],0,⟨799988226274755540405157727718816065069363223236475900435382665216000,400634154081626081331740330345672435359281560299327032684327380639163⟩⟩
private def st116 : List Step := FivePack.expand cfg 2 [30866131713,73556113,20007262720] [root116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done116 : ¬Viable cfg root116 :=
  close_chunk cfg root116 st116 [] (by decide +kernel)
    (closed_nil _)
private def root117 : St := ⟨73556113,[23,524221,524287,1310719,4194271,73556113],0,⟨1220113214168877203801561870480326676594859203419883364215823532032000,611032778830507306217681101706870401886237988376450618622549433429249⟩⟩
private def st117 : List Step := FivePack.expand cfg 1 [22361058304] [root117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done117 : ¬Viable cfg root117 :=
  close_chunk cfg root117 st117 [] (by decide +kernel)
    (closed_nil _)
private def root118 : St := ⟨106569487,[127,524221,524287,1310719,4194271,106569487],0,⟨1767723081945459885822735308412441799161055853773689283588279762944000,885275840774126054939447185558812808726043133643974706866820705339551⟩⟩
private def st118 : List Step := FivePack.expand cfg 1 [27281788672] [root118]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done118 : ¬Viable cfg root118 :=
  close_chunk cfg root118 st118 [] (by decide +kernel)
    (closed_nil _)
private def root119 : St := ⟨4194271,[23,73,127,3967,524221,524287,1310719,4194271],0,⟨16587515949644610151666819572338020420639121901136367321088000,8307029204092218769331667943177889265114348665711177786441073⟩⟩
private def st119 : List Step := FivePack.expand cfg 103 [28843888138,10485751,16121887,16777183,33554167,37067647,38273023,46350427,48228331,73556113,106569487,82700327432,33554167,37067647,38273023,46350427,48228331,73556113,106569487,303792127,221873148422,48228331,73556113,106569487,303792127,519962623,741606847,6712255592197,2147483647,4261412863,4898908381,4898937727,8522758417,57819617944579,85899272191,97978857343,98771621887,67345029397505,98771621887,82177989409793,313532612461,80264348790016,58003483546881,98771621887,72695913708544,67954875857920,12341051651074,4898908381,4898937727,31383533622786,85899272191,98771621887,34359708876289,98771621887,36347956854272,33187264953856,31383149588226,85899272191,98771621887,34359708876289,98771621887,36347956854272,33187264953856,9484286625536,9484343439361,8522758417,12681864524288,7500027406848,470934301697,1073733343,532571738112,283048557313,1073733343,292055469056,223591005185,519962623,232943255040,224623853056,189851352832,160011479554,48228331,74135293,932342718977,2147483647,1271310318849,4261412863,1295469510144,386072055808,189194200067,46350427,48228331,519962623,929698691585,2147483647,1271310318848,858253050882,519962623,2147483647,1630602785539,2147483647,4159700983,4261412863,2473901161218,4159700983,4261412863,2662208628993,4261412863,3136399866880,2727304232192,1730435608833,4261412863,1977295568384,1704565145088,1099511627265,4261412863,1159104298496,183026843136,111982631424,128094446850,73556113,303792127,177711568896,116656176640,84736642048,78435142144,77770784512,0,48586721799,33554167,37067647,38273023,46350427,48228331,73556113,106569487,73013867270,37067647,38273023,46350427,48228331,73556113,106569487,125140376066,48228331,74135293,387826309121,1073733343,395133870080,232488278784,138395250947,46350427,48228331,519962623,387428820225,1073733343,395133870080,402618552322,519962623,1073733343,507483520001,1073733343,584110938369,2147483647,584115551744,429493337088,141429833216,89734426624,104944848130,73556113,303792127,117689780736,92352806400,75321459712,68204471552,63459811330,48228331,74135293,82566902529,74135293,126919621376,85403857408,69809993730,46350427,48228331,84543178752,93370048768,48204443904,55559037185,73556113,50606605568,43545218560,39217571072,0,30840282114,48228331,74135293,33181091585,74135293,36771105280,34398775808,0,0,0,0,0] [root119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done119 : ¬Viable cfg root119 :=
  close_chunk cfg root119 st119 [root112,root113,root114,root115,root116,root117,root118] (by decide +kernel)
    (closed_cons done112 (closed_cons done113 (closed_cons done114 (closed_cons done115 (closed_cons done116 (closed_cons done117 (closed_cons done118 (closed_nil _))))))))
private def root120 : St := ⟨10485751,[23,73,127,3967,131071,524221,524287,10485751],0,⟨41469074619866777878750032583552650448458639247307867947008000,20767718581808182411851381674394786493186073726716668566564313⟩⟩
private def st120 : List Step := FivePack.expand cfg 76 [14428393224,12058531,16121887,16777183,33292033,37067647,38273023,46350427,48228331,17943093764,16121887,16777183,37067647,38273023,22183716355,16777183,32243773,38273023,40533673986,32243773,38273023,58812641793,38273023,120024199936,56950257920,28374520065,38273023,37354470400,26331839488,24964448003,37067647,38273023,73556113,27281787905,74135293,28467952384,30006049792,18830364928,17199388160,20820524288,16508812292,16777183,32243773,38273023,48228331,23085403652,32243773,38273023,48228331,67108351,26826819075,38273023,48228331,67108351,33680260098,48228331,67108351,35496051457,67108351,42949344512,39728143616,28551171841,67108351,30064541184,28990807552,26331839490,48228331,67108351,26236211969,67108351,28990807552,27917073920,20834638849,67108351,21474672128,22548405760,19088313347,38273023,48228331,67108351,22657629442,48228331,67108351,20062985473,67108351,21474672128,22548405760,16976372224,19327204864,17758682626,48228331,67108351,15433065728,18253471232,13889759232,19327314695,33292033,37067647,38273023,46350427,48228331,67108351,73556113,18110865667,37067647,38273023,48228331,17792470529,48228331,14661412352,20820524289,48228331,20062985472,16204718848,17792470530,48228331,67108351,15433065728,18253471232,20820524291,46350427,48228331,67108351,15573743104,19291332097,67108351,20400938496,21474672128,14090529536,16976372224,18253471232,18830364928,13849485571,37067647,38273023,48228331,11861646848,14696840705,48228331,12346452736,12346452736,13640893953,48228331,12346452736,15309209090,46350427,48228331,11865709312,13889759232,11865709312,13118105856] [root120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done120 : ¬Viable cfg root120 :=
  close_chunk cfg root120 st120 [] (by decide +kernel)
    (closed_nil _)
private def root121 : St := ⟨1310719,[23,73,127,3967,131071,524221,524287,1310719],0,⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063⟩⟩
private def st121 : List Step := FivePack.expand cfg 67 [10975303689,2991103,4194271,10485751,12058531,16121887,16777183,33292033,37067647,38273023,76297303044,23928823,37067647,38273023,67108351,468192874499,519962623,1039917313,1224734431,598996941570,1224734431,2147483647,568276775937,2147483647,618475290112,618475290112,449244279041,1224734431,372319266816,431106519552,143285002242,67108351,74135293,417544372481,536866807,523982003456,358994400768,157961105410,67108351,519962623,430713716738,519962623,536866807,540761127681,536866807,678599643905,2147483647,755914243585,2684352511,773093522944,549751610368,158068637184,107373361408,0,0,12347935748,16121887,16777183,37067647,38273023,13413409795,16777183,32243773,38273023,17179835394,32243773,38273023,22183715585,38273023,26331839488,20820524288,14961110529,38273023,16533945856,14084472320,15569225730,37067647,38273023,14233976320,16533945856,10675482112,12859735552,11865708547,16777183,32243773,38273023,13958616067,32243773,38273023,48228331,15477010946,38273023,48228331,17758682626,48228331,67108351,14661412352,17179737856,13118105856,14696840705,48228331,12346452736,12346452736,11865708289,38273023,12859735553,48228331,12346452736,11634998784,13153311237,33292033,37067647,38273023,46350427,48228331,11718795522,37067647,38273023,10082399744,12247367168,11861646848,13472103938,46350427,48228331,11865709312,12346452736,11865709312,12346452736,9588105473,37067647,9489317632,9489317632,11022630400] [root121]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done121 : ¬Viable cfg root121 :=
  close_chunk cfg root121 st121 [root119,root120] (by decide +kernel)
    (closed_cons done119 (closed_cons done120 (closed_nil _)))
private def root122 : St := ⟨4194271,[23,73,127,524221,524287,2031103,4194271],1,⟨25704170223531315809243075485728487112763826789768737954201600,12872653816355235423493409918062102113451890846147778689081201⟩⟩
private def st122 : List Step := FivePack.expand cfg 67 [10133358598,10403839,16248823,16777183,29911039,33554167,38273023,11985222404,16248823,16777183,33554167,38273023,14298963972,16777183,33554167,38273023,48228331,19327314691,33554167,38273023,48228331,21474666755,38273023,48228331,83230711,26331839490,48228331,83230711,26236211969,83230711,26633827328,26633827328,20834638848,21307062016,20820524289,48228331,20062985472,16976372224,15569133314,38273023,48228331,17758682625,48228331,14661412352,13118105856,15309209089,48228331,13118105856,12346452736,13958616067,33554167,38273023,48228331,15569133314,38273023,48228331,17758682625,48228331,14661412352,13118105856,15309209089,48228331,12346452736,12346452736,11811066625,38273023,12859735553,48228331,12346452736,11634998784,11959133444,16777183,29911039,33554167,38273023,13958616068,29911039,33554167,38273023,48228331,11485838850,33554167,38273023,12347933185,38273023,13472103936,12247367168,15569133315,38273023,48228331,60293119,17146314242,48228331,60293119,14661412352,15435038464,13889759232,15435038464,15309209089,48228331,13118105856,12346452736,9092955649,33554167,9126733312,12347933186,38273023,48228331,12859735553,48228331,12346452736,12346452736,12247367168,11542701571,29911039,33554167,38273023,9092955649,33554167,9126733312,12347933186,38273023,48228331,12859735553,48228331,12346452736,12346452736,12247367168,7657225984,10200466433,38273023,10410262016,10410262016] [root122]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done122 : ¬Viable cfg root122 :=
  close_chunk cfg root122 st122 [] (by decide +kernel)
    (closed_nil _)
private def root123 : St := ⟨2031103,[23,73,127,131071,524221,524287,2031103],1,⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831⟩⟩
private def st123 : List Step := FivePack.expand cfg 78 [6369538822,2991103,4194271,10403839,12058531,16248823,16777183,11260035845,4194271,16248823,16777183,23928823,38273023,46617759750,16248823,16777183,23928823,33554167,38273023,167771839,182124455684,167771839,239288239,382730239,436701037,230854050305,436701037,216603714304,199087814656,171463147008,167693198080,166850623747,239288239,382730239,436701037,176116143616,153092095488,146731548160,94221946115,33554167,38273023,167771839,368276107269,167771839,382730239,671083339,1073733343,1224734431,607561891330,1073733343,2147483647,738728539649,2147483647,962072673792,755914243584,440905235201,1073733343,463852804096,365069336321,1224734431,313532014336,377954136577,1224734431,313532014336,313532014336,260600695810,167771839,765460459,405336762880,232699979264,91267880192,73013867267,38273023,167771839,239288239,147580776450,167771839,239288239,155692266496,153144472832,64424386048,61257789184,65523415042,167771839,239288239,59055687168,61257789184,42949590784,14298963971,16777183,23928823,38273023,19327314691,23928823,38273023,67108351,23354531074,38273023,67108351,28168944641,67108351,31138274816,24695873024,20820524289,67108351,21474672128,18253471232,17611613442,38273023,67108351,18983419393,67108351,19327204864,17179737856,15309209088,13958616066,23928823,38273023,16463030017,38273023,18983419393,67108351,19327204864,15309209088,13017279489,38273023,14084472320,11634998784,0,6658456835,12058531,16248823,16777183,6559840770,16248823,16777183,7279472641,16777183,9126787328,7247742976,7279472641,16777183,8321482752,7247742976,6559840770,16248823,16777183,7019491329,16777183,7784612864,6979308032,6759510273,16777183,7516177920,6710873088] [root123]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done123 : ¬Viable cfg root123 :=
  close_chunk cfg root123 st123 [root122] (by decide +kernel)
    (closed_cons done122 (closed_nil _))
private def root124 : St := ⟨2991103,[73,3967,131071,524221,524287,2991103],1,⟨9024982108209106791398107192901890521891909049044172800,4519714716482090195501005092881931402064188414830022831⟩⟩
private def st124 : List Step := FivePack.expand cfg 39 [4450760963,4194271,5077759,16777183,6710833411,5077759,16777183,23928823,8693123076,10155517,16777183,23928823,33554167,11699155460,16777183,23928823,33554167,38273023,14763920899,23928823,33554167,38273023,17611613442,33554167,38273023,21474666753,38273023,26331839488,20820524288,16106000129,38273023,18983419392,15921577472,13017279490,33554167,38273023,14495399937,38273023,16533945856,14084472320,11811066625,38273023,12859735552,11634998784,9932092163,23928823,33554167,38273023,11102973698,33554167,38273023,11811066625,38273023,12859735552,11634998784,10200466433,38273023,10410262016,9797893888,8805806593,33554167,9126733312,8589866752,6979308033,23928823,7274361856,6508639744,5199625218,10155517,16777183,6012065793,16777183,6442438145,23928823,6891500800,5368698368,4563393536] [root124]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done124 : ¬Viable cfg root124 :=
  close_chunk cfg root124 st124 [] (by decide +kernel)
    (closed_nil _)
private def root125 : St := ⟨5077759,[23,73,127,131071,524221,524287,5077759],0,⟨15320996244122529374133982897227747218566074630930432000,7672762214824892967248867096662021707114081762178996143⟩⟩
private def st125 : List Step := FivePack.expand cfg 4 [3980962818,10155517,12058531,4224694785,12058531,3665793280,3279920384] [root125]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done125 : ¬Viable cfg root125 :=
  close_chunk cfg root125 st125 [] (by decide +kernel)
    (closed_nil _)
private def root126 : St := ⟨10076179,[23,73,131071,524221,524287,10076179],0,⟨30402601921930644226797122311686310886842054345752576000,15225639007485797414536751825594092437779552211192180483⟩⟩
private def st126 : List Step := FivePack.expand cfg 1 [2740720640] [root126]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done126 : ¬Viable cfg root126 :=
  close_chunk cfg root126 st126 [] (by decide +kernel)
    (closed_nil _)
private def root127 : St := ⟨10403839,[23,73,3967,131071,524221,524287,10403839],0,⟨31391242115509936665732546757919619206580553214066688000,15720750584720858083947955427988825632591082264153648303⟩⟩
private def st127 : List Step := FivePack.expand cfg 2 [3329228289,12058531,3086983936] [root127]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done127 : ¬Viable cfg root127 :=
  close_chunk cfg root127 st127 [] (by decide +kernel)
    (closed_nil _)
private def root128 : St := ⟨12058531,[73,127,3967,524221,524287,12058531],1,⟨36383902248556712483247456566216895072431545612920422400,18221077649233575563009675843217251011304017277261495187⟩⟩
private def st128 : List Step := FivePack.expand cfg 1 [3279920384] [root128]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done128 : ¬Viable cfg root128 :=
  close_chunk cfg root128 st128 [] (by decide +kernel)
    (closed_nil _)
private def root129 : St := ⟨524287,[23,73,127,3967,131071,524221,524287],1,⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377⟩⟩
private def st129 : List Step := FivePack.expand cfg 105 [3680067084,912409,942079,1048573,1074559,1310719,2031103,2991103,4194271,5077759,10076179,10403839,12058531,60535227141,29197087,33292033,38273023,67108351,133211713,192314791938,67108351,303792127,1181934751238,536866807,934306783,1224734431,2130434143,2147483647,4261412863,3966520540420,2130434143,2147483647,4261412863,4898937727,8268232832257,4898937727,18581840321024,11127657878019,4261412863,4898937727,29664240391,40047793099776,25953779212289,29664240391,30376182160384,9967184771072,5863704099329,4898937727,7289619337472,4546214210560,2033051559685,1224734431,2130434143,2147483647,4261412863,4898937727,3465277630211,2130434143,2147483647,4261412863,7324797524480,10425543473665,4261412863,47417650338048,4909147618048,2454260132610,2147483647,4898937727,5188320491009,4898937727,6192257286656,2194724101632,3435973835010,4261412863,4898937727,4159138954241,4898937727,4546214210560,3370469155840,2318208597249,4898937727,2194724101632,1802809083392,1410894064387,2130434143,2147483647,4261412863,1567999528961,2147483647,2954937498112,2473901161217,4261412863,2727304232192,1500017327616,1261217012482,2147483647,4898937727,1889785609217,4898937727,1567660072448,1254128058112,1683627179010,4261412863,4898937727,1840930356737,4898937727,1567660072448,1489277068800,1227286904320,194426961152,133043432961,133211713,168379604992,131482195457,67108351,313311914753,536866807,395133969664,92341090818,133211713,303792127,91649658368,77770784512,57547459840,0,0,14438984452,16121887,16777183,33292033,34385887,16766762243,16777183,32243773,34385887,28722536963,32243773,34385887,67108351,40756128771,34385887,67108351,137543551,74823689985,67108351,137437902849,536866807,137437902592,52612946945,137543551,61619510784,41813239296,39612541697,67108351,52612946944,32212008448,22183715586,34385887,67108351,28609057793,67108351,32212008448,22548405760,22006967553,67108351,22548405760,21206359043,33292033,34385887,67108351,21306900993,34385887,26958535168,25308012545,67108351,26843340288,20400938496,13316813057,34385887,15955051520,16505225728,0,0,0,4831800070,5077759,10076179,10403839,14598559,16121887,16777183,5199625218,10155517,16777183,6012065793,16777183,6442438144,5368698368,3708033536,4327996929,16777183,4294958848,3737231104,4127203072,4563393536,0,0,0,0] [root129]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done129 : ¬Viable cfg root129 :=
  close_chunk cfg root129 st129 [root101,root111,root121,root123,root124,root125,root126,root127,root128] (by decide +kernel)
    (closed_cons done101 (closed_cons done111 (closed_cons done121 (closed_cons done123 (closed_cons done124 (closed_cons done125 (closed_cons done126 (closed_cons done127 (closed_cons done128 (closed_nil _))))))))))
private def root130 : St := ⟨524221,[23,73,127,3967,131071,524221],1,⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071⟩⟩
private def st130 : List Step := FivePack.expand cfg 59 [1266517769,524287,741679,912409,942079,1074559,1310719,2031103,2991103,4194271,0,1518958595,1483357,2031103,4194271,2539506947,2031103,2966713,4194271,4907144708,2966713,4194271,12058531,16248823,13064436227,12058531,16248823,48228331,17943093761,16248823,36989047040,18718643970,48228331,67108351,16204718848,19327204864,12346452736,8589867010,16248823,33554167,11179190017,33554167,11811066624,8589866752,4244602625,16248823,4159698688,4939641856,3749925122,4194271,12058531,5771316736,3086983936,3288308224,2112346881,4194271,2684333312,1677708288,1357664513,4194271,1409274880,1612838914,2031103,4194271,2079849473,4194271,2483008256,1744816640,1237891843,2031103,2149117,4194271,1592384514,2149117,4194271,2200695810,4194271,4298233,2885658113,4298233,3782444800,2750868992,1811924992,1581750018,4194271,4298233,1744816641,4298233,2200695296,1719292928,1275058176,1656748547,2031103,2991103,4194271,2079849474,2991103,4194271,2201451521,4194271,2684333312,2483008256,1627159809,4194271,1744816640,1744816640,1494891522,2991103,4194271,1387871745,4194271,1476383232,1476383232,1100725761,4194271,1073733376,1207949824] [root130]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done130 : ¬Viable cfg root130 :=
  close_chunk cfg root130 st130 [root129] (by decide +kernel)
    (closed_cons done129 (closed_nil _))
private def root131 : St := ⟨2031103,[23,73,127,131071,262111,1048573,2031103],1,⟨12258316755637525411717300672217257430600549492431257600,6138974911124697735625240528015189054522037329600987503⟩⟩
private def st131 : List Step := FivePack.expand cfg 5 [2567313922,2991103,4194271,2919316481,4194271,3489633280,3086983169,10403839,2663382784] [root131]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done131 : ¬Viable cfg root131 :=
  close_chunk cfg root131 st131 [] (by decide +kernel)
    (closed_nil _)
private def root132 : St := ⟨4194271,[23,73,127,3967,262111,1048573,4194271],1,⟨25313679031355024156150717110035734633952681852193996800,12677114080112085451254128035199984939660470213703029071⟩⟩
private def st132 : List Step := FivePack.expand cfg 2 [2281683201,5077759,2112347648] [root132]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done132 : ¬Viable cfg root132 :=
  close_chunk cfg root132 st132 [] (by decide +kernel)
    (closed_nil _)
private def root133 : St := ⟨5077759,[23,73,127,131071,262111,1048573,5077759],0,⟨30645791889093813529293251680543143576501373731078144000,15347441811536703972841695235689119832081763331902606959⟩⟩
private def st133 : List Step := FivePack.expand cfg 1 [1868615168] [root133]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done133 : ¬Viable cfg root133 :=
  close_chunk cfg root133 st133 [] (by decide +kernel)
    (closed_nil _)
private def root134 : St := ⟨1048573,[23,73,127,3967,131071,262111,1048573],1,⟨6035297432153905172614154997586168620907914854400,3022483306422519062610434098130517780005266758801⟩⟩
private def st134 : List Step := FivePack.expand cfg 99 [2030037254,1074559,1310719,2031103,2991103,4194271,5077759,2854028547,2031103,2149117,4194271,4907144707,2149117,4194271,16248823,14691736578,16248823,33292033,20538512131,33292033,67108351,68771743,21306900993,68771743,23107305472,21474672129,68771743,23107305472,22006957568,13849485568,7180591617,16248823,8319397376,4679660800,4401391619,4194271,4298233,16121887,6710833410,4298233,16121887,13479258626,16121887,33554167,14961111042,32243773,33554167,19088313345,33554167,23085266688,18253466624,15032266752,6190804480,6877172737,16121887,5932854272,4127203072,3489633280,3166696965,2031103,2991103,4194271,10485751,12058531,4907144709,2991103,4194271,10485751,12058531,16248823,7226504708,4194271,10485751,16248823,23928823,13153233669,10485751,16248823,23928823,33554167,38273023,20300413700,16248823,23928823,33554167,38273023,31457721091,23928823,33554167,38273023,49006229506,33554167,38273023,81066867201,38273023,202331268352,78383151104,42412466945,38273023,61236836608,44090522368,27566003970,33554167,38273023,34359467009,38273023,48377100800,33680260096,24695866625,38273023,30006049792,24494734592,18718643971,23928823,33554167,38273023,22205947650,33554167,38273023,26306466561,38273023,31843154944,26331839488,19864066561,38273023,24494734592,19595787776,16463030018,33554167,38273023,18253466625,38273023,20820524288,17758682624,14495399937,38273023,15921577472,14084472320,8724144642,16248823,23928823,10399246594,23928823,38273023,11485835009,38273023,12247367168,10410262016,9571528960,8059416065,23928823,8422945536,7274361856,7180591618,10485751,16248823,8220828417,16248823,9619302913,33554167,9663599872,7539453696,5704248322,12058531,16248823,5402221825,16248823,5719585536,5719585536,4630475777,16248823,4679660800,5199623168,3780753922,4194271,10485751,4831800065,10485751,5368704512,3858756096,3892283393,10485751,4026528256,3187667969,12058531,3086983936,3086983936,0,2057878530,4194271,5077759,2483008257,5077759,2274835968,1868615168,0,0] [root134]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done134 : ¬Viable cfg root134 :=
  close_chunk cfg root134 st134 [root131,root132,root133] (by decide +kernel)
    (closed_cons done131 (closed_cons done132 (closed_cons done133 (closed_nil _))))
private def root135 : St := ⟨2031103,[23,73,127,131071,262111,524287,2031103],1,⟨11690464150014710847033495654305044212998366822400,5854599451945355960553285777924082590837297288411⟩⟩
private def st135 : List Step := FivePack.expand cfg 4 [1689877506,2991103,4194271,1627159809,4194271,1811924992,1744816640] [root135]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done135 : ¬Viable cfg root135 :=
  close_chunk cfg root135 st135 [] (by decide +kernel)
    (closed_nil _)
private def root136 : St := ⟨2991103,[73,3967,131071,262111,524287,2991103],1,⟨17215954515852266389808339201525099140997342822400,8621773481951486482802110355903199990202964808411⟩⟩
private def st136 : List Step := FivePack.expand cfg 3 [1292156417,4194271,1342166529,5077759,1299906304] [root136]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done136 : ¬Viable cfg root136 :=
  close_chunk cfg root136 st136 [] (by decide +kernel)
    (closed_nil _)
private def root137 : St := ⟨4194271,[23,73,127,3967,262111,524287,4194271],1,⟨24141051591356474751568050619255993982258459443200,12089872693758169866336562199484427826827955911227⟩⟩
private def st137 : List Step := FivePack.expand cfg 2 [1409274881,5077759,1299906304] [root137]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done137 : ¬Viable cfg root137 :=
  close_chunk cfg root137 st137 [] (by decide +kernel)
    (closed_nil _)
private def root138 : St := ⟨524287,[23,73,127,3967,131071,262111,524287],1,⟨5755719131080787023723795361687557216665600,2882472947923052627342525602061580624339237⟩⟩
private def st138 : List Step := FivePack.expand cfg 100 [1392506122,741679,912409,942079,1048573,1074559,1310719,2031103,2991103,4194271,5077759,1969899268,1048573,1483357,2031103,4194271,4162315524,1483357,2031103,4194271,12058531,39555973633,67108351,49391746048,12011494659,4194271,12058531,16248823,148966931713,272937871,148478201601,545875741,148478201344,15241982977,16248823,22358380288,15858851072,6241074944,3665793280,3037915139,2031103,2966713,4194271,5882074117,2966713,4194271,12058531,16248823,16777183,15407277571,12058531,16248823,16777183,21994760450,16248823,16777183,44964850176,44560197888,22358380290,16777183,67108351,40533673985,67108351,46170545152,23622139392,23085403649,67108351,23622139392,11139983619,16248823,16777183,33554167,13519020546,16777183,33554167,17179835393,33554167,21474666752,14495399936,13153311233,33554167,14495399936,10737333248,5595158274,16248823,16777183,6239547905,16777183,7247742976,6174003200,6239547905,16777183,6979308032,6174003200,4746740739,4194271,12058531,16777183,7180591617,16777183,7784612864,4051666176,4563393536,3892283392,2567313921,4194271,3288308224,2147466752,1664233986,1048573,4194271,3288324865,4194271,4093608448,1744816640,1823864835,1048573,2031103,4194271,3539982338,2031103,4194271,6857003522,4194271,16248823,12146608643,16248823,33554167,38273023,15078907650,33554167,38273023,16642866689,38273023,18983419392,15921577472,12347933185,38273023,13472103936,12247367168,7279472640,4831800065,16121887,4127203072,2567313921,4194271,2885658112,2080358400,0,1478593027,2031103,2149117,4194271,1884863490,2149117,4194271,2716483586,4194271,4298233,3489633281,4298233,4470162178,16248823,16777183,4679660801,16777183,4563393536,4563393536,3369814528,2281683200,1891222786,4194271,4298233,2281683201,4298233,2750868992,2200695296,1610599936,1803549187,2031103,2991103,4194271,2339830530,2991103,4194271,2488597505,4194271,3086983169,10485751,3019896064,2684333312,1914305793,4194271,2080358400,2013250048,0,0,0,1299906304] [root138]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done138 : ¬Viable cfg root138 :=
  close_chunk cfg root138 st138 [root134,root135,root136,root137] (by decide +kernel)
    (closed_cons done134 (closed_cons done135 (closed_cons done136 (closed_cons done137 (closed_nil _)))))
private def root139 : St := ⟨262111,[23,73,127,3967,131071,262111],1,⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851⟩⟩
private def st139 : List Step := FivePack.expand cfg 25 [759073289,429823,524221,524287,741679,912409,942079,1074559,1310719,2031103,0,0,0,723878658,1483357,2031103,878147074,2031103,2966713,1104919810,2966713,4194271,1186684929,4194271,1207949824,1073733376,949348096,779943424,671532800,829029377,2031103,909934080,636138754,2031103,2149117,682450433,2149117,756488960,687717376,901774338,2031103,2991103,974929409,2991103,813579776,765722368,779943425,2991103,765722368] [root139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done139 : ¬Viable cfg root139 :=
  close_chunk cfg root139 st139 [root100,root130,root138] (by decide +kernel)
    (closed_cons done100 (closed_cons done130 (closed_cons done138 (closed_nil _))))
private def root140 : St := ⟨2096893,[127,3967,131071,429823,524287,2096893],1,⟨20750411938465646664416740443936396066030403142968934400,10391838652070617294290969066061767081516713119772810511⟩⟩
private def st140 : List Step := FivePack.expand cfg 4 [1241360386,3438583,4194271,1265398273,4194271,1275058176,1207949824] [root140]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done140 : ¬Viable cfg root140 :=
  close_chunk cfg root140 st140 [] (by decide +kernel)
    (closed_nil _)
private def root141 : St := ⟨3438583,[127,3967,131071,524287,1048447,3438583],1,⟨34027487553026980462492034896696060234954693828568678400,17041021991943766051798982248539085798113200792566788141⟩⟩
private def st141 : List Step := FivePack.expand cfg 1 [1045328896] [root141]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done141 : ¬Viable cfg root141 :=
  close_chunk cfg root141 st141 [] (by decide +kernel)
    (closed_nil _)
private def root142 : St := ⟨1048447,[127,3967,131071,429823,524287,1048447],1,⟨9895784879190672806740226470167970372384299417600,4955826860059439033985505729697112385570800760827⟩⟩
private def st142 : List Step := FivePack.expand cfg 98 [1023284229,1048573,1310719,2031103,2096893,3438583,1442836230,1310719,2031103,2096893,3438583,4194271,5077759,1950349572,2031103,2096893,3438583,4194271,2794797572,2096893,3438583,4194271,10485751,4059584771,3438583,4194271,10485751,5886853891,4194271,10485751,16248823,10133358595,10485751,16248823,33554167,13253989122,16248823,33554167,16638794753,33554167,19864066560,14495399936,11959133441,33554167,12347933184,10200466432,7214196481,16248823,7799435008,6499528960,5771316738,10485751,16248823,6710880513,16248823,7019491328,5719585536,4362072321,16248823,4419679744,3356056834,4194271,10485751,4294933506,10485751,16248823,4697616385,16248823,4939641856,4419679744,3523212032,3288308225,10485751,3355440128,2684352256,2650472450,3438583,4194271,3356056834,4194271,10485751,4294933506,10485751,16121887,4697616385,16121887,4127203072,4127203072,3523212032,3288308225,10485751,3187667968,2365744897,4194271,2684333312,2281683200,1689877507,2096893,3438583,4194271,2180768514,3438583,4194271,2695848706,4194271,10403839,3288308225,10403839,2829843968,2663382784,2684333314,8596459,10403839,2200693504,2663382784,2035640833,4194271,2281683200,1879033344,1744614915,3438583,4194271,5077759,2035640834,4194271,5077759,2281683201,5077759,2112347648,1787371008,1879033345,5077759,1624882688,1462394368,1540485122,4194271,5077759,1677708289,5077759,1299906304,1299906304,1476383233,5077759,1299906304,1299906304,1279261700,2031103,2096893,3438583,4194271,1592384515,2096893,3438583,4194271,1945916674,3438583,4194271,2365744897,4194271,2885658113,10485751,2852124160,2281683200,1760554497,4194271,2013250048,1677708288,1543313154,3438583,4194271,1760554497,4194271,1946141696,1677708288,1375432961,4194271,1476383232,1342166528,1202412803,2096893,3438583,4194271,1442662146,3438583,4194271,1540485121,4194271,1677708288,1476383232,1265398273,4194271,1275058176,1207949824,0,0] [root142]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done142 : ¬Viable cfg root142 :=
  close_chunk cfg root142 st142 [root140,root141] (by decide +kernel)
    (closed_cons done140 (closed_cons done141 (closed_nil _)))
private def root143 : St := ⟨524287,[127,3967,8191,131071,429823,524287],1,⟨9438508041591640984331341630837171106611200,4726826306012072173400759151103596448433541⟩⟩
private def st143 : List Step := FivePack.expand cfg 31 [838859013,1048447,1048573,1310719,2031103,2621119,0,1023407108,1310719,2031103,2621119,3438583,1279261699,2031103,3438583,4194271,1592384514,3438583,4194271,1760554497,4194271,2013250048,1677708288,1375432961,4194271,1476383232,1342166528,1202412803,2621119,3438583,4194271,1132323330,3438583,4194271,1210381057,4194271,1207949824,1140841472,1265398273,4194271,1275058176,1207949824,922633729,3438583,935294464,1045328896,964688898,2031103,3438583,1104919810,3438583,4194271,1155363585,4194271,1207949824,1140841472,990311680,877436417,2621119,754882048,712944128] [root143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done143 : ¬Viable cfg root143 :=
  close_chunk cfg root143 st143 [root142] (by decide +kernel)
    (closed_cons done142 (closed_nil _))
private def root144 : St := ⟨429823,[127,3967,8191,131071,429823],1,⟨18002525408919603317892726194071142400,9015722888441010693381218971867691643⟩⟩
private def st144 : List Step := FivePack.expand cfg 12 [495155971,524287,1048447,1310719,0,570354947,1310719,2031103,2096893,650116610,2031103,2096893,714948097,2096893,738106112,704555776,584957441,2096893,603905024,570354688,524287489,2031103,519962368] [root144]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done144 : ¬Viable cfg root144 :=
  close_chunk cfg root144 st144 [root143] (by decide +kernel)
    (closed_cons done143 (closed_nil _))
private def root145 : St := ⟨1048447,[23,73,127,3967,131071,524287,1048447],1,⟨23022876524323148094895181446750228866662400,11529924783130356062810751704066819098956549⟩⟩
private def st145 : List Step := FivePack.expand cfg 52 [721331205,1048573,1074559,1310719,2031103,2096893,872412677,1074559,1310719,2031103,2096893,2991103,790875139,2031103,2096893,2149117,844938754,2096893,2149117,1006508545,2149117,1272276994,4194271,4298233,1207949825,4298233,1237891072,1237891072,997190144,838756865,2149117,962804224,859646464,1027603459,2031103,2096893,2991103,1202412803,2096893,2991103,4194271,1342011394,2991103,4194271,1244298753,4194271,1275058176,1342166528,1052868096,1140841472,1140709634,2991103,4194271,1005010432,1140841472,909295104,909934082,2096893,2991103,1040058881,2991103,909295104,813579776,905857537,2991103,813579776,765722368,636138755,2031103,2096893,2149117,649952770,2096893,2149117,704555777,2149117,756488960,687717376,637455361,2149117,687717376,653331456,838860035,2031103,2096893,2991103,877436418,2096893,2991103,972958209,2991103,813579776,765722368,872307201,2991103,765722368,765722368,747445761,2096893,805206785,2991103,765722368,738106112] [root145]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done145 : ¬Viable cfg root145 :=
  close_chunk cfg root145 st145 [] (by decide +kernel)
    (closed_nil _)
private def root146 : St := ⟨524287,[23,73,127,3967,8191,131071,524287],1,⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867⟩⟩
private def st146 : List Step := FivePack.expand cfg 82 [603978504,741679,912409,942079,1048447,1048573,1074559,1310719,2031103,581476100,1048447,1048573,1483357,2031103,721331204,1048573,1483357,2031103,2096893,872412675,1483357,2031103,2096893,1091750660,2031103,2096893,2966713,4194271,1299905795,2096893,2966713,4194271,1643963906,2966713,4194271,1898696193,4194271,2281683200,1744816640,1471489537,4194271,1610599936,1342166528,1342011394,2966713,4194271,1471489537,4194271,1610599936,1342166528,1139217665,4194271,1207949824,1073733376,974929409,2096893,1241360385,4194271,1207949824,972958208,806946051,2031103,2096893,2966713,909934082,2096893,2966713,1073609217,2966713,1139217665,4194271,1207949824,949348096,872307201,2966713,949348096,806945792,714948097,2096893,805206784,738106112,721417986,1483357,2031103,806946050,2031103,2966713,909934081,2966713,949348096,806945792,714948096,617076225,2031103,649952768,584957440,540145922,1048447,1048573,671005954,1048573,2096893,822081025,2096893,905857536,671005696,671086592,648150019,1048447,1048573,2031103,771656707,1048573,2031103,2096893,922744066,2031103,2096893,1104919810,2096893,4194271,1241360385,4194271,1275058176,1073733376,1073609216,812441089,2096893,905857536,805206784,771749633,2031103,812441088,649952768,0,721417988,1074559,1310719,2031103,2621119,636138754,2031103,2149117,649952769,2149117,687717376,653331456,838860034,2031103,2991103,877436417,2991103,765722368,765722368,747445761,2621119,671006464,671006464,515788288,671088129,2031103,714948096,617455104] [root146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done146 : ¬Viable cfg root146 :=
  close_chunk cfg root146 st146 [root145] (by decide +kernel)
    (closed_cons done145 (closed_nil _))
private def root147 : St := ⟨131071,[23,73,127,3967,8191,131071],1,⟨41883481166523049708468410777600,20975431487940409641599493214341⟩⟩
private def st147 : List Step := FivePack.expand cfg 18 [411038476,149503,163819,235519,262111,429823,524287,741679,912409,942079,1048447,1074559,1310719,0,0,0,0,0,0,344139009,1048447,369053184,321167873,1048447,335502848,391904769,1048447,436153856,452929026,1074559,1310719,309472768,482344448,309472768,440401408] [root147]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done147 : ¬Viable cfg root147 :=
  close_chunk cfg root147 st147 [root85,root91,root95,root139,root144,root146] (by decide +kernel)
    (closed_cons done85 (closed_cons done91 (closed_cons done95 (closed_cons done139 (closed_cons done144 (closed_cons done146 (closed_nil _)))))))
private def root148 : St := ⟨1310719,[23,127,3967,149503,524221,524287,1310719],0,⟨4510946209512254678343456522299472838740906268950528000,2259084856095643705619299000050508515627578362038416559⟩⟩
private def st148 : List Step := FivePack.expand cfg 28 [2852124419,2031103,2991103,10485751,4419680004,2991103,10485751,16248823,16777183,6508640004,10485751,16248823,16777183,23928823,7717512451,16248823,16777183,23928823,9619302914,16777183,23928823,11542701569,23928823,13017279488,9954390272,9126787329,23928823,9954390272,8040084224,7019491330,16777183,23928823,8053047809,23928823,8805806592,7274361856,6979308033,23928823,7274361856,6508639744,4865388290,16248823,16777183,4939641857,16777183,5368698368,5100263424,4419679745,16777183,4563393536,4563393536,3110746881,10485751,3355440128,2852124160] [root148]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done148 : ¬Viable cfg root148 :=
  close_chunk cfg root148 st148 [] (by decide +kernel)
    (closed_nil _)
private def root149 : St := ⟨524287,[23,127,3967,149503,524221,524287],1,⟨3441578834161571257281079500045374175064778342400,1723546279634035751079597533911165181574066113361⟩⟩
private def st149 : List Step := FivePack.expand cfg 82 [1769992712,912409,942079,1048573,1310719,2031103,2990059,2991103,5077759,2676278273,1048573,68550828802,29197087,151895047,590881350404,934306783,2130434143,2147477503,2147483647,777343243267,2130434143,2147477503,2147483647,647651979266,2147477503,2147483647,687192800769,2147483647,1271310318848,996432412160,824631361025,2147483647,1271310318849,4261412863,1295469510144,1030792150528,579478086658,2147477503,2147483647,584113880577,2147483647,618475290112,618475290112,584113880577,2147483647,790273981952,721554505216,63188339456,3053733122,1048573,2031103,42804954114,16121887,151895047,257764448512,38885132032,5882074114,16248823,16777183,6239547905,16777183,7247742976,6442438144,3288324872,1310719,2031103,2990059,2991103,5077759,10076179,10403839,11960239,9725542915,2991103,10485751,16121887,90075751168,13253989123,16121887,46350427,48228331,14961111042,32243773,48228331,17540612353,48228331,14661412352,12346452736,11865709312,12346452736,10318007553,32243773,10833907456,5882074117,2990059,2991103,10403839,11960239,16248823,10183159554,16248823,23920471,12739076866,23920471,48228331,15309101313,48228331,13118105856,12346452736,11481826048,10179299075,11960239,16248823,23928823,11673193218,16248823,23928823,15858851073,23928823,22205947648,14165862912,12739076865,23928823,15314446592,11485835008,5659688193,16248823,6239547904,5549550849,16248823,5979566592,5979566592,4114320897,2991103,5790775296,4115757570,5077759,11960239,4468427777,10155517,5199624704,3253184768,3493497857,10155517,3574741760,2579501824,2829843968,3061821184,0,2339830530,2990059,2991103,2487728897,2991103,2775743488,2488597504,1770114817,2991103,1914305792,1770732801,5077759,1543638528,1543638528] [root149]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done149 : ¬Viable cfg root149 :=
  close_chunk cfg root149 st149 [root148] (by decide +kernel)
    (closed_cons done148 (closed_nil _))
private def root150 : St := ⟨524221,[23,127,3967,149503,524221],1,⟨6564290684054510607301863670435665464524800,3287409910285846780636555043156067538531503⟩⟩
private def st150 : List Step := FivePack.expand cfg 14 [780040711,524287,912409,942079,1310719,2031103,2990059,2991103,0,715328512,874249217,2031103,1104919808,964688898,2031103,2991103,1202412801,2991103,1005010432,813579776,877436418,2990059,2991103,765455104,765722368,765455104,765722368] [root150]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done150 : ¬Viable cfg root150 :=
  close_chunk cfg root150 st150 [root149] (by decide +kernel)
    (closed_cons done149 (closed_nil _))
private def root151 : St := ⟨262111,[23,127,3967,149503,262111],1,⟨12521967189577145955915363472795238400,6271038188637705816128226536434190043⟩⟩
private def st151 : List Step := FivePack.expand cfg 38 [536803334,524221,524287,912409,942079,1310719,2031103,0,897579015,912409,942079,1048573,1310719,2031103,2990059,2991103,890511105,1048573,1325395968,1085274882,1048573,2031103,1560276481,2031103,2079849472,1299905792,1207955972,1310719,2031103,2990059,2991103,1656748546,2031103,2991103,2079849473,2991103,2201451520,1627159808,1494891522,2990059,2991103,1387387137,2991103,1292156416,1387871744,1100341505,2991103,909295104,1100725760,1153432578,2031103,2991103,1397398529,2991103,1244298752,1005010432,1039924738,2990059,2991103,908977665,2991103,765722368,909295104,813295873,2991103,765722368,813579776,423357440,557710593,2031103,552459776,587202049,2031103,617455104,552459776] [root151]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done151 : ¬Viable cfg root151 :=
  close_chunk cfg root151 st151 [root150] (by decide +kernel)
    (closed_cons done150 (closed_nil _))
private def root152 : St := ⟨149503,[23,127,3967,8191,149503],1,⟨47773345705565353573721781043200,23925124045300295737791342356613⟩⟩
private def st152 : List Step := FivePack.expand cfg 78 [325318407,163819,235519,262111,524287,912409,942079,1048447,734864642,524287,2031103,1837244419,1048573,2031103,2991103,4163425539,2031103,2991103,16121887,12020742657,16248823,15858851072,6125778945,23928823,6125778688,4127203072,2567313921,2991103,2919316480,1914305792,779943425,2991103,765722368,482342915,262111,524287,1048447,1602478849,2031103,2339830528,897579011,1048447,1048573,2031103,1207810819,1048573,2031103,2096893,1912596994,2031103,2096893,2794797569,2096893,4562839041,16248823,4679660800,2650472448,1494891521,2096893,1945916672,1442662144,1207955969,2031103,1494891520,1007427072,570354946,2031103,2096893,584957441,2096893,603905024,603905024,0,461372421,912409,942079,1048447,1048573,1310719,364963330,1048447,1048573,419378689,1048573,536869377,2096893,536804608,419428864,452197890,1048447,1048573,536804867,1048573,2031103,2096893,671086594,2031103,2096893,682450433,2096893,738106112,671005696,552459777,2096893,536804608,536804608,536869377,2031103,552459776,536804868,1048573,1310719,2031103,2096893,620754947,1310719,2031103,2096893,713030914,2031103,2096893,747445761,2096893,805206785,2991103,765722368,738106112,649952769,2096893,671005696,637455360,587202050,2031103,2096893,617455105,2096893,603905024,603905024,552459777,2096893,536804608,536804608,536869378,1310719,2031103,587202049,2031103,617455104,552459776,503315968,233576704,271318529,1048447,285177344,335502848] [root152]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done152 : ¬Viable cfg root152 :=
  close_chunk cfg root152 st152 [root151] (by decide +kernel)
    (closed_cons done151 (closed_nil _))
private def root153 : St := ⟨8191,[23,73,127,3967,8191],1,⟨319545602161583326022860800,160031063224820209211797371⟩⟩
private def st153 : List Step := FivePack.expand cfg 77 [191129612,74167,81919,94207,126943,131071,149503,163819,235519,262111,429823,524287,741679,0,0,0,0,0,0,262110210,429823,524287,275086593,524287,436206593,1048573,503314944,385874945,1048573,402651904,218561538,262111,524287,331308034,524221,524287,410989057,524287,721418754,1048573,2031103,872412673,2031103,1007427072,747445760,486538241,1048573,570423553,2031103,584957440,310377730,1048447,1048573,318727681,1048573,318766080,318766080,255820294,429823,524221,524287,741679,912409,942079,254455042,524221,524287,310338561,524287,486538242,1048573,1310719,570423554,1310719,2031103,650116609,2031103,714948096,584957440,524287489,2031103,519962368,385874946,1048573,1310719,402651905,1310719,419429888,377486848,310338565,524287,741679,912409,942079,1074559,411040774,741679,912409,942079,1048573,1074559,1310719,344139009,1048573,369097472,321167873,1048573,335543296,391904769,1048573,436206080,452983298,1074559,1310719,309472768,482344448,309472768,440401408,189869824,233576704,241172224,275087104,335543557,741679,912409,942079,1048573,1074559,261070848,233576704,301465089,1048573,318766080,352320258,1074559,1310719,275087104,356515328,275087104,189869824,233576704,241172224,178806273,524287,251657728,251657731,741679,912409,942079,189869824,233576704,241172224,189869824] [root153]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done153 : ¬Viable cfg root153 :=
  close_chunk cfg root153 st153 [root42,root47,root56,root66,root147,root152] (by decide +kernel)
    (closed_cons done42 (closed_cons done47 (closed_cons done56 (closed_cons done66 (closed_cons done147 (closed_cons done152 (closed_nil _)))))))
private def root154 : St := ⟨5242807,[23,127,9343,126943,131071,524287,5242807],0,⟨894944863732887532790937347521281762872481800276712357888000,448188441894498488751766727899507910143630673222251148848779⟩⟩
private def st154 : List Step := FivePack.expand cfg 69 [29936032263,10485613,12058531,16248703,16777183,33292033,67108351,109163611,151679014404,67108351,109163611,259979263,306151423,389322866694,109163611,259979263,306151423,536866807,747440383,880185343,1952555090434,2147483647,4159668223,3435973835009,4159668223,4791937792768,2462523587840,565714876164,306151423,536866807,880185343,2147483647,1107043545347,536866807,2147483647,4261412863,2339918282498,2147483647,4261412863,3917010171905,4261412863,4909147618048,2931852049408,1477468748801,4261412863,1500017327616,1090921692928,798857808642,880185343,2147483647,859060894721,2147483647,1168231103745,4261412863,1159104298496,927712935424,563318619393,2147483647,687194766848,652835028480,558420195331,536866807,747440383,2147483647,678599643906,747440383,2147483647,765378952193,2147483647,996432412160,824633720320,550116121601,2147483647,618475290112,584115551744,472442789890,747440383,880185343,514238983168,478820826368,370730429952,352074137088,174661777409,259979263,228781751296,178865732609,306151423,210632178688,181241642240,89165838338,259979263,306151423,91512700417,306151423,93070032384,88171609600,65082913539,33292033,67108351,109163611,115575739393,306151423,122460569088,84824955394,109163611,306151423,75104564224,88171609600,52398533120,60666293507,33292033,67108351,109163611,104403815426,259979263,306151423,116470709761,306151423,132257414656,112663723520,84824955395,109163611,259979263,306151423,75104564225,259979263,74874027520,83193363969,306151423,83273186816,83273186816,48905297664,34623714048,34359475713,109163611,27945884416,27945884416] [root154]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done154 : ¬Viable cfg root154 :=
  close_chunk cfg root154 st154 [] (by decide +kernel)
    (closed_nil _)
private def root155 : St := ⟨16777183,[23,127,9343,126943,131071,655351,16777183],0,⟨2863857430732077350332033790258290605255045712124810625024000,1434220162624500165467054569676367987306656165115921146095251⟩⟩
private def st155 : List Step := FivePack.expand cfg 2 [14763920897,33292033,13849485568] [root155]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done155 : ¬Viable cfg root155 :=
  close_chunk cfg root155 st155 [] (by decide +kernel)
    (closed_nil _)
private def root156 : St := ⟨655351,[23,127,9343,126943,131071,524287,655351],0,⟨170699530429664319729224748936310801935238101467136000,85486351470595520443870378577641311256285168083099597⟩⟩
private def st156 : List Step := FivePack.expand cfg 98 [11607287559,3438223,4194271,5242807,12058531,16248703,16777183,33292033,163245605378,67108351,259979263,584161855492,259979263,536866807,1342158847,2147483647,1622550497284,536866807,1342158847,2147483647,4261412863,44735980166402,33277345663,85898166271,80398067121665,85898166271,108575282166272,54974826413312,2598419527683,2147483647,4261412863,7041480703,5188320491010,4261412863,7041480703,7772817061889,7041480703,10477723285761,33277345663,11181188142593,42949083103,10994965274368,6196503018496,3340947684353,7041480703,3830565502208,2929255972352,2473901161218,4261412863,7041480703,2931852049409,7041480703,3267247046144,2703928589824,1772747750912,798857808642,1342158847,2147483647,987828911105,2147483647,1374389533954,4159668223,4261412863,1397648522753,4261412863,1500017327616,1431834721792,1030792150528,601287163393,2147483647,755914243584,652835028480,203823741952,52743921924,16248703,16777183,33554167,109163611,354185166852,109163611,306151423,880185343,1342158847,1104820439299,1342158847,2079833983,2147483647,1546166991618,2079833983,2147483647,2395968748289,2147483647,4398046509056,2714419329536,1430925779969,2147483647,2199023254528,1683627179008,489842276609,1342158847,536863538689,2079833983,532437499648,309825240576,343592664832,285562280453,109163611,259979263,306151423,747440383,880185343,611612051971,259979263,1342158847,2147483647,5353096351745,2147483647,102819155158532,33277345663,55891768831,85898166271,137437872127,6973853151367424,248722458546179,85898166271,111783537661,137437872127,3243894806636289,10994965282687,3342469445936640,856229349266688,588101118849024,166298849900545,137437872127,266079720437760,134139363195904,730134412545,2147483647,962072673792,755914243584,415966820611,306151423,880185343,1342158847,592709154818,1342158847,2147483647,644236246529,2147483647,790273981952,687194766848,408405999105,1342158847,429490830848,429490830848,386975398402,747440383,1342158847,406607568129,1342158847,408016289280,408016289280,263099014656,253493378560,89119867395,109163611,259979263,306151423,80344417537,259979263,83193363968,91512700417,306151423,93070032384,88171609600,38425590784,0,13891427586,16248703,16777183,18718505729,16777183,30601581568,19327314688,15078796290,16777183,33292033,19327314690,33292033,67108351,19708883200,19327204864,13849485568,0,10653450496] [root156]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done156 : ¬Viable cfg root156 :=
  close_chunk cfg root156 st156 [root154,root155] (by decide +kernel)
    (closed_cons done154 (closed_cons done155 (closed_nil _)))
private def root157 : St := ⟨524287,[23,127,9343,81919,126943,131071,524287],0,⟨260469992354741146329338659127172575860359168000,130443611851657387329645302406864888061947213147⟩⟩
private def st157 : List Step := FivePack.expand cfg 28 [1967964421,655351,1048573,2991103,3438223,4194271,0,4091648516,2991103,3438223,4194271,12058531,5790775298,4194271,16248703,10133358595,16248703,23928823,33554167,12738982914,23928823,33554167,15314446593,33554167,18253466624,13958533376,11485835009,33554167,12347933184,10737333248,6239501825,23928823,6125778688,5501156610,4194271,16248703,9126733570,16248703,33554167,11179107329,33554167,11274199808,9126733312,5719543296,5771316737,16248703,5979522560,3665793280,2057878529,4194271,2483008256,2035427841,4194271,2483008256,2281683200] [root157]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done157 : ¬Viable cfg root157 :=
  close_chunk cfg root157 st157 [root156] (by decide +kernel)
    (closed_cons done156 (closed_nil _))
private def root158 : St := ⟨131071,[23,127,9343,81919,126943,131071],0,⟨496807083806497852953603094343514587136000,248801919276383712221827553242527257135781⟩⟩
private def st158 : List Step := FivePack.expand cfg 13 [837431043,524287,655351,2991103,0,1426043652,2991103,3438223,4194271,5242807,1340014081,4194271,1476383233,5242807,1509928192,1265265921,4194271,1342166529,5242807,1342158592,1476383233,5242807,1509928192,1426043392,765722368] [root158]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done158 : ¬Viable cfg root158 :=
  close_chunk cfg root158 st158 [root157] (by decide +kernel)
    (closed_cons done157 (closed_nil _))
private def root159 : St := ⟨126943,[23,127,9343,81919,126943],0,⟨3790337248279555152539086107967488000,1898222484579988801655801460601714011⟩⟩
private def st159 : List Step := FivePack.expand cfg 7 [231543811,131071,524287,655351,0,335543554,655351,1048573,387967489,1048573,436206080,352320256,251654656] [root159]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done159 : ¬Viable cfg root159 :=
  close_chunk cfg root159 st159 [root158] (by decide +kernel)
    (closed_cons done158 (closed_nil _))
private def root160 : St := ⟨81919,[23,127,3967,9343,81919],0,⟨29858341065978345983576113152000,14953345080705425282652855695877⟩⟩
private def st160 : List Step := FivePack.expand cfg 36 [140244996,94207,126943,131071,524287,307516932,126943,131071,524287,655351,3497795072,3112862466,2031103,4194271,6369538819,4194271,16248823,23928577,12146608643,16248823,23928577,33554167,15078907650,23928577,33554167,15314289154,33554167,47857153,18253466625,47857153,20674289920,16080003328,16642866688,10720002305,33554167,11811066624,12347933184,6759510273,23928577,6125715712,6125715712,4093608448,461372418,655351,1048573,608165634,1048573,2031103,771749633,2031103,812441088,617455104,536869377,2031103,552459776,387967488,0,268433410,524287,655351,385874946,655351,1048573,450881281,1048573,503314944,402651904,304082688,167771649,655351,167769856] [root160]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done160 : ¬Viable cfg root160 :=
  close_chunk cfg root160 st160 [root159] (by decide +kernel)
    (closed_cons done159 (closed_nil _))
private def root161 : St := ⟨9343,[23,127,3967,9343],1,⟨364481702465555981244825600,182538178941459554958591483⟩⟩
private def st161 : List Step := FivePack.expand cfg 80 [99683847,40639,81919,94207,126943,131071,186859,235519,317558785,524287,536869890,1048573,2031103,671086593,2031103,682450432,519962368,0,140179716,126943,131071,186859,524287,203108611,131071,186859,524287,587592194,524287,1310719,1073739780,1048573,1310719,2989759,4194271,1560276483,1310719,2989759,4194271,2097150209,4194271,2483008256,1435084289,4194271,1543491584,1543491584,1363147521,4194271,1409274880,956722688,1073733376,713030912,278045954,373717,524287,430521857,524287,897579009,1048573,1325395968,461372417,1048573,570423552,285211905,1048573,285211648,239073282,186859,524287,340830722,373717,524287,514234369,524287,956299266,1048573,2031103,1325395970,2031103,4194271,1689877505,4194271,1946141696,1409274880,1104919809,4194271,1140841472,536869890,1048573,2031103,620754945,2031103,649952768,519962368,335543553,1048573,335543296,137528066,373717,524287,155465985,524287,234880512,176160256,150994432,129989635,131071,186859,235519,195033347,186859,235519,524287,257117698,373717,524287,328870913,524287,511704065,1048573,620754944,360709121,1048573,385874688,229866497,524287,335543553,1048573,335543296,260046337,942079,241172224,137528066,373717,524287,137527553,524287,176160256,142605824,139427073,524287,134217472,136313603,186859,235519,524287,146497282,373717,524287,161445377,524287,218103296,176160256,139427073,524287,167771648,159383040,92681984,82902528] [root161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done161 : ¬Viable cfg root161 :=
  close_chunk cfg root161 st161 [root160] (by decide +kernel)
    (closed_cons done160 (closed_nil _))
private def root162 : St := ⟨3967,[23,73,127,3967],1,⟨39007031513865152102400,19537426837360543182981⟩⟩
private def st162 : List Step := FivePack.expand cfg 91 [22641931,7933,8191,9343,10159,18541,20479,26863,29209,40639,74167,81919,0,0,0,60315141,26863,94207,126943,131071,149503,565403138,524287,2031103,2358857985,2031103,5058858242,16248823,16777183,5199623169,16777183,5637133312,5100263424,584957440,82902019,126943,131071,149503,117803010,131071,149503,195033346,149503,524287,361199105,524287,603978497,1048573,721417984,260046336,138738689,524287,192937472,136313602,149503,524287,172227329,524287,226491904,142605824,110033920,75150082,131071,149503,127925250,149503,429823,145914881,524287,184548864,110034688,95681792,90176513,149503,117210112,69369344,31741955,20479,81919,94207,67628547,94207,126943,131071,96467970,126943,131071,146238210,131071,524287,268433409,524287,411040769,1048573,452983296,159383040,150993665,524287,192937472,87336449,131071,136313601,524287,159383040,109050880,34078211,94207,126943,131071,34668034,126943,131071,34528257,131071,58719744,48233984,34528257,131071,41942528,37748224,34668034,126943,131071,34528257,131071,37748224,35651072,35059717,26863,74167,94207,126943,131071,42980610,126943,131071,48745985,131071,77593856,62914048,34413315,94207,126943,131071,34668034,126943,131071,34528257,131071,50331136,44039680,34528257,131071,37748224,35651072,34668034,126943,131071,34528257,131071,46136833,149503,50232832,41942529,149503,43056640,34528257,131071,37748224,37748224,24928770,40639,81919,27959296,27524608,18693633,58417,20562688,22107392,18986752,22281728] [root162]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done162 : ¬Viable cfg root162 :=
  close_chunk cfg root162 st162 [root37,root153,root161] (by decide +kernel)
    (closed_cons done37 (closed_cons done153 (closed_cons done161 (closed_nil _))))
private def root163 : St := ⟨12058531,[73,127,16381,253951,2620927,12058531],0,⟨7105737478028843169563418939398357408722910598660096000,3558553498119146893870174520623211635569709800149844339⟩⟩
private def st163 : List Step := FivePack.expand cfg 13 [65985519877,32505727,33548287,38273023,66572383,153064063,201410742019,66572383,153064063,303792127,1525977727233,2147483647,2473901161217,6122485471,2253074653184,279188850688,209008983040,190542888193,303792127,194426961152,157775344385,66572383,491823674880,84147491840,61225625088] [root163]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done163 : ¬Viable cfg root163 :=
  close_chunk cfg root163 st163 [] (by decide +kernel)
    (closed_nil _)
private def root164 : St := ⟨32505727,[23,73,127,16381,131071,2620927,32505727],0,⟨19154667392366794915374970584655867693906004419805184000,9592658386395158946395864173648845559135891115832882063⟩⟩
private def st164 : List Step := FivePack.expand cfg 18 [37446597381,33292033,33548287,38273023,66572383,67108351,45809837315,33548287,38273023,153064063,81052661249,38273023,246108188672,74096572416,39184400128,53677259010,38273023,67108351,92467623425,67108351,129921767424,68718951424,52663679490,66572383,67108351,55388222465,67108351,77308820224,62276549632,39410850561,67108351,46170545152,42949344513,153064063,39184400128] [root164]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done164 : ¬Viable cfg root164 :=
  close_chunk cfg root164 st164 [] (by decide +kernel)
    (closed_nil _)
private def root165 : St := ⟨33548287,[23,73,127,131071,253951,2620927,33548287],0,⟨19769017270535526460380617876503594390657993606692864000,9900324845518504715932243783090570718094271423454450703⟩⟩
private def st165 : List Step := FivePack.expand cfg 4 [38647626498,38273023,67108351,52663679489,67108351,62276549632,42949344512] [root165]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done165 : ¬Viable cfg root165 :=
  close_chunk cfg root165 st165 [] (by decide +kernel)
    (closed_nil _)
private def root166 : St := ⟨38273023,[23,127,16381,131071,253951,2620927,38273023],0,⟨22553164932041262346107868071308172393176032264323072000,11294626176293328416991402057334027939392212972248476687⟩⟩
private def st166 : List Step := FivePack.expand cfg 4 [35517365250,66572383,67108351,36215376129,67108351,42949344512,42949344512] [root166]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done166 : ¬Viable cfg root166 :=
  close_chunk cfg root166 st166 [] (by decide +kernel)
    (closed_nil _)
private def root167 : St := ⟨67108351,[23,73,127,16381,253951,2620927,67108351],0,⟨39544973790769214161048592358390858622457937244717056000,19804125162845917929339769509340667216188785370008635919⟩⟩
private def st167 : List Step := FivePack.expand cfg 1 [31138274816] [root167]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done167 : ¬Viable cfg root167 :=
  close_chunk cfg root167 st167 [] (by decide +kernel)
    (closed_nil _)
private def root168 : St := ⟨2620927,[23,73,127,16381,131071,253951,2620927],0,⟨589270524640050975488842169129572107842224128000,295106717237708879619762516729708754372295414769⟩⟩
private def st168 : List Step := FivePack.expand cfg 101 [27718491400,8126431,12058531,32505727,33292033,33548287,38273023,66572383,67108351,553575497735,153064063,260045791,303792127,1543221247,1760559103,2064113473,2147483647,3621417720582,1224512503,2064113473,2147483647,3086984191,4261412863,8522760703,63600641259012,24502937023,47848425727,68718952447,94949219803,256113146941698,196023496183,266286891007,640977384387329,1065147564031,835075690200064,455883157403648,92634552207361,68718952447,191681436814080,94557278566914,94949219803,266286891007,88112875976960,97993575890432,56209938123264,6962179883266,3086984191,19592200063,37811286895873,19592200063,334345712257024,7523404824064,9033272157189,3086984191,4261412863,8522760703,19592200063,24502937023,41070152260865,19592200063,123872099737345,266286891007,144860068707584,21831272068355,19592200063,47848425727,68718952447,31347520100610,47848425727,68718952447,32919716899841,68718952447,40681619848448,37383110130944,21436094725633,68718952447,21990064782848,23089568022016,11727318727169,19592200063,13479433643009,47848425727,12249196986112,10658156834049,24502937023,7448892854784,6664798870016,4939174705409,4261412863,8727373543425,19592200063,10031206432256,4909147618048,3272740109824,1017532513797,303792127,1543221247,1760559103,2147483647,3086984191,11970825267459,4294148101,8321465311,23924212771,91286592145410,133143444991,137412739231,123557116951553,137412739231,189079929181697,274825478461,241846421045504,120923210523137,274825478461,149505060282625,532573779967,144860068150784,22101811865859,16642930621,66571722487,68718952447,40209320380161,68718952447,47278639283200,23433246315265,68718952447,25288574500352,23089568022016,11483622129920,1061736217602,2147483647,3086442493,1477468748802,3086442493,4261412863,1827173955586,4261412863,6122485471,1909112962561,6122485471,1567356280576,1567356280576,1568199933441,6122485471,1567356280576,1135810837249,4261412863,1159104298496,1042250988801,2147483647,1477468748802,4261412863,4294148101,1500017327617,4294148101,1305421022464,1305421022464,1374389533955,3086984191,4261412863,4294148101,1284185423361,4261412863,1363652115968,1431834721793,4294148101,1236714652928,1236714652928,889051446784,806871889155,1543221247,2147483647,3086984191,740746198529,2147483647,1030792150529,3086442493,1135810837248,996432412161,3086984191,839659699712,790267952896,518522338816,507041021440,528413049088,584115551744,0,0,30895006466,33548287,38273023,46162442753,38273023,74096572416,44090522368,0,0,26628953089,67108351,30064541184,0] [root168]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done168 : ¬Viable cfg root168 :=
  close_chunk cfg root168 st168 [root163,root164,root165,root166,root167] (by decide +kernel)
    (closed_cons done163 (closed_cons done164 (closed_cons done165 (closed_cons done166 (closed_cons done167 (closed_nil _))))))
private def root169 : St := ⟨32505727,[73,5119,16381,131071,2991103,32505727],0,⟨21860044326275994509791087742832502259777081035456512000,10947511806899512695333181167347882218187702795324357007⟩⟩
private def st169 : List Step := FivePack.expand cfg 8 [22363939843,33548287,38273023,67108351,27912174594,38273023,67108351,35517365249,67108351,42949344512,30064541184,26331839489,67108351,28990807552,22548405760] [root169]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done169 : ¬Viable cfg root169 :=
  close_chunk cfg root169 st169 [] (by decide +kernel)
    (closed_nil _)
private def root170 : St := ⟨38273023,[5119,16381,131071,253951,2991103,38273023],0,⟨25738540639379772343419059439848084219756667413200896000,12889863105607101421767273055639467627904121861437321743⟩⟩
private def st170 : List Step := FivePack.expand cfg 2 [20820524289,67108351,21474672128] [root170]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done170 : ¬Viable cfg root170 :=
  close_chunk cfg root170 st170 [] (by decide +kernel)
    (closed_nil _)
private def root171 : St := ⟨2991103,[73,5119,16381,131071,253951,2991103],0,⟨672498223275479155851888250059574185195208704000,336787170054664911673354703537253057536221318641⟩⟩
private def st171 : List Step := FivePack.expand cfg 98 [17650304774,8126431,23928823,32505727,33548287,38273023,67108351,57416211718,23928823,33548287,38273023,65011447,67108351,153064063,263171981314,153064063,260045791,498180989699,260045791,1224512503,1341904897,1084336405763,1224512503,1341904897,2147483647,1684929203970,1341904897,2147483647,2447634532098,2147483647,8321465311,6295297159425,8321465311,8521180478465,16642930621,10651475597312,2396582009344,2714419329537,8321465311,2796012344320,1245287744257,2147483647,2095944039424,1580547963904,568173801218,1341904897,2147483647,472350523648,549755813632,407939088640,386948136705,1341904897,343527653632,136069021444,65011447,67108351,260045791,436701037,383496478210,436701037,1341904897,426220211970,873402073,1341904897,517054027009,1341904897,429409566976,343527653632,343527653632,364896403459,260045791,436701037,536866807,565859641091,436701037,536866807,2147483647,698721659139,536866807,873402073,2147483647,1425918239234,873402073,2147483647,3464279818754,2147483647,8321465311,10417897582849,8321465311,17042360956930,16642930621,66571722487,26628688993536,17042360956672,3994303349248,2199023254529,8321465311,2130295119616,1006159187969,2147483647,1477468748800,927712935424,738728726273,2147483647,962072673792,618475290112,384296912386,536866807,873402073,549751610369,873402073,558977326593,2147483647,721554505216,475130727424,446673183232,153947108097,436701037,132757115136,111795465472,120024199939,65011447,67108351,260045791,257537950464,248429306882,260045791,536866807,357823008257,536866807,446673183232,292055542784,128982712320,82174468866,67108351,153064063,137437902851,153064063,436701037,536866807,156737600513,536866807,163207508992,111795465472,137437902592,83266850048,84824955394,153064063,260045791,83266850049,260045791,87375385600,83214652928,51429524992,23354531076,32505727,33548287,38273023,67108351,30165314563,33548287,38273023,67108351,42405034498,38273023,67108351,65523415041,67108351,92341090816,52612946944,39803943681,67108351,49391746048,36506942720,29522492418,38273023,67108351,39191575553,67108351,49391746048,34359475712,30006049793,67108351,33285742080,24695873024,0,21470903554,38273023,67108351,26331839489,67108351,28990807552,22548405760,0,18253471232] [root171]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done171 : ¬Viable cfg root171 :=
  close_chunk cfg root171 st171 [root169,root170] (by decide +kernel)
    (closed_cons done169 (closed_cons done170 (closed_nil _)))
private def root172 : St := ⟨8126431,[23,73,127,5119,16381,4194271,8126431],0,⟨7663305240845710149544322528513348659735647542575104000,3837783842290473147791921229443958634947258397197815247⟩⟩
private def st172 : List Step := FivePack.expand cfg 85 [25484487431,16252861,33548287,33554167,34379203,38273023,65011447,66572383,43167598598,33548287,33554167,34379203,38273023,66572383,153064063,64949483523,33554167,34379203,38273023,131222965251,34379203,38273023,303792127,8920317575426,4261412863,8522758417,42103066560512,11727315581696,1110211985925,1073733343,1929003007,2147483647,3086983363,4261412863,1597715214083,1929003007,2147483647,4261412863,1790114790403,2147483647,3858006013,4261412863,2714419329538,3858006013,4261412863,3395045291265,4261412863,4363686771712,3340947684352,2098755270913,4261412863,2522756414720,1977295568384,2233382992641,4261412863,2522756414720,1704565145088,1141969779971,2147483647,3858006013,4261412863,1580547963906,3858006013,4261412863,1790114789889,4261412863,2045478174208,1704565145088,1172833827841,4261412863,1227286904320,1159104298496,1477468748802,3086983363,4261412863,1481752014081,4261412863,1568199933440,1568199933440,987834675968,1159104298496,121516850688,91311162880,120024199936,64960867076,34379203,38273023,66572383,153064063,91311162881,66572383,144861505280,120024199937,66572383,192793620992,76691385088,58776600064,43455312385,66572383,48997273600,61236836609,66572383,68170120192,42606324992,39184400128,31132810244,33554167,34379203,38273023,65011447,42412466947,34379203,38273023,65011447,43455312385,65011447,57210073088,56950257921,65011447,74893186816,50968974080,28603496705,65011447,35366226944,39191575553,65011447,47848424704,35366226944,31138266884,34379203,38273023,65011447,66572383,28603496706,65011447,66572383,35366226945,66572383,34085060096,25563794944,39191575554,65011447,66572383,47848424705,66572383,48997273600,39410850560,35366226945,66572383,36215376128,28759269376,22002689794,65011447,66572383,22884029185,66572383,17042530048,17042530048,30006049794,65011447,66572383,33285860865,66572383,33019901952,27694111232,26004578561,66572383,23433478656,22368320512] [root172]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done172 : ¬Viable cfg root172 :=
  close_chunk cfg root172 st172 [] (by decide +kernel)
    (closed_nil _)
private def root173 : St := ⟨32505727,[23,73,127,5119,16381,4194271,32505727],0,⟨30653220963382840598177290114053394638942590170300416000,15351136785940245458671198252936582023140077219356165999⟩⟩
private def st173 : List Step := FivePack.expand cfg 14 [14562565636,33548287,33554167,34379203,38273023,17176722947,33554167,34379203,38273023,19864066562,34379203,38273023,15401882880,24494734592,11001344768,19595787776,17179733507,34379203,38273023,66572383,11001344768,19595787777,66572383,17042530048,17042530048,10451277568,16533945856] [root173]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done173 : ¬Viable cfg root173 :=
  close_chunk cfg root173 st173 [] (by decide +kernel)
    (closed_nil _)
private def root174 : St := ⟨33554167,[23,73,127,5119,16381,253951,33554167],0,⟨31641910187228222722729399762149205354987865921028096000,15846272484700380586511570230967063545868087042359410279⟩⟩
private def st174 : List Step := FivePack.expand cfg 3 [14495399938,34379203,38273023,10451277568,16533945856] [root174]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done174 : ¬Viable cfg root174 :=
  close_chunk cfg root174 st174 [] (by decide +kernel)
    (closed_nil _)
private def root175 : St := ⟨38273023,[23,127,5119,16381,253951,4194271,38273023],0,⟨36091837771141584012584298397812481243235687205961728000,18074796828400025972819137999042495536648871370826272751⟩⟩
private def st175 : List Step := FivePack.expand cfg 1 [14084472320] [root175]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done175 : ¬Viable cfg root175 :=
  close_chunk cfg root175 st175 [] (by decide +kernel)
    (closed_nil _)
private def root176 : St := ⟨4194271,[23,73,127,5119,16381,253951,4194271],0,⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337⟩⟩
private def st176 : List Step := FivePack.expand cfg 100 [13153233672,5200903,7535167,8126431,32505727,33548287,33554167,34379203,38273023,38571272708,32505727,33548287,33554167,38273023,62931087364,33548287,33554167,38273023,153064063,162836653568,162795638785,153064063,193472975360,138291793408,56327575040,61192075266,33554167,38273023,155621324800,133080110336,61202800386,38273023,153064063,133052713984,56327575040,56950257920,23630283527,8126431,15070333,32505727,33548287,33554167,38273023,66572383,189535000325,65011447,66572383,153064063,260045791,303792127,1290478190339,2080366303,2147483647,4261412863,1631007181314,2147483647,4261412863,2473901161217,4261412863,2931852049408,1772747750912,1889785609217,4261412863,2113660780032,1363652115968,951708812033,2147483647,1374389533952,262045675521,260045791,416073265409,1224512503,431028400896,241322493953,303792127,267337071616,194426961152,43643684102,32505727,33548287,33554167,38273023,66572383,153064063,78533836294,33548287,33554167,38273023,66572383,153064063,303792127,242178446849,303792127,267337071616,242087737090,153064063,303792127,406538151170,1073733343,1224512503,446673070593,1224512503,528989401088,431028400896,267337071616,191602074369,66572383,1022086081793,2147483647,1477468748800,99059705600,71021725184,77770784512,73001072386,33554167,38273023,226556108289,303792127,252755049472,181741058560,73013867267,38273023,66572383,153064063,181689966081,66572383,746096988930,1073733343,2147483647,996424542209,2147483647,1477468748800,996432412160,91603598848,68572700160,65523415041,66572383,84147491840,45801799168,39184400128,28605039620,33548287,33554167,38273023,66572383,42405034498,33554167,38273023,64960867073,38273023,138559149056,61236836608,42412466947,38273023,66572383,153064063,61236836609,66572383,68170120192,42606324992,39184400128,37354470401,66572383,39410850560,26628953088,27912174594,33554167,38273023,38654400257,38273023,56950257920,37354470400,27917066754,38273023,66572383,37354470401,66572383,39410850560,26628953088,28168944641,66572383,24498636800,19172846080,0,0,14492859907,33554167,34379203,38273023,17179733506,34379203,38273023,11001344768,19595787776,10451277568,16533945856,0,9901210368,0] [root176]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done176 : ¬Viable cfg root176 :=
  close_chunk cfg root176 st176 [root172,root173,root174,root175] (by decide +kernel)
    (closed_cons done172 (closed_cons done173 (closed_cons done174 (closed_cons done175 (closed_nil _)))))
private def root177 : St := ⟨7535167,[73,127,16381,131071,253951,7535167],0,⟨1694152758340146554530421236247519810046394368000,848432023176500186887237631532144666966010928049⟩⟩
private def st177 : List Step := FivePack.expand cfg 75 [8680512261,8126431,15070333,32505727,33292033,33548287,12092129029,15070333,16252861,33292033,33548287,38273023,17361023495,16252861,33292033,33548287,38273023,65011447,66572383,67108351,24184257029,33292033,33548287,38273023,66572383,67108351,27698971394,33548287,38273023,38647626497,38273023,65523415040,37354470400,32743128066,38273023,67108351,44090522369,67108351,55834147840,39728143616,31843154946,66572383,67108351,28759269377,67108351,36506942720,36506942720,21303162369,67108351,23622139392,26843340288,15980175618,33548287,38273023,19860585730,38273023,65011447,26331839489,65011447,29125128192,21843845888,19595787777,65011447,20803662848,19860585731,38273023,65011447,67108351,24494734594,65011447,67108351,26004578561,67108351,28990807552,25769606656,20803662849,67108351,21474672128,20400938496,18983419395,65011447,66572383,67108351,19763479554,66572383,67108351,17042530048,20400938496,17042530048,19327204864,16642930432,17042530048,17179737856,15862792195,33292033,33548287,38273023,15447503106,33548287,38273023,19860585729,38273023,24494734592,18371051008,19860585730,38273023,67108351,22657629441,67108351,24695873024,19327204864,18371051010,66572383,67108351,17042530048,19327204864,10653450498,33548287,38273023,11808996865,38273023,12859735552,11022630400,13419314689,38273023,14696840704,12859735552,10368388868,32505727,33292033,33548287,38273023,10401832451,33292033,33548287,38273023,8522760448,10735451649,38273023,11634998784,10410262016,8522760448,10198679041,38273023,10410262016,10410262016,8321466112,8522760448,8588361472] [root177]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done177 : ¬Viable cfg root177 :=
  close_chunk cfg root177 st177 [] (by decide +kernel)
    (closed_nil _)
private def root178 : St := ⟨253951,[23,73,127,5119,16381,131071,253951],0,⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647⟩⟩
private def st178 : List Step := FivePack.expand cfg 80 [7062514439,2620927,2991103,4194271,5200903,7535167,8126431,12058531,0,0,0,10068947973,8126431,12058531,32505727,33548287,38273023,15732770308,12058531,16252861,33548287,38273023,23345315844,16252861,33548287,38273023,65011447,50868806147,33548287,38273023,153064063,129257083648,101822224640,41633424896,31132810242,38273023,65011447,48377100801,65011447,63451172096,38486776320,30006049793,65011447,38486776320,24964395520,24184257027,33548287,38273023,67108351,29522492418,38273023,67108351,39803943681,67108351,49391746048,34359475712,30006049793,67108351,33285742080,24695873024,19860585731,38273023,65011447,67108351,22657629442,65011447,67108351,23924212225,67108351,26843340288,23622139392,19763479553,67108351,20400938496,19327204864,18371051010,65011447,67108351,18723296513,67108351,19327204864,18253471232,11190316547,32505727,33548287,38273023,11962107394,33548287,38273023,13419314689,38273023,16533945856,12859735552,11808996865,38273023,12859735552,11634998784,10401832450,33548287,38273023,10735451649,38273023,11022630400,10410262016,10198679041,38273023,10410262016,9797893888,0,9361648389,12058531,16252861,33292033,33548287,34379203,10611506947,16252861,33548287,38273023,12742242818,33548287,38273023,13956087297,38273023,15921577472,13472103936,10735451649,38273023,11022630400,10410262016,11181968132,33292033,33548287,34379203,38273023,10120777987,33548287,34379203,38273023,10198679042,34379203,38273023,8801075968,10410262016,8801075968,9797893888,11808996866,34379203,38273023,8801075968,12247367168,8801075968,11634998784,8522760448,9661906433,34379203,8801075968,8801075968,7717459712] [root178]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done178 : ¬Viable cfg root178 :=
  close_chunk cfg root178 st178 [root168,root171,root176,root177] (by decide +kernel)
    (closed_cons done168 (closed_cons done171 (closed_cons done176 (closed_cons done177 (closed_nil _)))))
private def root179 : St := ⟨32505793,[73,127,16381,470947,4194271,32505793],0,⟨29803566281146464790727169803842772885976869032317646012416000,14925628230127920149912030569538549075086520247433020614862099⟩⟩
private def st179 : List Step := FivePack.expand cfg 12 [20803707396,33548287,33554167,38273023,66572383,26301856770,33554167,38273023,34896333569,38273023,52663679488,33680260096,26306466562,38273023,66572383,33680260097,66572383,33019901952,23433478656,26331839489,66572383,22368320512,18107687936] [root179]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done179 : ¬Viable cfg root179 :=
  close_chunk cfg root179 st179 [] (by decide +kernel)
    (closed_nil _)
private def root180 : St := ⟨33548287,[31,73,127,470947,524287,4194271,33548287],0,⟨30759397079394232639915666173366534332228376382206621253632000,15404308380344190092588475731069003667579718208757251018743341⟩⟩
private def st180 : List Step := FivePack.expand cfg 4 [24691538946,33554167,38273023,31138266881,38273023,39191575552,30006049792] [root180]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done180 : ¬Viable cfg root180 :=
  close_chunk cfg root180 st180 [] (by decide +kernel)
    (closed_nil _)
private def root181 : St := ⟨33554167,[31,73,127,16381,470947,524287,33554167],0,⟨30764788271184014523507541386703781085978478409860830461952000,15407008289680139908379202102203800676487069238127766796076181⟩⟩
private def st181 : List Step := FivePack.expand cfg 4 [24695866626,38273023,66572383,30006049793,66572383,27694111232,22368320512] [root181]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done181 : ¬Viable cfg root181 :=
  close_chunk cfg root181 st181 [] (by decide +kernel)
    (closed_nil _)
private def root182 : St := ⟨38273023,[31,127,16381,470947,524287,4194271,38273023],0,⟨35091362714102888686572490656728758537371582799015770587136000,17573757162027555544937685229357486775892995947521406075282989⟩⟩
private def st182 : List Step := FivePack.expand cfg 2 [24494734593,66572383,21303162368] [root182]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done182 : ¬Viable cfg root182 :=
  close_chunk cfg root182 st182 [] (by decide +kernel)
    (closed_nil _)
private def root183 : St := ⟨4194271,[31,73,127,16381,470947,524287,4194271],0,⟨916869352003721699298505669599788052738440077246464000,459168254413233978014688968502892671318202273897241043⟩⟩
private def st183 : List Step := FivePack.expand cfg 100 [20021180681,16249951,16777183,29198713,32251903,32505793,33548287,33554167,38273023,66572383,27819915779,16777183,33554167,38273023,52736647426,33554167,38273023,113812856323,38273023,275033047,303792127,887212787715,1073733343,1913928607,2147483647,1236940811011,1913928607,2147483647,4261412863,1316782881281,2147483647,1992864824320,1683627179009,4261412863,1909112962560,1227286904320,826817158145,2147483647,1271310318848,1168231103745,4261412863,1227286904320,96811632384,97213480448,101653148928,34896333569,38273023,52663679488,33680260096,30601581574,29198713,32251903,33548287,33554167,38273023,66572383,36907173124,33548287,33554167,38273023,66572383,57434667010,33554167,38273023,124366792706,38273023,303792127,3082229996549,1073733343,2147483647,3737435263,4261412863,8522758417,36416321919745,118663569631,30377873825536,6734508716803,3737435263,4261412863,8522758417,12617581447682,4261412863,8522758417,72966842374400,18545522315264,11318312563968,7090935002880,4305525422850,4261412863,8522758417,6340982339840,4090924039936,3954591136768,2727282693376,106934828544,110838674432,57444733699,38273023,66572383,153064063,110838674433,66572383,176816249088,64974645760,48980499968,52663679489,66572383,58583696896,36215376128,37154192131,33548287,33554167,38273023,53677259010,33554167,38273023,105225867522,38273023,275033047,736218056706,1073733343,2147483647,944885341697,2147483647,1271310318848,927712935424,92411103488,101653148928,53686667010,38273023,153064063,101653148928,46531474944,52663679488,42405034498,33554167,38273023,61202800385,38273023,110838674433,260046847,116500987392,56950257920,42412466947,38273023,66572383,153064063,56950257921,66572383,64974645760,42606324992,39184400128,39191575553,66572383,39410850560,28759269376,21490252548,33548287,33554167,38273023,66572383,27912174594,33554167,38273023,38654400257,38273023,52663679488,35517365248,27917066754,38273023,66572383,35517365249,66572383,36215376128,24498636800,26331839489,66572383,23433478656,18107687936,22189308931,33548287,33554167,38273023,26301856770,33554167,38273023,34896333569,38273023,52663679488,33680260096,26306466561,38273023,33680260096,26331839488,0,0,0,0,18107687936] [root183]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done183 : ¬Viable cfg root183 :=
  close_chunk cfg root183 st183 [root179,root180,root181,root182] (by decide +kernel)
    (closed_cons done179 (closed_cons done180 (closed_cons done181 (closed_cons done182 (closed_nil _)))))
private def root184 : St := ⟨524287,[31,73,127,16381,131071,470947,524287],0,⟨218600355914857619939409191773873523876954112000,109475104115407415976385161689097502597758293133⟩⟩
private def st184 : List Step := FivePack.expand cfg 41 [8629468169,4194271,8126401,16249951,16777183,29198713,32251903,32505793,33292033,33548287,0,11181927684,16252801,16777183,33548287,38273023,13522330371,16777183,33548287,38273023,19327314691,33548287,38273023,66572383,21470903553,38273023,26331839488,20820524289,66572383,17042530048,17042530048,15029632513,38273023,17146314240,14696840704,13153311234,33548287,38273023,15029632513,38273023,17146314240,14084472320,11272224257,38273023,11634998784,11022630400,8839973122,16777183,33292033,10737396994,33292033,38273023,9055432960,11022630400,8522760448,10737396997,29198713,32251903,33292033,33548287,38273023,8876408578,33292033,33548287,8522760448,9125133824,8772517377,33548287,9125133824,9055432961,33548287,8588361472,10735451649,38273023,10410262016,10410262016,7474870528,8256487168,8321483008,8522760448,8588361472] [root184]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done184 : ¬Viable cfg root184 :=
  close_chunk cfg root184 st184 [root183] (by decide +kernel)
    (closed_cons done183 (closed_nil _))
private def root185 : St := ⟨470947,[31,73,127,16381,131071,470947],0,⟨416947089986529579047029861018893287424000,208807588430396740671397844480403867724659⟩⟩
private def st185 : List Step := FivePack.expand cfg 5 [1363862275,524287,574801,4194271,0,3709202945,4194271,6241074944,1409274880] [root185]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done185 : ¬Viable cfg root185 :=
  close_chunk cfg root185 st185 [root184] (by decide +kernel)
    (closed_cons done184 (closed_nil _))
private def root186 : St := ⟨730111,[73,127,5119,16381,131071,524287,730111],0,⟨338896742438036739956857070896163368917270528000,169719687652335026841522606123382602966261394929⟩⟩
private def st186 : List Step := FivePack.expand cfg 88 [3083337732,1048573,2620927,4194271,5200903,16505560837,5200903,23363551,33292033,33548287,38273023,125954339845,38273023,67108351,153064063,373816831,426384823,4643867218691,2147477503,2147483647,4294148101,14959218526720,17248785212672,5908747786752,283647704837,153064063,373816831,426384823,536866807,612366631,584107371013,373816831,536866807,1224512503,2147477503,2147483647,992857502980,536866807,1224512503,2147477503,2147483647,3195727855363,1224512503,2147477503,2147483647,183703943730944,7267812775425,19592200063,7836880025088,8581241634049,19592200063,10031206432256,1410638403330,2147477503,2147483647,1889780202497,2147483647,3435973835008,2199023254528,1168227761409,2147483647,1786706394112,1477468748800,738728726275,1224512503,2147477503,2147483647,960017801986,2147477503,2147483647,1168227761409,2147483647,1786706394112,1477468748800,824631361025,2147483647,1271310318848,996432412160,568173801218,2147477503,2147483647,584113880577,2147483647,790273981952,721554505216,584113880577,2147483647,584115551744,584115551744,382788434946,536866807,612366631,498212396801,612366631,538882635008,391914643712,313819229441,536866807,395133969664,343594756353,612366631,362521045248,274340250624,134696375297,373816831,149526732288,125602455040,109154514688,20559924741,33292033,33548287,38273023,66572383,67108351,21306900994,33548287,38273023,27912174593,38273023,35517365248,26331839488,24691538946,38273023,67108351,31843154945,67108351,34359475712,26843340288,24494734594,66572383,67108351,22368320513,67108351,23622139392,25769606656,18107687937,67108351,18253471232,21474672128,16512848130,33548287,38273023,19860585729,38273023,24494734592,18983419392,19860585730,38273023,67108351,22657629441,67108351,23622139392,20400938496,18983419394,66572383,67108351,17042530048,19327204864,4780570626,4194271,16777183,6710833410,16777183,23363551,7247742977,23363551,7476336128,6728702464,4831828480,3892283393,5200903,4327151105,16777183,4294958848,3328577792] [root186]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done186 : ¬Viable cfg root186 :=
  close_chunk cfg root186 st186 [] (by decide +kernel)
    (closed_nil _)
private def root187 : St := ⟨524287,[23,31,73,127,5119,16381,131071,524287],0,⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639⟩⟩
private def st187 : List Step := FivePack.expand cfg 67 [1644163848,574801,730111,1048573,2620927,2991103,4194271,5200903,5795263,3906922756,2620927,4194271,7535167,12058531,7590204419,4194271,12058531,16777183,17163594499,16777183,33548287,33554167,26843492610,33548287,33554167,34353445889,33554167,49928600320,34359467008,21470903553,33554167,26306466560,21474666752,7717459713,16777183,9932092161,33548287,9661906432,8589917697,33548287,8588361472,5771316738,7535167,16777183,6269258754,15070333,16777183,6992634369,16777183,8589917698,33548287,33554167,8588361472,8589866752,6710873088,5905568256,3858005505,15070333,3858005248,3279920384,0,2785009671,2620927,2991103,4194271,5200903,5795263,7535167,8126401,3606395397,2991103,4194271,5795263,8126401,12058531,4115757570,4194271,8126401,5771316737,16249951,5199984128,4160717313,16252801,4160717056,4294933506,5795263,16249951,3987140608,4159987456,3152622848,3250560256,3086983936,2919316482,4194271,8126401,3690958336,2600448256,3086983171,5200903,5795263,7535167,3328577792,2596277760,2893504000,2579647745,8126401,2210381056,2132656640,2411253249,8126401,2080358656,2340403456,1929001987,2991103,4194271,5795263,2057878529,4194271,2281683200,2147466753,5795263,1576311296,1483587328,1627159809,4194271,1811924992,1744816642,5200903,5795263,1581074176,1483587328,1497859840,1483587328] [root187]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done187 : ¬Viable cfg root187 :=
  close_chunk cfg root187 st187 [root186] (by decide +kernel)
    (closed_cons done186 (closed_nil _))
private def root188 : St := ⟨574801,[23,5119,16381,131071,574801],0,⟨508892746584415211648400371534398488576000,254854178150366128109235545412075294188097⟩⟩
private def st188 : List Step := FivePack.expand cfg 7 [984059138,1149601,2620927,1453095426,2620927,4194271,1803197441,4194271,2147466752,1543491584,1090305537,4194271,1073733376] [root188]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done188 : ¬Viable cfg root188 :=
  close_chunk cfg root188 st188 [] (by decide +kernel)
    (closed_nil _)
private def root189 : St := ⟨730111,[73,127,5119,16381,131071,730111],0,⟨646394238353799323953355924408270585856000,323715231642850245841538329432891914097167⟩⟩
private def st189 : List Step := FivePack.expand cfg 3 [1004632577,2620927,1132240385,4194271,1140841472] [root189]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done189 : ¬Viable cfg root189 :=
  close_chunk cfg root189 st189 [] (by decide +kernel)
    (closed_nil _)
private def root190 : St := ⟨2620927,[23,31,73,127,16381,131071,2620927],0,⟨2320401196446773309479122704800797425664000,1162061646686600484423225412499689918024719⟩⟩
private def st190 : List Step := FivePack.expand cfg 2 [838696449,2991103,765722368] [root190]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done190 : ¬Viable cfg root190 :=
  close_chunk cfg root190 st190 [] (by decide +kernel)
    (closed_nil _)
private def root191 : St := ⟨131071,[23,31,73,127,5119,16381,131071],0,⟨885335727058039484289199361753088000,443378105031769478670419058790912497⟩⟩
private def st191 : List Step := FivePack.expand cfg 102 [812623625,253951,362203,429823,470947,524287,574801,730111,2620927,2991103,0,1572638722,2620927,4194271,2054806529,4194271,2483008256,1744816640,1476996357,524287,2620927,3438583,4194271,5200903,16750685961,5200903,8126401,16249951,16777183,20312191,32251903,32505793,33292033,33548287,143066551298,67108351,260046847,415816955139,260046847,536866807,1289823943,690684425474,536866807,2147483647,1039374138113,2147483647,1477468748800,790273981952,523982003457,1289823943,474655210752,330194929408,166429981952,33787276548,16252801,16777183,33548287,66572383,107900298754,33548287,66572383,2118401087747,2147483647,4261412863,6987202687,3676492003330,4261412863,6987202687,4909147618048,3577447775744,2522756414720,1788723887872,176816249088,101652338946,33548287,66572383,921416434178,2064105853,2147483647,858668034561,2147483647,1271310318848,1271310318849,4261412863,1295469510144,160838877184,49919850752,34085060096,20539937795,16777183,33292033,67108351,34359670786,33292033,67108351,42081129472,39728143616,21306900992,21474672128,23085403654,20312191,32251903,33292033,33548287,66572383,67108351,30224539908,33292033,33548287,66572383,67108351,34091041793,33548287,57434667008,42405034497,67108351,52612946944,27694111233,67108351,33285742080,34359475712,25285491714,33548287,67108351,32743128065,67108351,39728143616,27917073920,26100953601,33548287,32743128064,29522492417,67108351,32212008448,21303162369,67108351,21474672128,24695873024,18849713156,33292033,33548287,66572383,67108351,19708883201,33548287,24691538944,23081221121,67108351,24695873024,17042530048,19327204864,17545035010,33548287,67108351,21470903553,67108351,21474672128,17179737856,17683151108,33292033,33548287,66572383,67108351,16512848129,33548287,21470903552,21470903553,67108351,21474672128,17042530048,17179737856,17045520897,33548287,19860585728,19860585729,67108351,20400938496,1803197442,3438583,4194271,2200692994,4194271,8126401,2684333312,2080358656,2080358400,1705537026,4194271,5200903,1946141697,5200903,1581074176,1331431168,1610599937,5200903,1331431168,1331431168,0,0,0,0,0,765722368] [root191]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done191 : ¬Viable cfg root191 :=
  close_chunk cfg root191 st191 [root178,root185,root187,root188,root189,root190] (by decide +kernel)
    (closed_cons done178 (closed_cons done185 (closed_cons done187 (closed_cons done188 (closed_cons done189 (closed_cons done190 (closed_nil _)))))))
private def root192 : St := ⟨470947,[31,73,127,16381,470947],0,⟨3181053848163830406547774208212992000,1593087627548403084369523727448511629⟩⟩
private def st192 : List Step := FivePack.expand cfg 8 [278800386,524287,574801,385874946,574801,1048573,340281858,1048573,1149601,352320257,1149601,386265856,349478656,419428864,147149056] [root192]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done192 : ¬Viable cfg root192 :=
  close_chunk cfg root192 st192 [] (by decide +kernel)
    (closed_nil _)
private def root193 : St := ⟨524287,[23,31,73,127,5119,16381,524287],0,⟨3541342908232157937156797447012352000,1773522568323971928677419086421185009⟩⟩
private def st193 : List Step := FivePack.expand cfg 8 [360709123,574801,730111,1048573,312691458,1048573,1149601,318766081,1149601,331085056,312691456,350453249,1048573,385874688,385874688] [root193]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done193 : ¬Viable cfg root193 :=
  close_chunk cfg root193 st193 [] (by decide +kernel)
    (closed_nil _)
private def root194 : St := ⟨16381,[23,31,73,127,5119,16381],0,⟨6754575554336849092782587904000,3382732298004665247617085845007⟩⟩
private def st194 : List Step := FivePack.expand cfg 96 [259616778,94207,131071,149503,253951,362203,429823,470947,524287,574801,730111,2141612034,2620927,5200903,3019307776,1913932032,0,581774853,253951,362203,470947,524287,730111,2158860037,2620927,2991103,5200903,7535167,8126431,3019307778,2991103,8126431,3780753921,8126431,4420778241,16252861,4420777984,3120549376,2345024513,8126431,2470434816,1997146624,1929002752,2210388992,827532802,524287,2620927,3677922561,2620927,7797957377,16777183,9932092161,33548287,9661906432,838696448,806260993,524287,2306477825,1048573,7724714242,16249951,29198713,7279977984,7474870528,1073739780,730111,1048573,2620927,2991103,1495267331,1048573,2620927,5200903,2785009666,2620927,5200903,4193483008,2662862336,1803197440,1331431168,1442836227,2620927,2991103,5200903,1677393154,2991103,5795263,1770732800,1483587328,1387871744,1331431168,1132240385,2991103,1005010432,957152768,642497536,377878788,429823,470947,507901,524287,447015682,507901,524287,698871554,524287,2620927,1644163844,1048573,2620927,3438583,5200903,3288324867,2620927,3438583,5200903,5367658497,3438583,9958136065,33548287,10198679040,4731490049,5200903,5325724672,3328577792,2054806529,3438583,2530796800,1870588929,5200903,1581074176,1331431168,670957312,838859010,1048573,2620927,1073738754,2620927,3438583,1174175233,3438583,1320415744,1100346368,838696448,437038594,507901,524287,641986561,524287,1518334977,1048573,2785009664,780138753,1048573,1023407104,520090625,524287,897579011,1048573,2620927,2991103,1090515714,2620927,2991103,1216110081,2991103,1100725760,1005010432,880631297,2991103,765722368,765722368,603978497,1048573,721417985,2620927,712891904,231809793,524287,360709121,1048573,385874688,275086593,524287,411040769,1048573,436206080,0,0,183936256,221953536] [root194]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done194 : ¬Viable cfg root194 :=
  close_chunk cfg root194 st194 [root191,root192,root193] (by decide +kernel)
    (closed_cons done191 (closed_cons done192 (closed_cons done193 (closed_nil _))))
private def root195 : St := ⟨1048573,[5119,8191,18541,94207,253951,1048573],0,⟨100553257173031759671603202547208711496388321476608000,50357160673377119889886488298043234751571698750348189⟩⟩
private def st195 : List Step := FivePack.expand cfg 12 [1795156738,2373247,2620927,2316289027,2620927,4746493,8126431,3312851458,4746493,8126431,4176913665,8126431,4810846977,16252861,5200915456,3640641024,2809923585,8126431,2860503552,2340411904,2306415617,8126431,2340411904] [root195]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done195 : ¬Viable cfg root195 :=
  close_chunk cfg root195 st195 [] (by decide +kernel)
    (closed_nil _)
private def root196 : St := ⟨524287,[5119,8191,18541,94207,253951,524287],0,⟨95895241702571072400806430969305658443169792000,48024468180448209032548509543964258808467983393⟩⟩
private def st196 : List Step := FivePack.expand cfg 94 [1140848388,1048447,1048573,2373247,2620927,1794940932,1048573,2096893,2373247,2620927,3809797637,2096893,2373247,2620927,8126431,9492991,9057194499,8126431,9492991,32505727,13912449538,9492991,16252861,27491701762,16252861,65011447,55681652480,30165311232,20543616000,13062355457,32505727,14562565632,9361649152,7805334531,2620927,4746493,8126431,166864579584,16410728706,8126431,32505727,46091068162,16252861,65011447,555318264835,607551103,2147477503,2147483647,631853146882,2147477503,2147483647,652833160705,2147483647,858993458688,790273981952,584113880577,2147483647,584115551744,584115551744,60330622720,20803665152,11181968897,16252861,14302517504,7590204418,8126431,9492991,10271808514,9492991,16252861,15188785409,16252861,20543616000,12742242816,9265159169,32505727,9361649152,4420778242,9492991,16252861,5619850497,16252861,5460961024,4680823808,4252859904,2415620611,2373247,2620927,8126431,3531391235,2620927,4746493,8126431,6332159491,4746493,8126431,16777183,11467526915,8126431,16777183,32505727,19633457155,16252861,16777183,65011447,31465538817,16777183,80107915520,30601581569,65011447,35366226944,19763479552,13958616065,32505727,15602748928,11442015744,8321465346,16252861,16777183,10401830913,16777183,12348006400,9932092160,6979308032,4632577026,8126431,16777183,5981052930,16252861,16777183,6241098497,16777183,6979308032,6174003200,4831828480,4160732673,16252861,4160732416,3606395394,8126431,9492991,3900686849,9492991,4404747778,16252861,16777183,4680823809,16777183,4563393536,4563393536,3645308416,2470434817,9492991,2582093312,2316289027,2620927,4746493,8126431,3312851458,4746493,8126431,4176913665,8126431,4810846978,16252861,16777183,5200915457,16777183,5368698368,5100263424,3640641024,2809923585,8126431,2860503552,2340411904,2306415617,8126431,2340411904,0,1404962050,2620927,4746493,1677393153,4746493,1746709248,1366989824,1341914624] [root196]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done196 : ¬Viable cfg root196 :=
  close_chunk cfg root196 st196 [root195] (by decide +kernel)
    (closed_cons done195 (closed_nil _))
private def root197 : St := ⟨253951,[5119,8191,18541,94207,253951],0,⟨182905658154623169709790098131762806784000,91599578437856000687693018411603298972639⟩⟩
private def st197 : List Step := FivePack.expand cfg 61 [552597252,262111,507901,524287,1048447,3228046340,2373247,2620927,8126431,9492991,6616438531,2620927,4746493,8126431,145674365952,13924534018,8126431,32505727,39239326722,16252861,65011447,509127069185,607551103,592969876481,2147483647,721554505216,50968974080,16122840576,9361648385,16252861,11962105600,6332159490,8126431,9492991,8321465346,9492991,16252861,13062355457,16252861,18723295744,10401830912,7898168320,3640641025,9492991,4252859905,16252861,4420777984,3493420544,983296260,524287,1048447,2373247,2620927,4116984579,2373247,2620927,9492991,9213815554,4746493,16777183,24183245057,16777183,44560197888,11542701568,8248771330,9492991,16777183,11999140353,16777183,14763920896,9932092160,4708523521,16777183,4831828480,1560088835,2096893,2373247,2620927,2147218434,2373247,2620927,3265587714,2620927,4746493,6332159489,4746493,11467526912,4404745472,3019307777,9492991,3189644800,2088457218,2620927,4746493,3019307777,4746493,3721250304,2354260480,1929001984,1139158529,2620927,1425784065,4746493,1442933760,1090305536,0,721331203,2096893,2373247,2620927,771656450,2373247,2620927,835382785,2620927,922566144,796761600,721466881,2620927,754826752,712891904] [root197]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done197 : ¬Viable cfg root197 :=
  close_chunk cfg root197 st197 [root196] (by decide +kernel)
    (closed_cons done196 (closed_nil _))
private def root198 : St := ⟨94207,[31,5119,8191,18541,94207],0,⟨720237124159774956329503599624192000,360697845008903295075400445013421089⟩⟩
private def st198 : List Step := FivePack.expand cfg 86 [309708037,131071,253951,262111,524287,1048447,3313977349,2373247,2620927,4194271,8126401,9492991,6303343877,2620927,4194271,4746493,8126401,20312191,21870978306,8126401,67108351,142444995840,23622139392,11139983619,4746493,20312191,33554167,41356532994,20312191,33554167,99861318400,68718934017,260046847,70732742144,11049831681,33554167,11811066624,11811066624,10328368642,8126401,20312191,13912398337,16252801,20543540224,9749851648,6761165569,16252801,7541299456,5199920896,5703137027,4194271,8126401,9492991,10133358594,9492991,33554167,14125570305,33554167,16106000128,9663599872,5981030914,9492991,16252801,7898168321,16252801,9621657856,6501120256,6986841088,4362041601,9492991,5164186880,2990515457,9492991,3189644800,3493420544,0,570353410,524221,524287,956178947,524287,2373247,2620927,3316385795,2373247,2620927,9492991,6303343876,2620927,4746493,16777183,20312191,21976372994,16777183,32505793,40533673984,23924263424,10328368643,16777183,20312191,32505793,12348006401,20312191,12999802112,9749851648,8321483008,6442438145,20312191,5199920896,5199920896,5703137026,9492991,16777183,6986841089,16777183,7784612864,5905568256,3493420544,1025242625,2620927,1258044929,4746493,1291045888,1006435840,1140848387,1048573,2373247,2620927,1677716738,2373247,2620927,2088457218,2620927,4746493,3019307777,4746493,3493418752,2430204416,2054806528,1291046146,2620927,4746493,1551588609,4746493,1594821376,1291045888,1258044928,461372418,1048447,1048573,570354946,1048573,2096893,671086595,2096893,2373247,2620927,704555778,2373247,2620927,721466881,2620927,712891904,712891904,683494913,2620927,670957312,670957312,570354688,570423552,318727680] [root198]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done198 : ¬Viable cfg root198 :=
  close_chunk cfg root198 st198 [root197] (by decide +kernel)
    (closed_cons done197 (closed_nil _))
private def root199 : St := ⟨4746493,[23,5119,131071,253951,262111,1048573,4746493],0,⟨413067712284120693147752574349119249083096144492710126435417265799168000,206864375506814367719595247675645072188956280309124366707516504151781577⟩⟩
private def st199 : List Step := FivePack.expand cfg 26 [11467526916,7535167,8126431,12058531,32505727,18204963332,8126431,15070333,32505727,67108351,52802092546,65011447,67108351,74893186817,67108351,114889496576,77308820225,260045791,74893187584,27488287234,32505727,67108351,37446597377,67108351,46170545152,30064541184,20803665153,67108351,21474672128,17179737856,19633457156,12058531,16252861,65011447,67108351,29133410562,16252861,65011447,65818512128,33285860864,27824897793,67108351,31138274816,19763479553,67108351,20400938496,19327204864,13891427585,32505727,15082657280,12482199040] [root199]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done199 : ¬Viable cfg root199 :=
  close_chunk cfg root199 st199 [] (by decide +kernel)
    (closed_nil _)
private def root200 : St := ⟨2373247,[23,5119,131071,253951,262111,1048573,2373247],0,⟨87025857882496152559710930709934374526354851495168881796841472000,43582572544995719517461681219301297229123961693217364211327500989⟩⟩
private def st200 : List Step := FivePack.expand cfg 92 [6872923142,2620927,4194271,4746493,7535167,8126431,12058531,25059700740,8126431,12058531,32505727,67108351,181542920707,65011447,67108351,260045791,617249218307,2080366303,2147477503,2147483647,632431355906,2147477503,2147483647,652833160705,2147483647,858993458689,3086984191,790267952896,790273981953,3086984191,790267952896,652833160705,2147483647,790273981953,3086984191,790267952896,755914243584,570447681028,260045791,536866807,2147477503,2147483647,1450226024451,536866807,2147477503,2147483647,5732902806019,2147477503,2147483647,8321465311,21904210281474,8321465311,23924212771,80514303244801,66571722487,121426821816064,27560693112064,25587012595458,8321465311,23924212771,94049316518657,66571722487,144860068131585,549686607871,140719771614976,30240204942336,7322889473537,16642930621,7988606697984,1786701282305,2147483647,2714419329537,8321465311,2796012344320,2095944039424,858986891010,2147477503,2147483647,893350641153,2147483647,1168231103744,1030792150528,584113880577,2147483647,687194766848,687194766848,228840295936,51102747393,32505727,110316873216,33285864449,67108351,39728143616,27917073920,13153233669,4746493,7535167,8126431,32505727,33554167,50249255682,32505727,33554167,86335210753,33554167,238450335489,607551103,262462076416,81066867200,20013403396,8126431,15070333,32505727,33554167,106656559875,33554167,65011447,260045791,1694731461123,1073733343,2147477503,2147483647,3411993699330,2147477503,2147483647,6915896157952,7974428264192,2233376602881,2147483647,3917010171904,2714419329536,203875897600,112339781632,36409924354,32505727,33554167,55649804289,33554167,121498536192,53686667008,25484489729,33554167,34359467008,26306466560,23534144003,16252861,33554167,65011447,35366225409,33554167,49928600320,27917066753,65011447,30165311232,23924212224,14042473985,33554167,15569133312,13958533376,0,7836573442,8126431,15070333,12092129026,15070333,16252861,15432020993,16252861,22363936513,67108351,23622139392,15082654976,9645012993,32505727,9881740800,9361648386,12058531,16252861,10032697601,16252861,11962105600,11181968128,7138650112] [root200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done200 : ¬Viable cfg root200 :=
  close_chunk cfg root200 st200 [root199] (by decide +kernel)
    (closed_cons done199 (closed_nil _))
private def root201 : St := ⟨1048573,[23,5119,18541,131071,253951,262111,1048573],0,⟨36669517000539409517973229392770740574248814913219723264000,18364111508408403978794319014961905452371355233238413115587⟩⟩
private def st201 : List Step := FivePack.expand cfg 84 [3817552135,2373247,2620927,4194271,7535167,8126431,9492991,12058531,0,6961181956,4194271,8126431,9492991,12058531,11139983620,8126431,9492991,32505727,33554167,17683113732,9492991,16252861,33554167,65011447,39011591427,16252861,33554167,65011447,103337051905,33554167,545244438529,1073733343,584110938370,2147477503,2147483647,584113880577,2147483647,652835028480,652835028480,53686667009,65011447,74893186816,44727875328,26004577537,33554167,32748866816,21474666753,65011447,21843845888,18723296512,16252000258,32505727,33554167,19243390209,33554167,23085266688,19864066560,11962107393,33554167,12884800000,11811066624,8321465347,9492991,12058531,16252861,10935925506,12058531,16252861,12347935745,16252861,16642929664,13522380288,8875078657,16252861,10401830912,9621693440,7898168321,12058531,8296269056,6559840768,5301558275,7535167,8126431,9492991,5545882627,8126431,9492991,15070333,7151259139,9492991,15070333,16252861,9265159171,15070333,16252861,33554167,11091764994,16252861,33554167,14302517505,33554167,16106000128,11811066624,11181968129,33554167,11811066624,9126733312,8198260993,16252861,9621693441,33554167,10200466432,7801373184,6986841089,15070333,7716010496,5787007744,6371121666,9492991,16252861,7898168321,16252861,8841556225,33554167,8589866752,6761189888,6075514112,3858005507,8126431,9492991,15070333,4810846979,9492991,15070333,16252861,5619850498,15070333,16252861,5787007745,16252861,6241098496,5721006848,4822506497,16252861,4940869632,4680823808,4252859905,15070333,4581381120,3858005248,4420778243,9492991,12058531,16252861,5164186882,12058531,16252861,4630475777,16252861,4940869632,5200915456,3858729728,4420777984,4252859905,12058531,3665793280,3472856832] [root201]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done201 : ¬Viable cfg root201 :=
  close_chunk cfg root201 st201 [root200] (by decide +kernel)
    (closed_cons done200 (closed_nil _))
private def root202 : St := ⟨524287,[23,5119,18541,131071,253951,262111,524287],0,⟨34970843260026864597036765543271853559451993767936000,17513431595519247566735285969562353267127186407849919⟩⟩
private def st202 : List Step := FivePack.expand cfg 57 [1902272516,1048573,2373247,2620927,4194271,0,2430204933,2620927,4194271,4746493,7535167,8126431,3312851460,4194271,4746493,8126431,12058531,4294933506,4746493,8126431,5999566850,8126431,16777183,7151259138,16252861,16777183,7801373185,16777183,9126787329,33554167,9126733312,7784612864,5905568256,5200915714,16252861,16777183,5200915457,16777183,5368698368,5100263424,4176913666,8126431,12058531,4810846979,12058531,16252861,16777183,4437539074,16252861,16777183,4420777985,16777183,4563393536,4294958848,4940869633,16777183,5100263424,4831828480,3665793280,3640641025,12058531,3086983936,3086983936,3086983171,4746493,7535167,8126431,3493418754,7535167,8126431,3375754753,8126431,4030709761,15070333,4099130368,4030709760,2652378625,8126431,2860503552,3120549376,3037755394,7535167,8126431,2652378625,8126431,2730480640,3120549377,12058531,3086983936,2170127873,8126431,2210388992,2600457728,2432220163,4194271,8126431,9492991,2885658114,8126431,9492991,2990526465,9492991,3189644800,2885869056,2470434817,9492991,2430205696,2430205696,2281683202,7535167,8126431,1929002752,2210388992] [root202]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done202 : ¬Viable cfg root202 :=
  close_chunk cfg root202 st202 [root201] (by decide +kernel)
    (closed_cons done201 (closed_nil _))
private def root203 : St := ⟨262111,[23,5119,18541,131071,253951,262111],0,⟨66701590080312470621179133497756678694633472000,33404283523183385372392002795343682500476239937⟩⟩
private def st203 : List Step := FivePack.expand cfg 68 [823475974,470947,507901,524221,524287,2373247,2620927,1576396802,2373247,4194271,2088457219,4194271,4746493,8126431,2684333314,4746493,8126431,3265586945,8126431,3640641024,2730480640,2582092033,8126431,2600457728,2080366336,1744816640,1704952067,2373247,2620927,4194271,2202373124,2620927,4194271,4746493,7535167,3019307778,4194271,4746493,3892283393,4746493,5467959808,3949082113,12058531,3279920384,2684333314,4746493,7535167,3265586945,7535167,3014066688,2290690560,2582092033,7535167,2170127872,1929002752,2180611073,4194271,2684333313,9492991,2582093312,1946141697,7535167,1929002752,1649968643,2373247,2620927,4194271,2088457221,2620927,4194271,4746493,7535167,8126431,3019307779,4194271,4746493,8126431,3690958338,4746493,8126431,4860408833,8126431,5981052929,16252861,6501144064,4420778241,16252861,4420777984,3493418754,8126431,12058531,4030709761,12058531,3279920384,3086983936,3120549377,12058531,3086983936,2483008259,4746493,7535167,8126431,3037755394,7535167,8126431,2772941313,8126431,2990526464,3380595200,2170127873,8126431,2210388992,2600457728,2430204418,7535167,8126431,2049565184,2600457728,1929002752,2080366336,2054806529,4194271,2483008258,8126431,9492991,2600457729,9492991,2582093312,2430205696,1811924992,0,873354753,2620927,964500992,880631296] [root203]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done203 : ¬Viable cfg root203 :=
  close_chunk cfg root203 st203 [root202] (by decide +kernel)
    (closed_cons done202 (closed_nil _))
private def root204 : St := ⟨524287,[8191,18541,131071,253951,470947,524287],0,⟨62833631011259048911325199376880085193035029151744000,31467195461522038692810613524451402589337139827087363⟩⟩
private def st204 : List Step := FivePack.expand cfg 59 [897579011,1048447,1048573,2373247,1207810820,1048573,2096893,2373247,4194271,1912596995,2096893,2373247,4194271,2650472452,2373247,4194271,8126431,9492991,4062998531,4194271,4746493,8126431,5771316738,4746493,8126431,9189210371,8126431,32505727,33554167,14822609922,16252861,33554167,20543616001,33554167,26306466560,16642866688,9361649153,33554167,9663599872,9663599872,7541327873,16252861,8841556225,33554167,8589866752,5467959809,8126431,7151259137,16252861,7801373184,4810846977,16252861,4940869632,3288308226,8126431,9492991,3640641025,9492991,4100972032,3493420544,2730480641,9492991,2733981184,2582093312,2468176643,4194271,4746493,8126431,3086983170,4746493,8126431,3949082113,8126431,4810846977,16252861,4680823808,3380595200,3037755393,8126431,3250572288,2600457728,2147466753,8126431,2210388992,1442662146,2373247,4194271,1860625410,4194271,4746493,2080358401,4746493,2430204417,8126431,2470434816,1974540800,1543491584,1404962050,4194271,4746493,1476383233,4746493,1594821376,1442933760,1207949824,1207955970,2373247,4194271,1404962050,4194271,4746493,1476383233,4746493,1594821376,1442933760,1207949824,949298688] [root204]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done204 : ¬Viable cfg root204 :=
  close_chunk cfg root204 st204 [] (by decide +kernel)
    (closed_nil _)
private def root205 : St := ⟨470947,[8191,18541,131071,253951,470947],0,⟨119845640203970048735285185579071207414693888000,60019026719186321028006823599386218978035197949⟩⟩
private def st205 : List Step := FivePack.expand cfg 57 [482249731,507901,524287,1048447,755756547,524287,1048447,2373247,1931286788,1048447,1048573,2373247,4194271,4680633605,2096893,2373247,4194271,9492991,16777183,16240424962,9492991,16777183,35734842114,16777183,67108351,119917373185,67108351,254764721921,536866807,317825149440,42949344512,24964448001,67108351,25769606656,12613079811,4194271,4746493,16777183,354151813632,88961745665,67108351,146027771649,536866807,146027771392,16374530560,7180591618,9492991,16777183,9720822786,16777183,33554167,12348006401,33554167,12884800000,9663599872,8321482752,5619850497,16777183,5905568256,4831828480,4679833859,2373247,4194271,9492991,12607268610,4194271,4746493,350220588800,88693880321,67108351,146027771649,536866807,146027771392,7180591617,9492991,9720822785,33554167,9663599872,5619850496,2733980418,4194271,4746493,3288308225,4746493,4176913664,3265586944,2281683200,1023284226,2096893,2373247,1241360386,2373247,4194271,1632793602,4194271,4746493,1744816641,4746493,1974540800,1670765312,1275058176,1215102466,4194271,4746493,1275058177,4746493,1291045888,1215102208,797410816,0,570354945,2096893,570354688] [root205]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done205 : ¬Viable cfg root205 :=
  close_chunk cfg root205 st205 [root204] (by decide +kernel)
    (closed_cons done204 (closed_nil _))
private def root206 : St := ⟨1048573,[23,5119,8191,18541,131071,507901,1048573],0,⟨71055583199578680766228326650618989894175473049895174144000,35584735471735779075405509200369945332950023823178055327017⟩⟩
private def st206 : List Step := FivePack.expand cfg 12 [1325395971,2373247,2620927,4194271,1518877955,2620927,4194271,4746493,1803197442,4194271,4746493,2080358401,4746493,2354260480,1974540800,1677708289,4746493,1746709248,1594821376,1551588609,4194271,1610599936,1342166528] [root206]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done206 : ¬Viable cfg root206 :=
  close_chunk cfg root206 st206 [] (by decide +kernel)
    (closed_nil _)
private def root207 : St := ⟨524287,[23,5119,8191,18541,131071,507901,524287],0,⟨67764013984305047394106974472587523526403928621056000,33936345368167766169265763280544077840026420500220829⟩⟩
private def st207 : List Step := FivePack.expand cfg 95 [1015019524,1048447,1048573,2373247,2620927,1325236741,1048573,2096893,2373247,2620927,4194271,2030037253,2096893,2373247,2620927,4194271,7535167,2650472453,2373247,2620927,4194271,7535167,9492991,4062998533,2620927,4194271,4746493,7535167,12058531,6961181955,4194271,4746493,12058531,12146608642,4746493,33554167,32638160641,33554167,46170533632,11811066624,10328368641,12058531,11769126144,6559840768,5301558274,4746493,7535167,7594388737,7535167,8680512258,15070333,33554167,11091764993,33554167,11274199808,8589866752,5545882625,15070333,6028132864,4936352514,7535167,12058531,5184194561,15070333,5545882368,4630475776,3858005505,15070333,3858005248,3472856832,3899939075,4194271,9492991,12058531,4831800065,9492991,6075514112,4100972033,12058531,3472856832,3279920384,3288308226,7535167,9492991,3014066689,9492991,3189644800,3493420544,2411253248,2733981184,2733980420,2620927,4194271,4746493,7535167,3606395395,4194271,4746493,12058531,4831800065,4746493,6531174144,4404745473,12058531,4051666176,3086983936,3086983170,4746493,7535167,3721250305,7535167,3737442816,2893504000,3037755393,7535167,2772941312,2290690560,2558024706,4194271,9492991,3086983169,9492991,3189644800,2582093312,2281683201,7535167,1929002752,1929002752,1643963907,2373247,2620927,4194271,1974541316,2620927,4194271,4746493,7535167,2432220162,4194271,4746493,2885658113,4746493,3493418752,2809923584,2281683202,4746493,7535167,2582092033,7535167,2170127872,1929002752,2126428673,7535167,1929002752,1929002752,1929001985,4194271,2147466752,1677708288,1518877955,2620927,4194271,4746493,1803197442,4194271,4746493,2080358401,4746493,2354260480,1974540800,1677708289,4746493,1746709248,1594821376,1551588609,4194271,1610599936,1342166528,0,1063214593,2620927,1216110082,4194271,4746493,1275058177,4746493,1291045888,1215102208,1048370688] [root207]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done207 : ¬Viable cfg root207 :=
  close_chunk cfg root207 st207 [root206] (by decide +kernel)
    (closed_cons done206 (closed_nil _))
private def root208 : St := ⟨507901,[23,5119,8191,18541,131071,507901],0,⟨129249599426851362980092953629660651257331712000,64728565400568326449570108128837979656231072867⟩⟩
private def st208 : List Step := FivePack.expand cfg 10 [585101826,524287,1048447,0,671005955,2096893,2373247,2620927,704555778,2373247,2620927,721466881,2620927,754826752,712891904,683494913,2620927,670957312,670957312] [root208]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done208 : ¬Viable cfg root208 :=
  close_chunk cfg root208 st208 [root207] (by decide +kernel)
    (closed_cons done207 (closed_nil _))
private def root209 : St := ⟨253951,[23,5119,8191,18541,131071,253951],0,⟨254477437432519192639707962618104774656000,127443272213617075866300928977966138393567⟩⟩
private def st209 : List Step := FivePack.expand cfg 36 [406321413,262111,470947,507901,524287,1048447,0,0,0,662698499,1048447,1048573,2373247,771656708,1048573,2096893,2373247,2620927,973075715,2096893,2373247,2620927,1140709635,2373247,2620927,4194271,1291046147,2620927,4194271,4746493,1425784066,4194271,4746493,1543491585,4746493,1594821376,1518877696,1275058177,4746493,1291045888,1291045888,1216110081,4194271,1275058176,1140841472,1063214593,2620927,1174175233,4194271,1207949824,1048370688,838756866,2373247,2620927,873354753,2620927,964500992,880631296,797410817,2620927,838696448,796761600,771749634,2373247,2620927,797410817,2620927,838696448,796761600,645522944,452929024] [root209]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done209 : ¬Viable cfg root209 :=
  close_chunk cfg root209 st209 [root203,root205,root208] (by decide +kernel)
    (closed_cons done203 (closed_cons done205 (closed_cons done208 (closed_nil _))))
private def root210 : St := ⟨524287,[23,31,5119,18541,131071,262111,524287],0,⟨137706508552903165153402082059884756014727168000,68963822137023471326103405655273471130758242369⟩⟩
private def st210 : List Step := FivePack.expand cfg 15 [662698499,730111,1048573,2373247,712588291,1048573,2373247,2620927,922744066,2373247,2620927,987270657,2620927,1090305537,4194271,1073733376,964500992,721466881,2620927,754826752,712891904,771749634,2373247,2620927,797410817,2620927,796761600,754826752,645522944] [root210]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done210 : ¬Viable cfg root210 :=
  close_chunk cfg root210 st210 [] (by decide +kernel)
    (closed_nil _)
private def root211 : St := ⟨262111,[23,31,5119,18541,131071,262111],0,⟨262654320817762689883045353050012123136000,131538302755978064163527620664394637156287⟩⟩
private def st211 : List Step := FivePack.expand cfg 87 [419377412,470947,524221,524287,730111,459644162,524221,524287,721327874,524287,2373247,1734825731,1048573,2373247,4194271,3672155652,2373247,4194271,8126401,9492991,7442502403,4194271,4746493,8126401,16147505410,29198713,33554167,17285637889,33554167,19864066560,19864066560,14885001986,8126401,29198713,26857463809,16252801,71083377920,13548202496,8321434625,16252801,10401792512,5301558273,9492991,6075514112,3380582657,9492991,3949084160,4100972032,2316289027,4194271,4746493,8126401,2684333313,4746493,3493418752,2809923585,8126401,2210381056,2080358656,1946141696,721466880,838859010,1048573,2373247,1207955970,2373247,4194271,1404962050,4194271,4746493,1409274881,4746493,1442933760,1366989824,1140841472,911326720,536802306,524287,730111,956299268,730111,1048573,2373247,2620927,1249949700,1048573,2373247,2620927,4194271,1912596995,2373247,2620927,4194271,2733980419,2620927,4194271,4746493,3899939074,4194271,4746493,5771316737,4746493,9189210370,23363551,33554167,9719237121,33554167,10200466432,9126733312,5467959808,3288308225,4746493,4176913664,3265586944,2558024706,4194271,9492991,3288308225,9492991,3341532672,2582093312,2281683200,1518877955,2620927,4194271,4746493,1803197442,4194271,4746493,2013250049,4746493,2354260480,1974540800,1543491585,4746493,1670765312,1518877696,1425784065,4194271,1543491584,1275058176,1207955971,2373247,2620927,4194271,1404962051,2620927,4194271,4746493,1677393154,4194271,4746493,1811924993,4746493,2050484736,1822653184,1543491585,4746493,1594821376,1442933760,1425784065,4194271,1476383232,1275058176,1025242625,2620927,1132240385,4194271,1140841472,1006435840,607452160,0,432225536] [root211]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done211 : ¬Viable cfg root211 :=
  close_chunk cfg root211 st211 [root210] (by decide +kernel)
    (closed_cons done210 (closed_nil _))
private def root212 : St := ⟨131071,[23,31,5119,8191,18541,131071],0,⟨1002069042309252113154091964694528000,501841978230513271718957314513296417⟩⟩
private def st212 : List Step := FivePack.expand cfg 20 [268433414,253951,262111,470947,524287,730111,1048447,0,0,278800386,524287,1048447,411040770,1048447,1048573,469704193,1048573,570423553,2096893,570354688,469760512,285177344,385874947,730111,1048447,1048573,373816834,1048447,1048573,402603521,1048573,469760512,402651904,402603521,1048573,452983296,402651904,233635328,268402432] [root212]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done212 : ¬Viable cfg root212 :=
  close_chunk cfg root212 st212 [root209,root211] (by decide +kernel)
    (closed_cons done209 (closed_cons done211 (closed_nil _)))
private def root213 : St := ⟨253951,[23,5119,8191,18541,253951],0,⟨1941508769474175969236053181595648000,972322422302546527197480212846214177⟩⟩
private def st213 : List Step := FivePack.expand cfg 45 [174717956,262111,470947,507901,524287,230657540,470947,507901,524221,524287,218519299,507901,524221,524287,300677122,524221,524287,385826561,524287,780138754,1048573,2373247,1023407105,2373247,1215102465,4746493,1215102208,797410816,486538241,1048573,620754945,2373247,607551232,285176065,524287,486538241,1048573,570423552,360709121,1048573,385874688,276297986,524221,524287,360663809,524287,545258241,1048573,671086594,2373247,2620927,683494913,2620927,670957312,670957312,411040769,1048573,452983296,285176065,524287,411040769,1048573,452983296,335543553,1048573,352320256,143167746,507901,524287,146275329,524287,285211906,1048447,1048573,285177345,1048573,285211648,285211648,218103296,186907393,524287,285211906,1048447,1048573,285177345,1048573,285211648,285211648,226491904] [root213]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done213 : ¬Viable cfg root213 :=
  close_chunk cfg root213 st213 [] (by decide +kernel)
    (closed_nil _)
private def root214 : St := ⟨18541,[23,31,5119,8191,18541],0,⟨7645180071329132943375335424000,3828779655534124800443708482527⟩⟩
private def st214 : List Step := FivePack.expand cfg 85 [138398727,63487,94207,131071,253951,262111,470947,524287,772213253,470947,524287,1048447,2373247,2620927,1653400834,1048447,2373247,6006373633,9492991,8353831936,2316289025,4746493,3037755392,2046857733,1048447,1048573,2373247,2620927,7535167,5422692614,2096893,2373247,2620927,7535167,9492991,16777183,30922665985,16777183,80747171329,151887871,89917619457,303775741,97208237056,19981306114,7535167,16777183,119493587712,32480626176,15937719554,9492991,16777183,34301329665,16777183,106095914496,23085403648,5907570691,9492991,15070333,16777183,7898168322,15070333,16777183,9645012993,16777183,12348006400,9932092160,6751508993,16777183,8053047808,6442438144,6531177473,16777183,7516177920,5637133312,5421617156,2373247,2620927,7535167,9492991,19966726913,7535167,118931161344,15928440065,9492991,34258382080,5907570690,9492991,15070333,7898168321,15070333,9645012992,6751508992,6531177472,2999783939,2620927,4746493,7535167,4487026690,4746493,16777183,5999566849,16777183,6442438144,4294958848,3493418753,7535167,3255192064,2531815936,2683829249,9492991,2733981184,1929002752,1073609731,2096893,2373247,2620927,1342011394,2373247,2620927,1632793602,2620927,4746493,2180611073,4746493,2582092032,1822653184,1677393152,1291046146,2620927,4746493,1551588609,4746493,1670765312,1291045888,1216110080,797410817,2620927,838696448,796761600,0,0,0,167750915,470947,524221,524287,143167746,524221,524287,142587905,524287,285211905,1048573,285211648,218103296,184525569,524287,268434946,730111,1048573,210271744,268434688,226491905,730111,186908416,135632641,524287,142605824,167771648] [root214]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done214 : ¬Viable cfg root214 :=
  close_chunk cfg root214 st214 [root198,root212,root213] (by decide +kernel)
    (closed_cons done198 (closed_cons done212 (closed_cons done213 (closed_nil _))))
private def root215 : St := ⟨131071,[23,31,73,127,5119,8191,131071],0,⟨54043201505191031881894723584000,27066607962381385670619562834437⟩⟩
private def st215 : List Step := FivePack.expand cfg 2 [58719745,149503,64585216] [root215]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done215 : ¬Viable cfg root215 :=
  close_chunk cfg root215 st215 [] (by decide +kernel)
    (closed_nil _)
private def root216 : St := ⟨8191,[23,31,73,127,5119,8191],0,⟨412316906014946227126272000,206503406263638681864177147⟩⟩
private def st216 : List Step := FivePack.expand cfg 99 [46163209,16381,18541,26863,45631,63487,74167,94207,131071,149503,0,0,80667908,63487,131071,253951,262111,138147587,131071,262111,524287,253753346,262111,524287,360664578,524221,524287,461314305,524287,780138754,1048573,2620927,922744065,2620927,1006435840,754826752,536869889,1048573,620754944,360709122,1048447,1048573,369053185,1048573,385874688,369097472,167750914,524221,524287,167750657,524287,243269120,209714688,159383040,127925250,253951,262111,138149123,262111,507901,524287,155169539,507901,524221,524287,162528258,524221,524287,167750657,524287,234880512,201326080,159363073,524287,201326080,184548864,138148865,524287,159383040,150994432,142588162,524221,524287,142587905,524287,159383040,150994432,85327361,262111,96456704,83875328,57677315,74167,131071,149503,61706753,131071,102759425,262111,113231872,77593858,149503,262111,95681793,262111,100650496,79681536,62193152,58915844,74167,94207,131071,149503,65266690,94207,131071,87424002,131071,262111,136313602,262111,524287,142588162,524221,524287,142587905,524287,184548864,176160256,142605824,96456704,96467969,262111,104844288,73858051,131071,149503,262111,102759426,149503,262111,131562497,262111,142588162,524221,524287,142587905,524287,150994432,150994432,113231872,88505601,262111,92262912,75487744,83885314,149503,262111,95681793,262111,100650496,83875328,64585216,47466754,94207,131071,60292353,131071,83885314,253951,262111,89390593,262111,96456704,88069120,65011200,55770370,131071,149503,71302403,149503,253951,262111,81329410,253951,262111,85327361,262111,92262912,83875328,73137665,262111,75487744,71293952,57409024,0,47840768] [root216]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done216 : ¬Viable cfg root216 :=
  close_chunk cfg root216 st216 [root194,root214,root215] (by decide +kernel)
    (closed_cons done194 (closed_cons done214 (closed_cons done215 (closed_nil _))))
private def root217 : St := ⟨5119,[23,31,73,127,5119],0,⟨50331653566277615616000,25211012851134010726917⟩⟩
private def st217 : List Step := FivePack.expand cfg 38 [14833158,7873,8191,9343,18541,26863,45631,35425540,26863,62983,94207,131071,58898690,62983,131071,135710722,131071,524287,291636225,524287,461372417,1048573,570423552,142605824,109050880,43332099,94207,131071,149503,55770370,131071,149503,90176513,149503,110033920,64585216,62914049,149503,76545536,45448704,36175361,131071,54525441,149503,62193152,41942529,149503,43056640,0,35562244,45631,63487,94207,131071,33584129,131071,44039680,37584130,94207,131071,43712001,131071,60816896,48233984,34668033,131071,44039680,37748224,17206018,45631,63487,13141504,17268224,15902720,11681536] [root217]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done217 : ¬Viable cfg root217 :=
  close_chunk cfg root217 st217 [root216] (by decide +kernel)
    (closed_cons done216 (closed_nil _))
private def root218 : St := ⟨2096893,[23,31,127,11677,131071,524287,2096893],0,⟨829747047772813697580161313963779643599554068086784000,415537573116464710791977840500195436810071990327847613⟩⟩
private def st218 : List Step := FivePack.expand cfg 93 [6072601862,2991103,4194271,5795263,8126401,12058531,16777183,11566126085,4194271,8126401,16777183,23928823,32505793,103190805764,32505793,33554167,95657983,260046847,1360415319042,1530527743,2147483647,2106006174210,2147483647,6125778943,3917010171906,6125778943,12244221943,4802610691073,12244221943,5093596328192,3918151021568,2156274187776,2095944039425,6125778943,2254286650880,1076355908101,520029463,1073733343,1530527743,2147483647,2965397503,2681294091780,1073733343,1530527743,2147483647,6125778943,44837197360896,7876699837698,6125778943,12244221943,14799881926145,12244221943,29582040214016,10187192656384,6219112641537,6125778943,9115159066880,3136398818816,1597715214084,1530527743,2147483647,2965397503,6125778943,2448844388610,2147483647,6125778943,4157528340483,6125778943,11868696703,12244221943,5390685469697,12244221943,5877226532608,3797982944769,12244221943,3918151021568,4505873674752,2646336503296,2473901161218,2965397503,6125778943,2609549802497,6125778943,3038386355712,2646336503296,1613176241409,6125778943,1568199409408,1568199409408,1420329745409,2147483647,2095944039425,6125778943,2156274187776,1477468748801,2965397503,1470837161472,948927200768,153052772610,260046847,520029463,178912230400,133127542528,108179488256,17683048451,16252801,16777183,23928823,31465422595,16777183,23928823,95657983,98559429377,95657983,174480160768,63554953729,95657983,79587441664,32141082112,30601581570,23928823,95657983,57812036097,95657983,74995858432,32141082112,24503114753,95657983,24488443648,14763920897,23928823,18760196865,67108351,19327204864,14165862913,32505793,12482224384,9881761024,10133358598,5795263,16777183,32251903,32505793,33302803,33554167,14001355266,16777183,33554167,19327314689,33554167,24695866625,95657983,26018971136,15569133312,12348006403,32251903,33302803,33554167,10836639233,33554167,11274199808,8525517568,12884800000,8772517377,33554167,8589866752,8841575681,33554167,8589866752,8525517568,10200466432,5934349313,16777183,6710873088,6761165570,16252801,16777183,7281254657,16777183,8589917696,7247742976,5981031169,16777183,6442438144,6442438144] [root218]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done218 : ¬Viable cfg root218 :=
  close_chunk cfg root218 st218 [] (by decide +kernel)
    (closed_nil _)
private def root219 : St := ⟨1048447,[23,31,127,11677,131071,524287,1048447],0,⟨395702905236418101048580097021489709827751936000,198168229431098635358112140438351139905599375041⟩⟩
private def st219 : List Step := FivePack.expand cfg 67 [3539556871,1048573,2096893,2991103,4194271,5795263,8126401,12058531,28100572424,8126401,12058531,32251903,33292033,33302803,65003713,67108351,95657983,557516439813,545736271,1530527743,2064105853,2147477503,2147483647,558833941506,2147477503,2147483647,584113880577,2147483647,824633720320,721554505216,612211097091,2064105853,2147477503,2147483647,561436791810,2147477503,2147483647,584113880577,2147483647,721554505216,652835028480,618473520641,2147483647,824633720320,755914243584,561436791810,2147477503,2147483647,584113880577,2147483647,584115551744,584115551744,584113880578,2147483647,2182945087,687194766849,2182945087,558833942272,558833942272,687194766849,2182945087,558833942272,68543740164,32251903,65003713,95657983,260046847,196393789185,95657983,618829588482,2147477503,2147483647,618473520641,2147483647,858993458688,790273981952,89445108993,95657983,142339078400,93362191361,260046847,99857989120,70732742144,33025948674,67108351,95657983,39728143617,95657983,42854776320,35202137600,32493024003,33302803,65003713,95657983,30905000960,31201782017,95657983,33671609856,33671609856,27707931905,67108351,31138274816,27041544450,67108351,95657983,31138274817,95657983,33671609856,27549498880,32212008449,95657983,33671609856,29080026624,0,4115757570,4194271,8126401,6241074946,16777183,23928823,6710873089,23928823,6891500800,6125778688,4160717313,16252801,4160717056,4294933505,5795263,3987140608,2781726208,3120537856,3086983936] [root219]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done219 : ¬Viable cfg root219 :=
  close_chunk cfg root219 st219 [root218] (by decide +kernel)
    (closed_cons done218 (closed_nil _))
private def root220 : St := ⟨524287,[23,31,127,8191,11677,131071,524287],0,⟨377417769156332122383351484309655519232000,189011203647965643812335902948218784455103⟩⟩
private def st220 : List Step := FivePack.expand cfg 40 [1769992711,723973,730111,1048447,1048573,2991103,4194271,5795263,4788643588,2991103,4194271,12058531,16777183,8285559043,4194271,16777183,23928823,32336133123,16777183,23928823,33554167,128525762560,65829578753,33554167,274657392896,49928600320,9932092161,23928823,11868696064,8805806592,7650350081,16777183,9126787329,33554167,9126733312,4244602624,4831828480,4705210370,4194271,16777183,7650350082,16777183,23363551,8321482753,23363551,9345420289,33554167,9663599872,7850152960,4831828480,0,3539982341,2991103,4194271,5795263,8126401,12058531,4115757570,4194271,8126401,6241074945,23928823,6125778688,4160717313,16252801,4160717056,4294933505,5795263,3987140608,2781726208,3120537856,3086983936,1914305793,4194271,2147466752,2013250049,5795263,1483587328,1483587328] [root220]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done220 : ¬Viable cfg root220 :=
  close_chunk cfg root220 st220 [root219] (by decide +kernel)
    (closed_cons done219 (closed_nil _))
private def root221 : St := ⟨131071,[23,31,127,8191,11677,131071],0,⟨719867265999473805205061882609664000,360510948484256988657616730813883969⟩⟩
private def st221 : List Step := FivePack.expand cfg 74 [795229960,253951,262111,362203,524287,723973,730111,1048447,2991103,588243820806,545736271,1495263487,1530527743,2147205121,2147483647,2182945087,558833941506,2147205121,2147483647,549684510976,721554505216,550256963075,1530527743,2147205121,2147483647,563234209282,2147205121,2147483647,549684510976,721554505216,549684510976,618475290112,587722653186,2147205121,2147483647,584039792897,2147483647,618475290112,755914243584,549684510976,652835028481,2182945087,558833942272,558833942272,24437257990,8126401,12058531,32251903,33292033,33302803,67108351,594736040197,545736271,1530527743,2064105853,2147483647,2182945087,558833941505,2147483647,618475290112,563234209282,2064105853,2147483647,528411098368,687194766848,528411098368,618475290113,2182945087,558833942272,558833942272,58502474242,32251903,95657983,167849287681,95657983,552290653441,2147483647,687194766848,79587441665,260046847,79054241280,26833583106,67108351,95657983,31138274817,95657983,33671609856,27549498880,27698971394,33302803,95657983,22912328192,27549498880,21313793793,67108351,23622139392,26843340289,95657983,27549498880,1839979778,1048447,4194271,9509291776,2281683200,0,1077271555,1048447,2991103,4194271,1677515011,2096893,2991103,4194271,2415620610,2991103,4194271,2632170497,4194271,3690958336,2885658112,1627159809,4194271,1946141696,1811924992,813579776,1073733376,1004632577,1048447,1677515010,2096893,4194271,2415620609,4194271,2885658112,1811924992,1073609730,2096893,2991103,1241360386,2991103,4194271,1148583425,4194271,1140841472,1275058176,909295104,765722368] [root221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done221 : ¬Viable cfg root221 :=
  close_chunk cfg root221 st221 [root220] (by decide +kernel)
    (closed_cons done220 (closed_nil _))
private def root222 : St := ⟨262111,[23,31,127,11677,262111],0,⟨1439558783154709457625649873158144000,720936631429966076050663983111122529⟩⟩
private def st222 : List Step := FivePack.expand cfg 29 [331308037,362203,524221,524287,723973,730111,318738434,524221,524287,511639553,524287,1841050369,1048573,9533164800,721418753,1048573,973075712,461314307,524287,723973,730111,780138756,723973,730111,1048573,2991103,1077271554,1048573,2991103,1677716737,2991103,1627159808,813579776,1004632577,1048573,1677716736,1073738753,2991103,909295104,765722368,463342592,467270912,536869891,723973,730111,1048573,602345473,1048573,771749633,2991103,765722368,572406785,1048573,771749632,671086592,312755968,315407872] [root222]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done222 : ¬Viable cfg root222 :=
  close_chunk cfg root222 st222 [] (by decide +kernel)
    (closed_nil _)
private def root223 : St := ⟨524287,[23,31,127,8191,11677,524287],0,⟨2879469063997895220820247530438656000,1442052045440758396688328485692630593⟩⟩
private def st223 : List Step := FivePack.expand cfg 12 [335543556,723973,730111,1048447,1048573,301172482,1048447,1048573,318727681,1048573,335543296,318766080,303726082,1048447,1048573,318727681,1048573,335543296,318766080,335502849,1048573,352320256,335543296] [root223]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done223 : ¬Viable cfg root223 :=
  close_chunk cfg root223 st223 [] (by decide +kernel)
    (closed_nil _)
private def root224 : St := ⟨11677,[23,31,127,8191,11677],0,⟨5492151382442274514809126912000,2750501243480685953854145698239⟩⟩
private def st224 : List Step := FivePack.expand cfg 95 [229499656,94207,131071,253951,262111,362203,524287,723973,730111,2772276737,1048447,622714028293,260046847,741785917,1530527743,1531428991,2147483647,6327738273539,4260888607,4261412863,8588877823,11759212656384,14350917446657,8588877823,38691465136384,8795010890752,581560158723,1483571833,1530527743,2147483647,664640180994,1530527743,2147483647,979537755393,2147483647,1889785609216,1168231103744,636699540993,2147483647,1168231103744,790273981952,710164872706,1531428991,2147483647,637074460161,2147483647,1030792150529,3062857981,1127131736832,962072673792,563565868545,2147483647,790273981954,2965397503,3062857981,759141760768,784091643136,790273981953,2965397503,759141760768,0,349436420,262111,507901,524287,1048447,696166659,507901,524221,524287,1434813697,2991103,1340014080,1392330754,524287,2991103,620811892742,545736271,1495263487,1530527743,2130434143,2147483647,2182945087,689810646273,2147483647,927712935424,574181178883,1530527743,2130434143,2147483647,661187984898,2130434143,2147483647,579478086657,2147483647,858993458688,927712935424,579478086657,2147483647,584115551744,755914243584,685676428802,2130434143,2147483647,579478086657,2147483647,824633720320,893353197057,2967163483,759593851648,579478086657,2147483647,652835028480,755914243585,2182945087,558833942272,558833942272,1244298752,1644163842,1048573,2991103,3288324866,2991103,8126431,4115757569,8126431,5200915713,16252861,5460961024,3640641024,1627159808,471332098,524287,1048447,838859011,1048447,1048573,2991103,1207810819,1048573,2096893,2991103,1677716738,2096893,2991103,2415620609,2991103,2488597504,1770732800,1342011393,2991103,1244298752,1005010432,1207955969,2991103,1005010432,765722368,570354945,2096893,570354688,536869890,1048447,1048573,671005954,1048573,2096893,822081026,2096893,2991103,905857537,2991103,765722368,765722368,671005696,671086592,369053184,0,173857281,524287,310377730,1048447,1048573,318727681,1048573,335543296,318766080,0,185337088,186908416] [root224]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done224 : ¬Viable cfg root224 :=
  close_chunk cfg root224 st224 [root221,root222,root223] (by decide +kernel)
    (closed_cons done221 (closed_cons done222 (closed_cons done223 (closed_nil _))))
private def root225 : St := ⟨63487,[23,127,5839,16381,63487],0,⟨489139343342857263902943885656064000,244965983362098480964669966727095329⟩⟩
private def st225 : List Step := FivePack.expand cfg 95 [138147587,94207,131071,524287,271095043,131071,524287,747391,1446627331,524287,747391,4194271,13883816197,4194271,16777183,23928577,33292033,33548287,175060849668,64502791,66572383,94918783,191297317,554310337282,191297317,2147483647,2049451239937,2147483647,3917010171904,549755813632,516174504192,297665303296,195888452608,19327314694,23928577,33292033,33548287,64502791,66572383,67108351,19908576003,33548287,47857153,67108351,24691538946,47857153,67108351,30628577793,67108351,33285742080,26843340288,22205718785,67108351,24695873024,20400938496,18110865665,33548287,23081221120,21470903554,64502791,67108351,18576803585,67108351,19327204864,22548405760,16512714496,17042530048,18253471232,14165717250,33548287,47857153,16639950337,47857153,17611432193,67108351,18253471232,15314288896,13316813057,33548287,15029632512,15566405120,3779171586,1494781,4194271,19500475911,23928577,33292033,33548287,47832991,64502791,66572383,67108351,22205719300,33548287,47832991,47857153,67108351,29522492419,47832991,47857153,67108351,39797048322,47857153,67108351,55131440129,67108351,84824955392,49391746048,39817151233,67108351,49391746048,36506942720,28317130498,47857153,67108351,35222864385,67108351,42949344512,31138274816,28331434241,67108351,31138274816,23622139392,21306900994,33548287,47832991,26301856769,47832991,32909097472,23725163520,24691538947,47832991,64502791,67108351,28317130498,64502791,67108351,26833160961,67108351,32212008448,33285742080,21672937473,67108351,22548405760,25769606656,22194507779,64502791,66572383,67108351,18576803585,67108351,18253471232,18107687937,67108351,18253471232,23622139392,16512714496,17042530048,20400938496,5301558272,1543491584,411040770,747391,1048573,478330114,1048573,1494781,570423553,1494781,621828608,502246144,436206080,298956288,253753346,524287,747391,335543554,747391,1048573,382664194,1048573,1494781,419428865,1494781,430496768,382663936,352320256,263081472,159383040] [root225]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done225 : ¬Viable cfg root225 :=
  close_chunk cfg root225 st225 [] (by decide +kernel)
    (closed_nil _)
private def root226 : St := ⟨16381,[23,31,127,5839,16381],0,⟨7704437741665468496455139328000,3858521955078968622941231539167⟩⟩
private def st226 : List Step := FivePack.expand cfg 48 [80077061,45631,63487,94207,131071,253951,152716034,131071,524287,401260290,524287,747391,662698498,747391,1048573,944701954,1048573,1494781,1325395970,1494781,4194271,1889402882,4194271,5840767,2013250049,5840767,2242854400,1869045248,1342166528,1171908097,4194271,1207949824,822081024,514204673,1494781,526162688,201326081,747391,203290112,0,119077378,131071,253951,180353538,253951,524287,223476739,507901,524287,747391,260045314,524287,747391,360709122,747391,1048573,442455298,1048573,1494781,452983297,1494781,478329856,430496768,385874688,275039744,310377730,747391,1048573,334831105,1048573,352320256,318766080,227206656,218103297,747391,227206656,138149122,507901,524287,138148865,524287,150994432,150994432,127925250,253951,362203,138149122,507901,524287,138148865,524287,159383040,150994432,92723968,85327360] [root226]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done226 : ¬Viable cfg root226 :=
  close_chunk cfg root226 st226 [root225] (by decide +kernel)
    (closed_cons done225 (closed_nil _))
private def root227 : St := ⟨8191,[23,31,127,5839,8191],0,⟨470298970923298040315904000,235548620662900227271914507⟩⟩
private def st227 : List Step := FivePack.expand cfg 12 [34725382,11677,16381,45631,63487,94207,131071,0,0,33584129,131071,37748224,34536706,94207,131071,37682689,131071,50331136,41942528,34668033,131071,37748224,33554176] [root227]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done227 : ¬Viable cfg root227 :=
  close_chunk cfg root227 st227 [root224,root226] (by decide +kernel)
    (closed_cons done224 (closed_cons done226 (closed_nil _)))
private def root228 : St := ⟨5839,[23,31,127,5839],0,⟨57409542349035405312000,28757004109742427941877⟩⟩
private def st228 : List Step := FivePack.expand cfg 11 [10650115,7873,8191,11677,22192130,11677,62983,240876801,524287,436206593,1048573,570423552,25192961,94207,25624064,0,18683138,45631,63487,14601728,19299840] [root228]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done228 : ¬Viable cfg root228 :=
  close_chunk cfg root228 st228 [root227] (by decide +kernel)
    (closed_cons done227 (closed_nil _))
private def root229 : St := ⟨7129,[73,127,7129],0,⟨70090759751476445184000,35110238448082508785347⟩⟩
private def st229 : List Step := FivePack.expand cfg 89 [6957827,8191,9343,18541,19789316,9343,16381,18541,74167,125477123,131071,228127,262111,195033347,228127,262111,524287,288352259,262111,524287,1048447,507446786,524221,524287,780040705,524287,2058260226,1048573,4194271,5502347009,4194271,10133358593,33554167,9663599872,2483008256,897579009,1048573,1325395969,4194271,1342166528,436206594,1048447,1048573,486479361,1048573,620754945,2096893,603905024,486537728,285177344,268401667,524221,524287,912511,335501314,524287,912511,536869890,912511,1048573,671607809,1048573,822081024,620754944,365004288,411040770,912511,1048573,467205633,1048573,536869376,436206080,277403136,268434947,912511,1048447,1048573,277403138,1048447,1048573,285177345,1048573,285211648,285211648,268402432,268434688,135051010,262111,524287,167750914,524221,524287,176137985,524287,285211905,1048573,285211648,226491904,159383040,142588162,524221,524287,142587905,524287,159383040,159383040,35644931,18541,74167,131071,138018307,131071,228127,524287,389545219,228127,524287,912511,1809620226,2373247,4194271,2733980418,4194271,4746493,3892283393,4746493,6531174144,3721250304,2147466752,721418755,912511,1048573,2373247,1051212546,1048573,2373247,1677716738,2373247,4194271,2202373122,4194271,4746493,2684333313,4746493,3493418752,2582092032,1811924992,1215102466,4194271,4746493,1275058177,4746493,1291045888,1215102208,973075713,2373247,1101186561,4194271,1140841472,759438848,467205632,178851329,524287,310377729,1048573,318766080,167771648,34413313,131071,46136832,44039681,149503,45448704,29665536,18986752,12855808,4746496] [root229]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done229 : ¬Viable cfg root229 :=
  close_chunk cfg root229 st229 [] (by decide +kernel)
    (closed_nil _)
private def root230 : St := ⟨94207,[8191,9343,62983,94207],1,⟨35156646646761431033329527407015834419200,17606588235642584386238392889813646845667⟩⟩
private def st230 : List Step := FivePack.expand cfg 66 [334987783,131071,163819,186859,262111,524287,1048447,1259659,10482302466,4194271,11959039,51621062403,33554167,41937919,167751679,105225867523,41937919,167751679,306151423,441499423490,306151423,1073733343,739661837826,1073733343,2147483647,893346141185,2147483647,1271310318848,893353197056,481032537601,1760352001,450650112256,107361074433,306151423,117562146304,112663723520,71797716992,42944429824,12246055936,1192774400,844396802,524287,1048447,3966369280,1325236737,2096893,1845265664,633260036,524221,524287,1259659,1310719,1266517764,524287,1259659,1310719,2989759,10506452994,11959039,16777183,12246055937,16777183,17179835392,13153311232,1592208640,1803549184,1004558848,1518334980,1048573,1259659,1310719,2989759,2533352195,1259659,1310719,2989759,5792398592,6407092481,10485751,8220828416,2918004736,1874372352,2243950592,1339411968,624790784,775945472,511704068,1048447,1048573,1259659,1310719,620680452,1048573,1259659,1310719,2096893,771749636,1259659,1310719,2096893,2989759,806181633,2096893,872307200,964688897,2096893,1073609216,838756865,2989759,765378304,765378304,604636161,2096893,637455360,775945473,2096893,771656448,637455360,620754946,1259659,1310719,604636160,775945472,463554304,587202048,352278018,1259659,1310719,322472704,356515328,322472704] [root230]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done230 : ¬Viable cfg root230 :=
  close_chunk cfg root230 st230 [] (by decide +kernel)
    (closed_nil _)
private def root231 : St := ⟨262111,[23,9343,62983,131071,262111],1,⟨12820840300349123076185139600289021761788313600,6420722402105369755729348856926825451991248061⟩⟩
private def st231 : List Step := FivePack.expand cfg 52 [448733701,524221,524287,942079,1259659,1310719,603902468,524287,942079,1259659,1310719,1140848391,942079,1048573,1259659,1310719,2989759,3438223,4194271,1401813250,1048573,4194271,2533352193,4194271,3086983168,1476383232,1560276485,1259659,1310719,2989759,3438223,4194271,2015454210,3438223,4194271,2200462593,4194271,2684333312,2483008256,2390751234,3438223,4194271,2530531841,4194271,3086983169,10485751,3187667968,2885658113,10485751,2852124160,1626428673,4194271,1744816640,1485312257,4194271,1677708288,1677708288,1289890818,3438223,4194271,1100231169,4194271,1073733376,1275058176,1509948162,3438223,4194271,1375289089,4194271,1409274880,1543491584,1004558848,990208000,1140841472,648150016,584481536,713030912,721418756,942079,1048573,1259659,1310719,783809537,1048573,973075712,872412675,1259659,1310719,2989759,927108865,3438223,880185088,1090518018,3438223,4194271,935196416,1073733376,765378304,745718016,838860032,422051328,382936064,461372928] [root231]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done231 : ¬Viable cfg root231 :=
  close_chunk cfg root231 st231 [] (by decide +kernel)
    (closed_nil _)
private def root232 : St := ⟨131071,[23,8191,9343,62983,131071],1,⟨48913595334624599698545429435848117452800,24496195894507936544934584420061826676451⟩⟩
private def st232 : List Step := FivePack.expand cfg 79 [285210375,163819,186859,235519,262111,524287,942079,1048447,552208897,524287,1073739779,1048573,3438223,4194271,1677716738,3438223,4194271,1540323841,4194271,1744816640,1744816640,935196416,1073733376,496297220,262111,373717,524287,1048447,1520097793,4194271,1677708288,902899970,524287,1048447,3202433029,1048447,1048573,4194271,11958943,12058531,132585181953,67108351,319648538625,536866807,420903576320,131991080193,67108351,316217067521,536866807,395133969664,4294933505,11958943,4592233985,16777183,4563393536,3252832257,12058531,3086983936,3086983936,1325236738,2096893,4194271,1845265665,4194271,2147466752,1409274880,897579010,1048447,1048573,1207810819,1048573,2096893,4194271,1795156738,2096893,4194271,2650472449,4194271,3086983168,2080358400,1442662145,4194271,1476383232,1207949824,1207955969,4194271,1207949824,570354945,2096893,570354688,403208195,262111,524287,1048447,930967554,524221,524287,2809559297,4194271,3690958336,3316467201,4194271,4362041601,16777183,4563393536,662698498,1048447,1048573,821982210,1048573,2096893,1090515714,2096893,4194271,1342011393,4194271,1409274880,1140841472,905857536,822081024,436153856,0,411040773,942079,1048447,1048573,1259659,1310719,376831490,1048447,1048573,419378689,1048573,503314944,419428864,436153859,1048573,1259659,1310719,503314946,1259659,1310719,443399680,566230529,2096893,570354688,382936064,461372928,436206082,1259659,1310719,382936064,461372928,362781696,419429888,241172224,285177344] [root232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done232 : ¬Viable cfg root232 :=
  close_chunk cfg root232 st232 [root231] (by decide +kernel)
    (closed_cons done231 (closed_nil _))
private def root233 : St := ⟨62983,[23,8191,9343,62983],1,⟨373181116749760434711802897917542400,186892568871130429652131931701610781⟩⟩
private def st233 : List Step := FivePack.expand cfg 94 [152166664,81919,94207,131071,163819,186859,235519,262111,524287,419164420,262111,524287,655351,1048447,1053470468,524221,524287,655351,3438223,4328591873,3438223,6656399616,5108870146,3438223,16777183,8306746625,16777183,9932092160,5368698368,2668576002,3438223,5242807,3025636097,5242807,4110360321,10485613,4865324288,3355396353,10485613,3355396096,880185088,721418755,655351,1048447,1048573,1121960707,1048447,1048573,3438223,1677515012,1048573,2096893,3438223,5242807,3288324867,2096893,3438223,5242807,6072601858,3438223,5242807,11654535681,5242807,71481315584,9562879745,10485613,14428203264,3960832769,5242807,5116979457,10485613,6207482624,3858705665,10485613,4194244864,2147218434,3438223,5242807,2200462593,5242807,2600432128,2348777472,1540323841,5242807,1593812992,1677698048,1677716738,3438223,5242807,1540323841,5242807,1593812992,1677698048,935196416,922633219,1048573,2096893,3438223,1325395970,2096893,3438223,1543313153,3438223,1430300672,1100231168,1040058881,3438223,880185088,880185088,922744065,3438223,880185088,545251841,1048447,671005953,2096893,738106112,469704192,0,0,167750657,524287,243269120,155466499,262111,373717,524287,230657539,373717,524221,524287,310932482,524221,524287,436151809,524287,897579009,1048573,1442836224,536869889,1048573,671086592,285176065,524287,461372417,1048573,570423552,360709121,1048573,369097472,203301889,524287,310377730,1048447,1048573,318727681,1048573,335543296,318766080,226491904,150732034,262111,524287,205494786,524221,524287,234850817,524287,385874945,1048573,436206080,310377729,1048573,318766080,201326080,180332034,524221,524287,192913153,524287,285211906,942079,1048573,241172224,285211648,234880512,176160256] [root233]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done233 : ¬Viable cfg root233 :=
  close_chunk cfg root233 st233 [root230,root232] (by decide +kernel)
    (closed_cons done230 (closed_cons done232 (closed_nil _)))
private def root234 : St := ⟨262111,[7873,9343,81919,94207,262111],0,⟨11985441967556147064743125550378153202941952000,6002356056464354955602435686670075657209747941⟩⟩
private def st234 : List Step := FivePack.expand cfg 13 [331308035,524221,524287,655351,436151810,524287,655351,780138754,655351,1048573,1268759297,1048573,2147477505,5242807,2348777472,1023407104,608165632,536869890,655351,1048573,754964225,1048573,922744064,671086592,419424512] [root234]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done234 : ¬Viable cfg root234 :=
  close_chunk cfg root234 st234 [] (by decide +kernel)
    (closed_nil _)
private def root235 : St := ⟨524287,[7873,8191,9343,81919,94207,524287],0,⟨23973810425642768100201607742326414610792448000,12006200616439322525983015588270595114632835397⟩⟩
private def st235 : List Step := FivePack.expand cfg 8 [335543555,655351,1048447,1048573,387967490,1048447,1048573,419378689,1048573,486537728,419428864,335502849,1048573,352320256,335543296] [root235]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done235 : ¬Viable cfg root235 :=
  close_chunk cfg root235 st235 [] (by decide +kernel)
    (closed_nil _)
private def root236 : St := ⟨94207,[7873,8191,9343,81919,94207],0,⟨45726414538655792427447524532940701696000,22900054009424842740680229699135387897531⟩⟩
private def st236 : List Step := FivePack.expand cfg 95 [227603972,131071,262111,524287,655351,790071300,262111,524287,655351,1048447,20354515202,16123903,67108351,35085612801,67108351,42949344513,167770111,42949148416,21474672128,1769992708,655351,1048447,1048573,4194271,6746389252,4194271,5242807,16123903,16777183,12146608644,5242807,16123903,16777183,33554167,33847481092,10485613,16123903,16777183,33554167,357310971906,306151423,612228103,524131235840,362439036672,86047518978,33554167,306151423,256897293058,306151423,612228103,352686439169,1073733343,343594669568,244891240960,83273186816,81647499266,33554167,306151423,221293144578,306151423,612228103,284108520449,1073733343,274875735808,195912992768,78374764288,49928600320,15736929282,16777183,33554167,21206359041,33554167,24695866624,18253466624,15569225729,33554167,18253466624,13421666560,10737268739,10485613,16123903,16777183,14428203266,16123903,16777183,20380613122,16777183,67108351,28722536961,67108351,32212008448,20400938496,19327314689,67108351,19327204864,13415087105,16777183,16374530560,13153311232,7481490945,16777183,9126787328,7516177920,3287929603,1048573,2096893,4194271,23416499970,16123903,67108351,42825086209,67108351,49391746049,167770111,48317791744,25769606656,6072601859,4194271,16123903,16777183,10133358595,16123903,16777183,33554167,11093244930,16777183,33554167,13958616065,33554167,15032266752,11811066624,11542701569,33554167,11274199808,9663599872,6191578625,16777183,6710873088,6174003200,4294933505,16123903,4127719168,3288324865,4194271,4294933505,16123903,4127719168,1946141696,1268759298,1048447,4194271,2147219459,2096893,4194271,5242807,3120176642,4194271,5242807,4093608449,5242807,5368634370,10485613,16123903,6710792193,16123903,7223508480,5675613696,3858705665,10485613,4194244865,16123903,4127719168,2483008257,5242807,3103741441,10485613,3019856384,2348777472,1342166529,5242807,1342158592,1023284225,2096893,1241360385,4194271,1275058176,0,0,241168896] [root236]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done236 : ¬Viable cfg root236 :=
  close_chunk cfg root236 st236 [root234,root235] (by decide +kernel)
    (closed_cons done234 (closed_cons done235 (closed_nil _)))
private def root237 : St := ⟨81919,[23,7873,8191,9343,81919],0,⟨485377192368543992309013295398912000,243082297593860782539304188639224133⟩⟩
private def st237 : List Step := FivePack.expand cfg 32 [140244996,94207,131071,262111,524287,0,224393219,262111,524287,655351,301951747,524221,524287,655351,360663810,524287,655351,536869890,655351,1048573,671079425,1048573,822081025,2897263,741699328,620754944,419424512,411040770,655351,1048573,513794817,1048573,570423552,452983296,335539712,285211907,655351,1048447,1048573,325053954,1048447,1048573,335502849,1048573,352320256,335543296,301952513,1048573,301988864,301988864,230683392,142588162,524221,524287,142587905,524287,192937473,655351,199226368,176160257,655351,178255360,142605824] [root237]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done237 : ¬Viable cfg root237 :=
  close_chunk cfg root237 st237 [root236] (by decide +kernel)
    (closed_cons done236 (closed_nil _))
private def root238 : St := ⟨131071,[23,7873,8191,9343,131071],1,⟨776603507789670387694421272638259200,388933456559832598398529514631913797⟩⟩
private def st238 : List Step := FivePack.expand cfg 26 [134216708,163819,186859,235519,262111,136297217,524287,159383040,137528067,262111,373717,524287,155169539,373717,524221,524287,167425026,524221,524287,184525569,524287,285211905,1048573,285211648,234880512,150975489,524287,209714688,192937472,137527553,524287,167771648,150994432,139427074,262111,524287,142588162,524221,524287,142587905,524287,184548864,176160256,142605824,142588162,524221,524287,142587905,524287,167771648,167771648] [root238]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done238 : ¬Viable cfg root238 :=
  close_chunk cfg root238 st238 [] (by decide +kernel)
    (closed_nil _)
private def root239 : St := ⟨9343,[23,7873,8191,9343],1,⟨5925014555280078031115884953600,2967349425577226071354681925307⟩⟩
private def st239 : List Step := FivePack.expand cfg 95 [84131336,62983,81919,94207,131071,163819,186859,235519,262111,0,0,129628676,131071,163819,186859,262111,195033348,163819,186859,262111,524287,262110209,524287,385874945,1048573,419428864,257117699,262111,373717,524287,390020867,373717,524221,524287,597947138,524221,524287,1073604609,524287,6044699396,4194271,11958943,16123903,16777183,11139983620,11958943,16123903,16777183,33554167,16455505411,16123903,16777183,33554167,23992367362,16777183,33554167,44560197889,33554167,73013867264,31138266880,23085403649,33554167,29527666688,19864066560,14189034498,16777183,33554167,21206359041,33554167,24695866624,16642866688,14763920897,33554167,16106000128,11811066624,7079694082,16123903,16777183,8255438337,16777183,9932092160,8321482752,6707543553,16777183,7516177920,6442438144,1266677250,1048573,4194271,2147477505,4194271,2684333312,1342166528,511639553,524287,1015019521,1048573,1442836225,4194271,1476383232,603978497,1048573,771749632,328870914,524287,1048447,511704066,1048447,1048573,620680450,1048573,2096893,721417985,2096893,771656448,603905024,620754944,335502848,360709122,1048447,1048573,369053185,1048573,402651904,369097472,255820290,524221,524287,310338561,524287,436206594,1048573,1310719,469760513,1310719,503315968,440401408,360709122,1048573,1310719,369097473,1310719,377486848,356515328,251657728,136297217,524287,150994432,137528067,262111,373717,524287,142588163,373717,524221,524287,167425026,524221,524287,192913153,524287,335543553,1048573,335543296,251657728,142587905,524287,226491904,192937472,137527553,524287,167771648,142605824,142588162,524221,524287,142587905,524287,167771648,159383040,0,83875328,77733121,262111,83875328,71597569,262111,71293952,92262912] [root239]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done239 : ¬Viable cfg root239 :=
  close_chunk cfg root239 st239 [root233,root237,root238] (by decide +kernel)
    (closed_cons done233 (closed_cons done237 (closed_cons done238 (closed_nil _))))
private def root240 : St := ⟨20479,[23,73,7873,8191,20479],0,⟨12986333271846746369569062912000,6504158074108531811545813030971⟩⟩
private def st240 : List Step := FivePack.expand cfg 17 [35059716,26863,62983,94207,131071,39971842,62983,131071,58448129,131071,96467969,262111,100650496,56622592,37285634,94207,131071,40697346,131071,149503,54525441,149503,62193152,40664576,46136833,149503,47840768,34668033,131071,39845377,149503,40664576,35651072] [root240]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done240 : ¬Viable cfg root240 :=
  close_chunk cfg root240 st240 [] (by decide +kernel)
    (closed_nil _)
private def root241 : St := ⟨26863,[7873,8191,26863],1,⟨17034416846430224339458169241600,8531725101068288981569176983787⟩⟩
private def st241 : List Step := FivePack.expand cfg 5 [24928770,62983,81919,29223937,81919,34078209,131071,35651072,26213888] [root241]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done241 : ¬Viable cfg root241 :=
  close_chunk cfg root241 st241 [] (by decide +kernel)
    (closed_nil _)
private def root242 : St := ⟨81919,[23,73,7873,8191,81919],0,⟨51945333087386985478276251648000,26017585100488149688462398441531⟩⟩
private def st242 : List Step := FivePack.expand cfg 1 [20971264] [root242]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done242 : ¬Viable cfg root242 :=
  close_chunk cfg root242 st242 [] (by decide +kernel)
    (closed_nil _)
private def root243 : St := ⟨8191,[23,73,7873,8191],1,⟨634098304289391912576614400,317601351340814093048772549⟩⟩
private def st243 : List Step := FivePack.expand cfg 100 [21755142,9343,16381,20479,26863,62983,81919,0,35644934,20479,26863,62983,81919,94207,131071,99323396,62983,94207,131071,149503,169213701,94207,131071,149503,429823,524287,522719233,524287,1015019521,1048573,1442836224,411038467,149503,429823,524287,2276224769,4194271,2885658112,447015681,524287,838859009,1048573,1073738754,3438583,4194271,1155363585,4194271,1140841472,1073733376,603978497,1048573,721417984,289437697,524287,436206593,1048573,503314944,144420353,524287,218103296,218103296,140179715,131071,149503,524287,239073282,149503,524287,472284673,524287,780138753,1048573,973075712,335543554,1048573,1149457,335543297,1149457,294260992,294260992,188971521,524287,251657728,150994432,136313603,149503,429823,524287,188971521,524287,234880512,137543169,524287,134217472,159383040,124386304,55015427,62983,81919,131071,93718531,81919,131071,327619,140244994,131071,524287,355861506,524287,655351,603978498,655351,1048573,828363521,1048573,1023407104,671086592,450881280,184548865,655351,188740864,136313602,327619,524287,136289281,524287,159383040,167771648,83870464,76020737,131071,134216704,83885313,327619,83870464,43332100,81919,94207,131071,149503,56359939,94207,131071,149503,69336066,131071,149503,102759425,149503,131562496,88505600,77593857,149503,95681792,59801088,51248386,131071,149503,77593857,149503,88505601,327619,83870464,57409024,56622593,149503,64585217,235519,60292864,45448704,39321091,94207,131071,149503,48233986,131071,149503,67108353,149503,81329408,52624896,52428289,149503,57409024,40664576,37682689,131071,52428289,149503,55016960,41942529,149503,43056640,0,0,23177473,81919,23592448,0] [root243]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done243 : ¬Viable cfg root243 :=
  close_chunk cfg root243 st243 [root239,root240,root241,root242] (by decide +kernel)
    (closed_cons done239 (closed_cons done240 (closed_cons done241 (closed_cons done242 (closed_nil _)))))
private def root244 : St := ⟨7873,[23,73,7873],1,⟨77404578160326161203200,38774429415311206574139⟩⟩
private def st244 : List Step := FivePack.expand cfg 9 [9069572,8191,9343,20479,26863,0,14948609,20479,23591681,62983,27208449,94207,30146048,10485249,26863,7306496,6876928] [root244]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done244 : ¬Viable cfg root244 :=
  close_chunk cfg root244 st244 [root243] (by decide +kernel)
    (closed_cons done243 (closed_nil _))
private def root245 : St := ⟨16381,[23,31,127,9343,16381],1,⟨12327100386664749594328222924800,6174031619507245049518740584079⟩⟩
private def st245 : List Step := FivePack.expand cfg 77 [35644937,20479,29209,39679,40639,45631,63487,81919,94207,131071,69136901,45631,63487,94207,131071,253951,99292929,131071,150993665,524287,176160256,101579010,94207,131071,140179714,131071,524287,209713409,524287,268434945,1048573,268434688,150994432,136313601,524287,150994432,82902018,131071,253951,121633793,253951,138149122,507901,524287,138148865,524287,142605824,142605824,89390592,90176513,253951,97517056,65011456,33648643,58417,63487,131071,45798659,63487,116833,131071,73136898,116833,131071,102812929,131071,150993665,524287,192937472,121633792,56079617,131071,90176513,253951,97517056,71302401,253951,69074432,46726145,131071,67108352,44039680,36822019,79357,94207,131071,46979074,94207,131071,55770369,131071,77593856,60816896,42204673,131071,56622592,46136832,35762180,45631,63487,94207,131071,42345473,131071,60816896,46726146,94207,131071,60292353,131071,83885312,62914048,40697345,131071,56622592,46136832,35774466,81919,131071,41942529,131071,54525440,44039680,40631555,81919,94207,131071,48495874,94207,131071,55770369,131071,71302400,58719744,43712001,131071,56622593,186859,47835904,48233985,186859,47835904,36699650,94207,131071,40697345,131071,54525440,46136832,34668033,131071,44039680,39845376] [root245]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done245 : ¬Viable cfg root245 :=
  close_chunk cfg root245 st245 [] (by decide +kernel)
    (closed_nil _)
private def root246 : St := ⟨9343,[23,31,127,8191,9343],1,⟨752478353477276864505446400,376901997405973081589569659⟩⟩
private def st246 : List Step := FivePack.expand cfg 77 [22572553,10159,16381,20479,29209,39679,40639,45631,63487,81919,45965317,16381,45631,63487,94207,131071,1358952964,524287,629857,730111,3438223,66593505543,32505793,33548287,106584943,115893871,161243647,186908671,260046847,177364804609,306151423,225327447040,195326339335,106584943,115893871,161243647,186908671,260046847,306151423,644974591,305756722688,279999592193,306151423,489842276608,257989835010,306151423,880185343,386975398400,225327447808,236252559873,306151423,352686439168,253805722626,306151423,880185343,352686439168,225327447808,240022715393,644974591,206391868928,165113495296,57982208768,53774756096,61917560320,59810774528,66571992832,5932685569,3438223,21071052801,33548287,34353445888,3721001216,1155242752,57677313,131071,90176513,262111,96456704,61963266,94207,131071,78380034,131071,262111,127925249,262111,142588162,524221,524287,142587905,524287,150994432,150994432,83875328,90176513,262111,92262912,55770369,131071,77593858,253951,262111,81264129,262111,83875328,79681536,58719744,0,35059716,45631,63487,94207,131071,33584129,131071,37748224,34536706,94207,131071,36175361,131071,46136832,39845376,34668033,131071,35651072,33554176,20095490,58417,63487,21497345,63487,24378880,20315648,23489793,79357,22854656,22107394,45631,63487,21172736,24378881,94207,24116992,21172737,81919,20971264,23363073,81919,24903169,94207,24116992,22281728] [root246]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done246 : ¬Viable cfg root246 :=
  close_chunk cfg root246 st246 [root245] (by decide +kernel)
    (closed_cons done245 (closed_nil _))
private def root247 : St := ⟨8191,[23,31,73,127,8191],1,⟨80530645706044184985600,40340575554529924177413⟩⟩
private def st247 : List Step := FivePack.expand cfg 69 [13105419,9343,10159,16381,18541,20479,26863,29209,39679,40639,45259,45631,0,17391876,16381,26863,45631,63487,29878788,26863,45631,63487,94207,33954562,63487,131071,40631553,131071,56622592,39845376,31393792,34536706,94207,131071,34668033,131071,39845377,149503,40664576,35651072,30146048,18481409,63487,19299840,14601728,17268224,16774153,18541,20479,26863,29209,39679,40639,45259,45631,63487,19282436,20479,39679,45631,63487,30472451,45631,63487,94207,33584129,131071,33554176,34536706,94207,131071,34668033,131071,44039680,37748224,33160704,18411008,17522176,20315648,23591684,26863,45631,63487,74167,26218241,63487,29457920,21902849,74167,18986752,24378882,74167,94207,18986752,24116992,18986752,17192195,39679,40639,63487,15871488,15605248,17268224,13085440,15236608,14955009,45631,11681536,11586304,14601728,17268224,13646083,20479,39679,45631,18021378,45631,63487,15331840,18284032,10792448,11681536,16055298,26863,45631,15902720,13141504,12034562,39679,40639,10157824,10403584,8879360,10792448,10403584,11586304,11681536] [root247]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done247 : ¬Viable cfg root247 :=
  close_chunk cfg root247 st247 [root246] (by decide +kernel)
    (closed_cons done246 (closed_nil _))
private def root248 : St := ⟨127,[23,31,73,127],1,⟨9830401087163596800,4924987859178357243⟩⟩
private def st248 : List Step := FivePack.expand cfg 61 [7413772,2851,3967,5119,5839,7129,7873,8191,9343,10159,18541,20479,26863,60638981,40639,74167,81919,131071,149503,134436867,131071,149503,524287,286150402,149503,524287,2376740353,4194271,3086983168,461372417,1048573,570423552,188971521,524287,310377729,1048573,335543296,142605824,68826882,81919,131071,140244994,131071,524287,333696002,524287,655351,603978498,655351,1048573,901762817,1048573,1207955969,4194271,1275058176,721417984,419424512,150994432,136313601,524287,142605824,94370562,131071,149503,136313602,149503,524287,205715971,524287,655351,724153,285211907,655351,724153,1048573,314568450,724153,1048573,278074625,1048573,285211648,318766080,231728896,285211648,209712129,724153,185383168,185383168,159383040,124386304,90176513,149503,124386304,69369344,0,0,0,0,0,0,9716483,10159,20479,29209,12840705,45631,11681536,12123393,45631,11681536,7477504,7964417,26863,6876928,5933057,20479,6225408,7536129,26863,6876928,6876928] [root248]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done248 : ¬Viable cfg root248 :=
  close_chunk cfg root248 st248 [root162,root217,root228,root229,root244,root247] (by decide +kernel)
    (closed_cons done162 (closed_cons done217 (closed_cons done228 (closed_cons done229 (closed_cons done244 (closed_cons done247 (closed_nil _)))))))
private def root249 : St := ⟨73,[23,31,73],1,⟨76800008493465600,38779431962034309⟩⟩
private def st249 : List Step := FivePack.expand cfg 39 [261126,127,229,367,619,919,991,0,439810,457,991,1077762,991,3967,2343938,7927,8191,2536450,8191,9343,5242114,9343,16381,6876161,16381,8387072,5503744,2690560,3669505,9343,4783617,16381,4979712,1142272,634113,1831,702976,422661,619,733,991,1279,1459,425730,733,1237,680193,1237,1088513,2473,1463808,514304,539395,991,1279,1459,729090,1279,1459,1002497,2557,1186304,700160,695553,2557,695296,420096,475650,1279,1459,593408,373504,429568,373504,217600,235264,269312] [root249]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done249 : ¬Viable cfg root249 :=
  close_chunk cfg root249 st249 [root248] (by decide +kernel)
    (closed_cons done248 (closed_nil _))
private def root250 : St := ⟨37,[23,31,37],1,⟨1037837952614400,531225095370333⟩⟩
private def st250 : List Step := FivePack.expand cfg 17 [97797,61,73,127,229,367,0,0,188675,229,367,619,223489,457,292353,991,301056,234755,619,733,739,197889,733,210944,257794,739,991,189184,253696,189184,158464,80384,99584] [root250]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done250 : ¬Viable cfg root250 :=
  close_chunk cfg root250 st250 [root24,root249] (by decide +kernel)
    (closed_cons done24 (closed_cons done249 (closed_nil _)))
private def root251 : St := ⟨31,[23,19,31],1,⟨27311525068800,14357435010009⟩⟩
private def st251 : List Step := FivePack.expand cfg 25 [42500,37,61,127,151,0,70147,127,151,229,111620,151,229,367,379,147203,229,367,487,157442,457,487,175361,487,218112,171264,170241,487,194561,733,199168,155648,102400,111361,379,97024,97024,81921,229,58624,58624,62978,151,229,77313,229,58624,58624,45568] [root251]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done251 : ¬Viable cfg root251 :=
  close_chunk cfg root251 st251 [root250] (by decide +kernel)
    (closed_cons done250 (closed_nil _))
private def root252 : St := ⟨19,[23,19],1,⟨853485158400,463143064839⟩⟩
private def st252 : List Step := FivePack.expand cfg 7 [23810,31,37,0,32514,73,127,39425,127,65025,229,58624,42496] [root252]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done252 : ¬Viable cfg root252 :=
  close_chunk cfg root252 st252 [root251] (by decide +kernel)
    (closed_cons done251 (closed_nil _))
private def root253 : St := ⟨3,[23],2,⟨42674257920,24375950781⟩⟩
private def st253 : List Step := FivePack.expand cfg 4 [13314,19,31,0,25601,61,30208] [root253]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem done253 : ¬Viable cfg root253 :=
  close_chunk cfg root253 st253 [root252] (by decide +kernel)
    (closed_cons done252 (closed_nil _))
end FiveLarge.ThreePacked.Tree23
namespace FiveLarge.ThreePacked
theorem closed_23 : ¬Viable (fiveCfg [3,7,13,23,79,157,313]) (fiveRoot [3,7,13,23,79,157,313] [23] 2) := Tree23.done253
end FiveLarge.ThreePacked

namespace FiveBridge
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

theorem no_three_or_five {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : Balance a P) (h4 : a%4=2) (ha : 128≤a) (hdiv : 3∣a ∨ 5∣a) : False := by
  have heven : Even a := ⟨a/2, by omega⟩
  obtain ⟨q,hqP,hq3⟩ := FiveSupplierSource.source_exists hP h5 E (by omega) heven
  have fam := family hP h5 hqP hq3 E ha h4
  have hq5 : q ≠ 5 := by rintro rfl; exact h5 hqP
  have hq := hard_suppliers fam (hP q hqP).1 (hP q hqP).2 hq5 hq3
    (FiveFourSupplier.supplier_le hP h5 E (by omega) hqP hq3)
  obtain ⟨_, fromroot, _, blocked, _, _, _, _⟩ := facts hP (hK5 4) E
  rcases hdiv with h3 | h5a
  · have d : 13∣2^a+1 := (by decide : 13∣2^6+1).trans
      (tpd (d := 6) (mod_of_dvd_two_mod_four h3 (by decide) h4))
    have h13 := fromroot 13 (by decide) (by decide) (by decide) d
    have h13used := blocked 13 (by decide) (by decide) (by decide) d
    rcases hq with rfl | rfl | rfl | rfl
    · exact FiveLarge.ThreePacked.closed_11 (three_state_11 fam h13 h13used)
    · exact FiveLarge.ThreePacked.closed_23 (three_state_23 fam h13 h13used)
    · exact FiveLarge.ThreePacked.closed_47 (three_state_47 fam h13 h13used)
    · exact FiveLarge.ThreePacked.closed_59 (three_state_59 fam h13 h13used)
  · have d : 41∣2^a+1 := (by decide : 41∣2^10+1).trans
      (tpd (d := 10) (mod_of_dvd_two_mod_four h5a (by decide) h4))
    have h41 := fromroot 41 (by decide) (by decide) (by decide) d
    have he := fam.supplier_only 41 h41 (by decide)
    omega
end FiveBridge

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hp hs he h4 ha _ _ _ _ _ hdiv
  obtain ⟨hP,h5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hp hs
  rw [he] at E
  exact (FiveBridge.no_three_or_five hP h5 E h4 ha hdiv).elim

