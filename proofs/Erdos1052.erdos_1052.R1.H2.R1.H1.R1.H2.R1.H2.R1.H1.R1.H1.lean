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
private def steps149 : List Step := [
.node 3 3 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_149 : ¬ Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) :=
  close_chunk (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) steps149 [] (by decide) (closed_nil _)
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
private def steps419 : List Step := [
.node 3 12 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_419 : ¬ Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) :=
  close_chunk (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) steps419 [] (by decide) (closed_nil _)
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
private def steps599 : List Step := [
.node 3 3 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_599 : ¬ Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) :=
  close_chunk (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) steps599 [] (by decide) (closed_nil _)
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

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree59
open FivePreorder
abbrev N := Step.node
abbrev R := Step.ref
abbrev Ba : Edge := ⟨127,7,0,[]⟩
abbrev cfg := fiveCfg [3,7,13,59,79,157,313]
def r0 : St := ⟨3,[59],1,⟨106685644800,62529612873⟩⟩
def l0 : List Step := [
N 5 31 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],N 19 31 [⟨31,5,0,[]⟩],N 31 100 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],N 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,Ba],N 61 198 [⟨73,1,0,[37]⟩,Ba],N 73 360 [Ba],N 127 848 [⟨487,3,0,[61]⟩],N 487 1125 [],N 127 364 [],N 73 182 [Ba],N 127 317 [],N 127 190 [],N 61 129 [Ba],N 127 142 [],N 31 34 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d0 : ¬Viable cfg r0 :=
  close_chunk cfg r0 l0 [] (by decide +kernel)
    (closed_nil _)
end FiveLarge.ThreePacked.Tree59
namespace FiveLarge.ThreePacked
theorem closed_59 : ¬Viable (fiveCfg [3,7,13,59,79,157,313]) (fiveRoot [3,7,13,59,79,157,313] [59] 1) := Tree59.d0
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree47
open FivePreorder
abbrev N := Step.node
abbrev R := Step.ref
abbrev Aa : Nat := 8191
abbrev Ab : Nat := 16381
abbrev Ac : Nat := 9343
abbrev Ad : Nat := 15583
abbrev Ae : Nat := 18541
abbrev Ba : Edge := ⟨Ab,1,0,[Aa]⟩
abbrev Bb : Edge := ⟨Aa,13,0,[]⟩
abbrev Bc : Edge := ⟨Ac,7,0,[73]⟩
abbrev Bd : Edge := ⟨127,7,0,[]⟩
abbrev Be : Edge := ⟨Ad,5,0,[487]⟩
abbrev Bf : Edge := ⟨1951,5,0,[61]⟩
abbrev Bg : Edge := ⟨6007,3,0,[751]⟩
abbrev Bh : Edge := ⟨1279,8,1,[]⟩
abbrev Bi : Edge := ⟨1459,2,1,[73]⟩
abbrev Bj : Edge := ⟨2539,2,1,[127]⟩
abbrev Bk : Edge := ⟨2557,1,0,[1279]⟩
abbrev Bl : Edge := ⟨Ae,1,0,[73,127]⟩
abbrev Bm : Edge := ⟨487,3,0,[61]⟩
abbrev Ua : Step := N Ae Ae []
abbrev Ub : Step := N 2539 2539 []
abbrev cfg := fiveCfg [3,7,13,47,79,157,313]
def r0 : St := ⟨3,[47],2,⟨85348515840,49811725509⟩⟩
def l0 : List Step := [
N 6 34 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],N 19 64 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],N 31 139 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,Bd],N 37 198 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,Bd],N 61 300 [⟨73,1,0,[37]⟩,Bd],N 73 620 [Bd,Bm],N 176 1991 [Bm,⟨751,4,0,[47]⟩,Bh,Bi,⟨1879,3,1,[47]⟩,Bf],N 487 3043 [⟨751,4,0,[47]⟩,Bh,Bi,⟨1879,3,1,[47]⟩,Bj],N 751 5350 [Bh,Bi,Bj,⟨5119,10,1,[]⟩],N 1279 8552 [Bk,Bg,Bb],N 2557 9748 [⟨5113,1,0,[2557]⟩,Bg,Bb,Bc],N 5113 11823 [Bg,Bb,Bc],N 6007 15017 [Bb,Bc],N Aa 22012 [Bc,Be,Ba,Bl],N Ac 26860 [Be,Ba],N Ad 29218 [Ba],N Ab 34809 [],N Ab 28666 [],N Ad 22400 [Ba,Bl],N Ab 24571 [Bl],Ua,Ua,N Ab 22523 [Bl],Ua,Ua,N Ac 16934 [Be],N Ad 17530 [],N Aa 16382 [Bc,Be,Ba],N Ac 19853 [Be,Ba],N Ad 20452 [Ba],N Ab 21499 [],N Ab 19452 [],N Ad 16556 [Ba],N Ab Ab [],N Ab Ab [],N Ac 12262 [],N 6007 11263 [Bb,Bc],N Aa 15358 [Bc],N Ac 18102 [Be,Ba],N Ad 19478 [Ba],N Ab 19452 [],N Ab 18428 [],N Ac 11678 [],N Aa 12286 [Bc],N Ac 13430 [],N Ac 9926 [],N 6007 8259 [Bb],N Aa 9214 [],N Aa 8702 [],N 1459 6565 [⟨2917,1,0,[1459]⟩,Bg],N 2917 8386 [Bg,Bb],N 6007 8259 [Bb],N Aa 9726 [],N Aa 8702 [],N 6007 6382 [],N 2539 5078 [⟨5077,1,0,[2539]⟩],N 5077 5077 [],N 5119 5119 [],N 1279 4156 [Bk],N 2557 4634 [],N 1459 3100 [⟨2917,1,0,[1459]⟩],N 2917 3099 [],N 1879 2700 [],Ub,N 751 2581 [Bh,Bi,Bf,Bj],N 1279 3197 [Bf,Bk],N 1951 3658 [Bk],N 2557 4154 [],N 2557 3355 [],N 1459 2279 [Bf],N 1951 2438 [],N 1951 2682 [Bj],Ub,Ub,N 1279 2158 [Bf],N 1951 2194 [],N 1459 1550 [],N 1879 1879 [],N 1951 1951 [],N 487 669 [],N 127 571 [Bm],N 487 547 [],N 73 278 [Bd],N 127 484 [],N 127 293 [],N 61 152 [Bd,⟨151,3,0,[19]⟩],N 127 214 [⟨151,3,0,[19]⟩],N 151 245 [],N 151 151 [],N 127 150 [],N 37 106 [⟨73,1,0,[37]⟩],N 73 127 [Bd],N 127 127 [],N 31 71 [⟨61,1,0,[31]⟩],N 61 79 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d0 : ¬Viable cfg r0 :=
  close_chunk cfg r0 l0 [] (by decide +kernel)
    (closed_nil _)
end FiveLarge.ThreePacked.Tree47
namespace FiveLarge.ThreePacked
theorem closed_47 : ¬Viable (fiveCfg [3,7,13,47,79,157,313]) (fiveRoot [3,7,13,47,79,157,313] [47] 2) := Tree47.d0
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree11
open FivePreorder
abbrev N := Step.node
abbrev R := Step.ref
abbrev Aa : Nat := 8191
abbrev Ab : Nat := 524287
abbrev Ac : Nat := 131071
abbrev Ad : Nat := 4194271
abbrev Ae : Nat := 16381
abbrev Af : Nat := 1048573
abbrev Ag : Nat := 33554167
abbrev Ah : Nat := 16777183
abbrev Ai : Nat := 262111
abbrev Aj : Nat := 699007
abbrev Ak : Nat := 3596287
abbrev Al : Nat := 33548287
abbrev Am : Nat := 1951
abbrev An : Nat := 7192573
abbrev Ao : Nat := 1213
abbrev Ap : Nat := 1048447
abbrev Aq : Nat := 19423
abbrev Ar : Nat := 1279
abbrev As : Nat := 3967
abbrev At : Nat := 2147483647
abbrev Au : Nat := 8126401
abbrev Av : Nat := 67108351
abbrev Aw : Nat := 8126431
abbrev Ax : Nat := 40903
abbrev Ay : Nat := 2096893
abbrev Az : Nat := 2557
abbrev AA : Nat := 11184127
abbrev AB : Nat := 253951
abbrev AC : Nat := 3995647
abbrev AD : Nat := 4813183
abbrev AE : Nat := 12703
abbrev AF : Nat := 524221
abbrev AG : Nat := 1759
abbrev AH : Nat := 7927
abbrev AI : Nat := 9943873
abbrev AJ : Nat := 720763
abbrev AK : Nat := 7933
abbrev AL : Nat := 55791691
abbrev AM : Nat := 9397
abbrev AN : Nat := 17479327
abbrev AO : Nat := 16252861
abbrev AP : Nat := 1799731
abbrev AQ : Nat := 1272971263
abbrev AR : Nat := 5113
abbrev AS : Nat := 602143
abbrev AT : Nat := 57540583
abbrev AU : Nat := 112507
abbrev AV : Nat := 15493
abbrev AW : Nat := 7928863
abbrev AX : Nat := 536866807
abbrev AY : Nat := 63487
abbrev AZ : Nat := 155383
abbrev Aab : Nat := 89391103
abbrev Abb : Nat := 249727
abbrev Acb : Nat := 16252801
abbrev Adb : Nat := 16249951
abbrev Aeb : Nat := 65011447
abbrev Afb : Nat := 133303
abbrev Agb : Nat := 2147477503
abbrev Ahb : Nat := 300823
abbrev Aib : Nat := 10738303
abbrev Ajb : Nat := 2727528871
abbrev Akb : Nat := 2545923103
abbrev Alb : Nat := 105890047
abbrev Amb : Nat := 260046847
abbrev Anb : Nat := 162303103
abbrev Aob : Nat := 38505463
abbrev Apb : Nat := 32505727
abbrev Aqb : Nat := 13663231
abbrev Arb : Nat := 90166183
abbrev Asb : Nat := 22368253
abbrev Atb : Nat := 22368223
abbrev Aub : Nat := 8319974911
abbrev Ba : Edge := ⟨Aa,13,0,[]⟩
abbrev Bb : Edge := ⟨Ab,19,0,[]⟩
abbrev Bc : Edge := ⟨Ad,5,0,[Ac]⟩
abbrev Bd : Edge := ⟨Af,1,0,[Ab]⟩
abbrev Be : Edge := ⟨Ae,1,0,[Aa]⟩
abbrev Bf : Edge := ⟨Ac,17,0,[]⟩
abbrev Bg : Edge := ⟨Ag,3,0,[Ad]⟩
abbrev Bh : Edge := ⟨Ah,5,0,[Ab]⟩
abbrev Bi : Edge := ⟨Aj,7,0,[43,127]⟩
abbrev Bj : Edge := ⟨Ai,5,0,[Aa]⟩
abbrev Bk : Edge := ⟨Al,11,0,[Ae]⟩
abbrev Bl : Edge := ⟨Ak,13,0,[439]⟩
abbrev Bm : Edge := ⟨At,31,0,[]⟩
abbrev Bn : Edge := ⟨An,1,0,[Ak]⟩
abbrev Bo : Edge := ⟨Aq,5,0,[607]⟩
abbrev Bp : Edge := ⟨Ap,7,0,[Aa]⟩
abbrev Bq : Edge := ⟨Ay,1,0,[Ap]⟩
abbrev Br : Edge := ⟨Av,9,0,[Ac]⟩
abbrev Bs : Edge := ⟨Au,1,0,[31,Ac]⟩
abbrev Bt : Edge := ⟨As,7,0,[31]⟩
abbrev Bu : Edge := ⟨AC,11,0,[Am]⟩
abbrev Bv : Edge := ⟨AF,1,0,[Ai]⟩
abbrev Bw : Edge := ⟨Ar,8,1,[]⟩
abbrev Bx : Edge := ⟨AA,11,0,[43,127]⟩
abbrev By : Edge := ⟨AI,1,0,[607,Aa]⟩
abbrev Bz : Edge := ⟨AH,3,0,[991]⟩
abbrev BA : Edge := ⟨AJ,2,0,[11,Ae]⟩
abbrev BB : Edge := ⟨127,7,0,[]⟩
abbrev BC : Edge := ⟨AT,3,0,[An]⟩
abbrev BD : Edge := ⟨AQ,21,0,[607]⟩
abbrev BE : Edge := ⟨Aw,5,0,[AB]⟩
abbrev BF : Edge := ⟨AO,1,0,[Aw]⟩
abbrev BG : Edge := ⟨AP,2,0,[11,Ax]⟩
abbrev BH : Edge := ⟨AS,5,0,[31,607]⟩
abbrev BI : Edge := ⟨AK,1,0,[As]⟩
abbrev BJ : Edge := ⟨Az,1,0,[Ar]⟩
abbrev BK : Edge := ⟨AU,2,0,[11,Az]⟩
abbrev BL : Edge := ⟨AD,7,0,[31,Ao]⟩
abbrev BM : Edge := ⟨AL,2,0,[11,31,Ax]⟩
abbrev BN : Edge := ⟨AN,5,0,[43,AE]⟩
abbrev BO : Edge := ⟨AX,3,0,[Av]⟩
abbrev BP : Edge := ⟨AY,11,0,[31]⟩
abbrev BQ : Edge := ⟨AZ,3,0,[Aq]⟩
abbrev BR : Edge := ⟨AG,5,1,[11]⟩
abbrev BS : Edge := ⟨5119,10,1,[]⟩
abbrev BT : Edge := ⟨5503,7,0,[43]⟩
abbrev BU : Edge := ⟨AM,1,0,[37,127]⟩
abbrev BV : Edge := ⟨Abb,7,0,[Am]⟩
abbrev BW : Edge := ⟨199,3,2,[]⟩
abbrev BX : Edge := ⟨Acb,1,0,[Au]⟩
abbrev BY : Edge := ⟨20479,12,1,[]⟩
abbrev BZ : Edge := ⟨AW,5,0,[127,Am]⟩
abbrev Bab : Edge := ⟨AV,1,0,[61,127]⟩
abbrev Bbb : Edge := ⟨Agb,11,0,[Af]⟩
abbrev Bcb : Edge := ⟨AB,13,0,[31]⟩
abbrev Bdb : Edge := ⟨Aeb,3,0,[Aw]⟩
abbrev Beb : Edge := ⟨AR,1,0,[Az]⟩
abbrev Bfb : Edge := ⟨Aab,18,0,[11,31]⟩
abbrev Bgb : Edge := ⟨859,2,1,[43]⟩
abbrev Bhb : Edge := ⟨Aib,7,0,[43,Am]⟩
abbrev Bib : Edge := ⟨AE,5,0,[397]⟩
abbrev Bjb : Edge := ⟨487,3,0,[61]⟩
abbrev Bkb : Edge := ⟨Amb,23,0,[31]⟩
abbrev Blb : Edge := ⟨Apb,7,0,[AB]⟩
abbrev Bmb : Edge := ⟨507901,1,0,[AB]⟩
abbrev Bnb : Edge := ⟨991,5,0,[31]⟩
abbrev Bob : Edge := ⟨Afb,3,0,[19,877]⟩
abbrev Bpb : Edge := ⟨Ax,3,0,[AR]⟩
abbrev Bqb : Edge := ⟨40927,5,0,[Ar]⟩
abbrev Brb : Edge := ⟨Ao,1,0,[607]⟩
abbrev Bsb : Edge := ⟨7039,7,1,[11]⟩
abbrev Btb : Edge := ⟨3517,1,0,[AG]⟩
abbrev Bub : Edge := ⟨Adb,5,0,[31,Ae]⟩
abbrev Bvb : Edge := ⟨Aob,3,0,[AD]⟩
abbrev Bwb : Edge := ⟨19801,1,0,[9901]⟩
abbrev Bxb : Edge := ⟨3343,4,0,[11,19]⟩
abbrev Byb : Edge := ⟨151,3,0,[19]⟩
abbrev Bzb : Edge := ⟨2539,2,1,[127]⟩
abbrev BAb : Edge := ⟨109,1,1,[11]⟩
abbrev BBb : Edge := ⟨18793,1,0,[AM]⟩
abbrev BCb : Edge := ⟨Ajb,3,0,[43,AW]⟩
abbrev BDb : Edge := ⟨34141,1,0,[43,397]⟩
abbrev BEb : Edge := ⟨Akb,5,0,[607,Ac]⟩
abbrev BFb : Edge := ⟨63463,3,0,[AK]⟩
abbrev BGb : Edge := ⟨2029567,11,0,[991]⟩
abbrev BHb : Edge := ⟨635961343,19,0,[Ao]⟩
abbrev BIb : Edge := ⟨Aqb,10,0,[11,Ao]⟩
abbrev BJb : Edge := ⟨Anb,7,0,[31,Ax]⟩
abbrev BKb : Edge := ⟨Alb,8,0,[11,31,Ao]⟩
abbrev BLb : Edge := ⟨Ahb,3,0,[31,Ao]⟩
abbrev BMb : Edge := ⟨2406583,3,0,[Ahb]⟩
abbrev BNb : Edge := ⟨10159,4,1,[127]⟩
abbrev BOb : Edge := ⟨33292033,1,0,[127,Ac]⟩
abbrev BPb : Edge := ⟨Arb,3,0,[43,Ai]⟩
abbrev BQb : Edge := ⟨15607,3,0,[Am]⟩
abbrev Za : List Edge := [Ba]
abbrev Zb : List Edge := [Bd]
abbrev Zc : List Edge := [Be]
abbrev Zd : List Edge := [Bc]
abbrev Ze : List Edge := [Bb]
abbrev Zf : List Edge := [BI,Ba]
abbrev Ua : Step := N Aj Aj []
abbrev Ub : Step := N Af 1703930 []
abbrev Uc : Step := N Ab 557054 []
abbrev Ud : Step := N Ai 278492 []
abbrev Ue : Step := N Aa 10750 []
abbrev Uf : Step := N Aa Aa []
abbrev Ug : Step := N Aab Aab []
abbrev Uh : Step := N AD AD []
abbrev Ui : Step := N Ab 688126 []
abbrev Uj : Step := N Ad 4980696 []
abbrev Uk : Step := N AV AV []
abbrev Ul : Step := N Akb Akb []
abbrev Um : Step := N Ad 7339974 []
abbrev Un : Step := N Ag 165673699 []
abbrev Uo : Step := N Ad 5242838 []
abbrev Up : Step := N Ak 4045822 []
abbrev Uq : Step := N Af 2818039 []
abbrev Ur : Step := N Afb Afb []
abbrev Us : Step := N Aa 23548 Zc
abbrev Ut : Step := N Ae 27642 []
abbrev Uu : Step := N AH 8422 Za
abbrev Uv : Step := N As As []
abbrev Uw : Step := N Ad 9699251 []
abbrev Ux : Step := N Af 1507323 []
abbrev Uy : Step := N Aa 12798 []
abbrev Uz : Step := N 7039 7039 []
abbrev UA : Step := N Al 46128894 []
abbrev UB : Step := N Alb Alb []
abbrev UC : Step := N AL AL []
abbrev UD : Step := N AK 8428 Za
abbrev UE : Step := N Aa 8702 []
abbrev UF : Step := N 3343 3343 []
abbrev UG : Step := N 5503 8254 Za
abbrev UH : Step := N AN AN []
abbrev UI : Step := N AA AA []
abbrev UJ : Step := N AC 4994558 Zd
abbrev UK : Step := N 199 199 []
abbrev UL : Step := N 635961343 834699262 []
abbrev cfg := fiveCfg [3,7,11,13,79,157,313]
def r0 : St := ⟨Ab,[31,439,607,Aa,Ac,Ab],0,⟨2056562911332674942965074886656000,1029929618363707914017366617058643⟩⟩
def l0 : List Step := [
N Ab 4456439 [BH,Bp,Bd,Bl,Bc],N 856893 8890264 [Bp,Bd,Bl,Bc],N 4690114 48659932 [Bh],N Ah 67108732 [Br],N Av Av [],N 4687595 48633797 [],N Ak 11687932 [Bc,Bn],N Ad 15990658 [Bn],N An 20678647 [Bh],N Ah 20971478 [],N An 13486074 [],N Ad 11272102 [],N Ap 6552793 [Bd,Bq,Bl,Bc],N 1086635 13311278 [Bq,Bl,Bc,Bs],N 2255423 27628931 [Bl,Bc,Bs],N 6049203 74102736 [Bn,Bs,Br],N 38053623 501832152 [BC,Br,Bkb],N 112363747 1587137926 [Bkb,⟨520029463,3,0,[31,Ay]⟩,BD],N Amb 2454192118 [BD,Bbb,Bm],N AQ 2943746045 [Bbb,Bm],N Agb 3086998910 [Bm],N At 4160749566 [],N At 3623878654 [],N Agb 2550129534 [Bm,BEb],N At 3221225470 [BEb],Ul,Ul,N At 2952790014 [BEb],Ul,N 520029463 1690095754 [BD],N AQ 1829896190 [],N AQ 1591214078 [],N 87893305 1159092959 [Bkb,⟨520029463,3,0,[31,Ay]⟩,BO],N Amb 1852833784 [BO,BD],N AX 2181021403 [BD,Bbb,Bm],N AQ 2466381822 [Bbb,Bm],N Agb 2550129534 [Bm],N At 3355443198 [],N At 3087007742 [],N Agb 2281694846 [Bm],N At 2684354558 [],N At 2550136830 [],N AQ 1989017598 [],N 520029463 1202568132 [BO],N AX 1543492069 [BD],N AQ 1591214078 [],N AX 1442829543 [BD],N AQ 1432092670 [],N Amb 601358333 [],N 23665667 245531294 [],N Av 75496894 [],N 4879116 59769171 [⟨27871231,11,0,[31,439]⟩,Bg],N 27871231 64452221 [Bg],N Ag 77594010 [],N Ag 71302604 [⟨66085303,3,0,[31,439,607]⟩],N 66085303 66085303 [],N Au 32505604 [BX],N Acb 40632002 [],N Ak 19330042 [Bc,Bn,Bs],N Ad 29884180 [Bn],N An 48100331 [Bg],N Ag 50331250 [],N An 24724469 [Bs],N Au 26410803 [BX],N Acb 31489801 [],N Au 20316002 [BX],N Acb 20316001 [],N Ad 18874219 [],N Au 12189601 [],N Ay 9436018 [Bl,Bc,Bs],N Ak 11013628 [Bc,Bn,Bs],N Ad 14417806 [Bn],N An 16632824 [],N An 12137466 [Bs],N Au 10158001 [],N Au 9650101 [],N Ad 10485677 [],N Au Au [],N Ak 7642109 [Bc,Bn],N Ad 8912825 [Bn],N An 9440251 [],N An 7642108 [],Um,N Af 6553581 [Bl,Bc],N Ak 7642109 [Bc,Bn],N Ad 8912825 [Bn],N An 9440251 [],N An 7642108 [],Um,N Ak 4495358 Zd,N Ad 4718554 [],N Ad 4456412 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d0 : ¬Viable cfg r0 :=
  close_chunk cfg r0 l0 [] (by decide +kernel)
    (closed_nil _)
def r1 : St := ⟨Ac,[31,439,607,Aa,Ac],0,⟨3922582457223272214822912000,1964438596348389172375753389⟩⟩
def l1 : List Step := [
N 211188 2191075 [Bcb,Bj,Bb,BH,Bp],N 1254185 13012169 [Bl,Bc,BE,By],N Ak 19330042 [Bc,Bn,BE,By],N Ad 39583432 [Bn,BE,By,Blb,Bg],N An 74622944 [BE,By,Blb,Bg,BC],N 53312145 603093640 [BC,Bdb,⟨260045791,5,0,[Aw]⟩],N 725471673 7526768607 [BD,Bm,⟨5091844993,1,0,[607,Ad]⟩],N 1686767645 17500214316 [Bm],N 7862340189 96313667315 [],N At 13421772793 [⟨5091844993,1,0,[607,Ad]⟩],N 5091844993 14639054354 [],N 5091844993 6364806241 [],N 296248422 3073577378 [BD,⟨2080366303,5,0,[Aeb]⟩,Bm],N AQ 3898474492 [⟨2080366303,5,0,[Aeb]⟩,Bm],N 2080366303 4810847075 [Bm],N At 7381975036 [],N At 5771362300 [],N 2080366303 3380595242 [Bm],N At 4966055933 [],N At 4160749566 [],N 260045791 747631648 [],N 24243445 206069282 [Blb,Bg,BC],N 95379326 900142389 [],N 87369023 824545154 [],N AT 359628643 [],N Apb 93453964 [Bg,BC],N Ag 127925261 [BC],N AT 165429175 [],N AT 107888593 [],N Ag 90176823 [BC],N AT 107888593 [],N AT 75522014 [],N Aw 65011448 [By,BF,Bg,Bdb],N 17474783 148535655 [Bg,Bdb],N 36466063 309961535 [Bdb,⟨260045791,5,0,[Aw]⟩],N 83050614 783790169 [],N 260045791 325057238 [],N Aeb 199097555 [],N AO 108691007 [Bg],Un,N Ag 83885417 [Bdb],N Aeb 85327523 [],N Aeb Aeb [],N AI 44747428 [Blb,Bg],N Apb 52821806 [Bg],N Ag 71302604 [],N Ag 50331250 [],N Apb 38600550 [Bg],N Ag 39845572 [],N Ag 37748437 [],N An 27421684 [BE,By],N Aw 40124252 [By,BF],N AI 53448317 [BF],N AO 87359127 [BC,Br],N AT 104292306 [Br],N Av 130022430 [],N Av 96468254 [],N AO 52821798 [],N AI 30453110 [],N Aw 26410900 [By,BF],N AI 28588634 [BF],N AO 34537329 [],N AO 29458310 [],N AI 19266253 [],N Ad 18874219 [BE,By],N Aw 23363488 [By,BF],N AI 24859682 [BF],N AO 28442506 [],N AO 26410898 [],N AI 17401777 [],N Aw 14729156 [By],N AI 11808349 [],N AI 10565365 [],N 1087051 11278153 [Bl,Bc,Bs],N Ak 16183291 [Bc,Bn,Bs],N Ad 26214193 [Bn],N An 38660079 [Bg],N Ag 39845572 [],N An 20678647 [Bs],N Au 21839702 [BX],N Acb 24379201 [],N Au 15237001 [],N Ad 15204232 [],N Au 9142201 [],R,N AS 2709643 [Bp],N Ap 3800620 [Bq,Bl],N Ay 5242232 [Bl,Bc],N Ak 5619198 Zd,N Ad 6815690 [],Uo,Up,N Ap 2817700 [Bq],N Ay 2883227 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d1 : ¬Viable cfg r1 :=
  close_chunk cfg r1 l1 [r0] (by decide +kernel)
    (closed_cons d0 (closed_nil _))
def r2 : St := ⟨Aa,[31,439,607,Aa],0,⟨29926929147516420096000,14987591430204920786259⟩⟩
def l2 : List Step := [
N 80876 687446 [Bf,Bcb,Bj,Bb,BH],R,N AB 968188 [Bj,Bmb,Bb],N Ai 1752866 [Bmb,Bv,Bb],N 507901 3174381 [Bv,Bb],N 1360345 11562932 [Bl],N Ak 17756666 [Bn],N An 26073077 [],N 1359901 14108972 [Bl],N Ak 22476793 [Bn,Bh],N An 32366578 [Bh],N Ah 41942957 [],N Ah 24117200 [],N AF 3047034 Ze,N 1255268 13023405 [Bl,BE],N Ak 19330042 [Bn,BE,Bh],N An 27421684 [BE,Bh],N Aw 40124252 [BF,Bh],N AO 52821798 [Bh],N Ah 75497323 [BC],N AT 82714587 [],N Ah 51380122 [],N Ah 31457218 [],N Aw 26410900 [BF,Bh],N AO 30474114 [Bh],N Ah 38797235 [],N Ah 29360070 [],N Ah 20971478 [],N Aw 14729156 [],N Ab 3735544 [Bd,Bl],N Af 6094830 [Bl],N Ak 6743038 [],N Ak 3821054 [],N 507901 1269752 [Bb,Bp],N Ab 2359291 [Bp,Bd],N Ap 2817700 [Bd,Bq],N Af 3801077 [Bq,Bl],N Ay 4849064 [Bl],N Ak 5169662 [],Up,N Ay 3145339 [],Uq,N Ap 1376086 [],N Ab 1605628 [Bp,Bd],N Ap 1769254 Zb,N Af 2228217 [Bq],N Ay 2227948 [],N Af 1769466 [],N Ai 950152 [Bv,Bb,BH],N AF 1212260 [Bb,BH],N Ab 2129915 [BH,Bd],N AS 2709643 Zb,N Af 3801077 [Bl],Up,Uq,N AS 1279553 [],N Ab 1507324 [BH,Bd],N AS 1618258 Zb,N Af 1966074 [],Ub,N AS 790312 [],N Ab 950270 [BH],N AS 790312 [],N AS AS []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d2 : ¬Viable cfg r2 :=
  close_chunk cfg r2 l2 [r1] (by decide +kernel)
    (closed_cons d1 (closed_nil _))
def r3 : St := ⟨607,[31,439,607],0,⟨3653189593202688000,1829763329288843949⟩⟩
def l3 : List Step := [
N 7437 52988 [Ba,Bo,⟨37633,1,0,[31,607]⟩],R,N Aq 95900 [BP],N AY 126974 [],N 37633 37633 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d3 : ¬Viable cfg r3 :=
  close_chunk cfg r3 l3 [r2] (by decide +kernel)
    (closed_cons d2 (closed_nil _))
def r4 : St := ⟨439,[19,31,439],0,⟨6008535515136000,3014437115797107⟩⟩
def l4 : List Step := [
N 561 3997 [⟨607,5,0,[19]⟩,⟨877,1,0,[439]⟩,Bnb,⟨3511,3,0,[439]⟩,Bt],R,N 1559 9743 [⟨1753,1,0,[877]⟩,Bt,Ba],N 14155 120317 [BP,⟨75391,7,0,[19,31]⟩],N AY 134909 [Bf],N Ac 172030 [],N 75391 80102 [],N As 17851 Zf,N AK 25782 Za,N Aa 69623 [Be,BFb],N Ae 139238 [BFb,Bf,Bob],N 63463 134858 [Bf,Bob],N Ac 180222 [Bob],N Afb 141634 [],Ur,N Ac 139262 [Bob],Ur,Ur,N 63463 67429 [],N Aa 32764 Zc,N Ae 44023 [],N Aa 16382 Zc,N Ae Ae [],N 1294 8653 [⟨3511,3,0,[439]⟩,Bz,Ba],N 3511 13385 [Bz,Ba],N AH 18330 Za,N Aa 36859 [Be,⟨28087,3,0,[3511]⟩],N Ae 53238 [⟨28087,3,0,[3511]⟩],N 28087 64950 [],N 28087 40374 [],Us,Ut,Uu,N Aa 15870 [],N Aa 12286 [],N 3511 4388 [Bt],N As 4710 [],Uv
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d4 : ¬Viable cfg r4 :=
  close_chunk cfg r4 l4 [r3] (by decide +kernel)
    (closed_cons d3 (closed_nil _))
def r5 : St := ⟨Ar,[11,607,991,Ar],0,⟨10542440949693284352000,5282926862134367945499⟩⟩
def l5 : List Step := [
N 1613 13710 [BJ,Bz,Ba],N 4373 41269 [Beb,Bz,Ba,Bo],N 30247 285455 [Bpb,Bf],N 116110 986935 [Bf,⟨427327,6,0,[11,607]⟩,Bb],N 1017297 10554456 [BG,BGb,Bc],N 2339957 19889634 Zd,N 5292752 44988392 [Bg],N Ag 48234114 [],N 2039647 21161337 Zd,N Ad 43515561 [⟨27348991,12,0,[11,607]⟩,Bg],N 27348991 34186238 [Bg],N Ag 35651302 [],N Ag 41942708 [],N Ad 13631380 [],N 427327 988193 Ze,N Ab 1900540 Zb,N Af 2424824 [BGb],N 2029567 2536958 [],N Ab 1507324 Zb,Ub,N Ac 475132 [⟨427327,6,0,[11,607]⟩],N 427327 427327 [],N 9757 101228 [Bo],N 19609 185059 [BK,Bf,BQ],N AU 140633 [Bf],N Ac 262142 [BQ],N AZ 359322 [],N Ac 253950 [BQ],N AZ 301054 [],N AZ 184516 [],N 9385 114966 [Be,Bo,BK],N 21978 248625 [BK,Bf],N AU 260172 [Bf],N Ac 401404 [],N Ac 376828 [],N Aq 201513 [BK,Bf,BQ],N AU 182823 [Bf,BQ],N Ac 303101 [BQ,Bj],N AZ 359322 [Bj],N Ai 393166 [],N Ai 311256 [],N AZ 194228 [],N Ac 278525 [BQ,Bj],N AZ 330188 [Bj],N Ai 344020 [],Ud,N AZ 213651 [],N AU AU [],N Aq 52198 [],N AH 18330 Za,N Aa 29692 [Be,Bo],N Ae 34809 [Bo],N Aq 44915 [Bqb],N 40927 43484 [],N Aq 32776 [],N Aa 22012 [Be,Bo],N Ae 22523 [Bo],N Aq 24278 [],N Aq 21850 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d5 : ¬Viable cfg r5 :=
  close_chunk cfg r5 l5 [] (by decide +kernel)
    (closed_nil _)
def r6 : St := ⟨991,[11,607,991],1,⟨8236281991947878400,4130513574772766181⟩⟩
def l6 : List Step := [
N 991 7060 [Brb,Bw,BR,BS,Bsb],N 1732 14722 [BR,BS,Bsb,Bz,Ba],N 113931 712068 [Bf,Bb],N 871257 7405684 [⟨900607,9,0,[AG]⟩,BGb,⟨3486337,1,0,[991,AG]⟩,Bc],N 26735104 227248384 [⟨28819423,5,0,[900607]⟩,Br,⟨153866623,7,0,[991,Ao]⟩],N 369660579 3142114921 [BHb,Bm],N 882798216 7503784836 [Bm],N At 15300820984 [],N At 4563402749 [],N Av 390067289 [⟨153866623,7,0,[991,Ao]⟩],N 153866623 413516548 [],N 153866623 173099950 [],N 2029567 12684793 Zd,N Ad 20709212 [],N 3486337 7408465 Zd,Uw,N Ad 8912825 [],N Ab 1212413 [⟨900607,9,0,[AG]⟩,Bd],N 900607 1294622 Zb,Ux,N Af 1245180 [],N 5119 23035 [Bz,Ba],N AH 35671 Za,N Aa 92660 Zc,N Ae 154595 [Bf],N Ac 188414 [],N Aa 44026 Zc,N Ae 56309 [],N 7039 14957 [Bz,Ba],N AH 21303 Za,N Aa 51193 Zc,N Ae 80880 [⟨56311,3,0,[7039]⟩],N 56311 84466 [],N Aa 28156 Zc,N Ae 34809 [],N AH 19817 Za,N Aa 32764 [Be,BY],N Ae 40952 [BY],N 20479 51197 [],N 20479 38398 [],N Aa 23548 [Be,⟨19819,2,1,[991]⟩,BY],N Ae 25594 [⟨19819,2,1,[991]⟩,BY],N 19819 19819 [],N 20479 28158 [],N 19819 19819 [],N 20479 24318 [],R,N AG 8684 [Btb,Bz,Ba],N 3517 11430 [Bz,Ba],N AH 14863 Za,N Aa 29692 [Be,Bo],N Ae 37880 [Bo],N Aq 48557 [],N Aq 33990 [],N Aa 20477 [Be,Bo],N Ae 21499 [Bo],N Aq 23064 [],N Aq 20636 [],Uu,Uy,Ue,N 5119 8318 [Bz,Ba],Uu,Uf,Uf,Uz
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d6 : ¬Viable cfg r6 :=
  close_chunk cfg r6 l6 [r5] (by decide +kernel)
    (closed_cons d5 (closed_nil _))
def r7 : St := ⟨Au,[11,Ao,Ae,Ax,Ab,Au],0,⟨517380727030821021153715412137219854707024634447057125376000,259104356357083568736928001666017385496113702336208728663337⟩⟩
def l7 : List Step := [
N Au 36568804 [BIb,BX,Bh,Bk],N Aqb 39281788 [BX,Bh,Bk],N Acb 49774202 [Bh,Bk],N Ah 75497323 [Bk],N Al 90161020 [],N Al 56612734 [],N Ah 51380122 [Bk],N Al 54515966 [],N Al 39838590 [],N Acb 43679402 [Bh,Bk],N Ah 57671566 [Bk],N Al 64999806 [],UA,N Ah 45088678 [Bk],UA,N Al 37741822 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d7 : ¬Viable cfg r7 :=
  close_chunk cfg r7 l7 [] (by decide +kernel)
    (closed_nil _)
def r8 : St := ⟨Ah,[11,31,Ao,Ae,Ax,Ac,Ah],0,⟨1068146967803199736237977859458831934584705308038048776192000,534928217632873935090394867515777102022143058520260243985271⟩⟩
def l8 : List Step := [
N Ah 35651513 [Bk],N Al 35645054 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d8 : ¬Viable cfg r8 :=
  close_chunk cfg r8 l8 [] (by decide +kernel)
    (closed_nil _)
def r9 : St := ⟨Ab,[11,31,Ao,Ae,Ax,Ac,Ab],0,⟨63666642018302936669108347351905536387078147801088000,31884269107207922515382640072280137972038753974386537⟩⟩
def l9 : List Step := [
N 2156608 30462088 [Bc,BL,⟨5586943,14,0,[11,31]⟩,⟨6618127,4,0,[11,31,Ao]⟩,Bs,BIb,Bub,Bh],N 4439107 62702386 [BL,⟨5586943,14,0,[11,31]⟩,⟨6618127,4,0,[11,31,Ao]⟩,BIb,Bub,Bh,⟨32505793,1,0,[31,Ab]⟩,Bk,Bg,BM],N 57117505 753237097 [⟨738197503,26,0,[11]⟩],N 738197503 738197503 [],N 21606800 264683300 [Bk,Bg],N 60701923 800506609 [BHb],UL,N 60682682 800252868 [BHb],UL,N 13482480 139880730 [Bh,Bk,Bg],N 68655073 776660513 [],N Al 239031544 [Bg],N 68681375 776958054 [],N Ag 239073439 [],N Aqb 79417529 [Bub,Bh,⟨32505793,1,0,[31,Ab]⟩,Bk,Bg],N Adb 115780900 [Bh,Bg],N 32322778 335348821 [Bg],N 880765163 9137938565 [⟨1073733343,5,0,[Ag]⟩,Bm,⟨Aub,9,0,[Adb]⟩],N 4900843884 50846255296 [⟨Aub,9,0,[Adb]⟩,⟨33279899647,11,0,[Adb]⟩],N 11925514950 123727217606 [],N 33279899647 56159830654 [],N At 18253610999 [⟨Aub,9,0,[Adb]⟩],N Aub 22359932572 [],N Aub 9359971774 [],N Ag 180353647 [],N Ah 134217464 [Bk,Bg],N Al 194999417 [Bg,BJb],N Ag 379581513 [BJb,Bkb],N Anb 405757757 [],N Amb 422576126 [],N Anb Anb [],N Ag 195033595 [BJb],N Anb Anb [],N 32505793 87359318 [Bk,Bg],N Al 115322236 [Bg],Un,N Ag 115342448 [],N Al 102741628 [Bg],N Ag 134216668 [],N Ag 102759635 [],N Adb 80234132 [Bh,Bg],N Ah 119537428 [Bg],Un,N Ag 96468229 [],N Ah 90177358 [Bk,Bg,BM,Bfb],N Al 109031932 [Bg,BM,Bfb,BKb],N Ag 134216668 [BM,Bfb,BKb],N AL 118557343 [],N Aab 122912766 [],UB,N AL 83687536 [],Ug,UB,N Ag 109051042 [BM,Bfb,BKb],N AL 83687536 [],Ug,UB,N AL 62765652 [],Ug,N 32505793 62979973 [Bk,Bg],N Al 77580413 [Bg],N Ag 90176823 [],N Ag 77594010 [],N Al 77580413 [Bg,BM],N Ag 90176823 [BM,Bfb],N AL 59278671 [],Ug,UC,N Ag 77594010 [BM],UC,UC,N AD 49936773 [Bh,Bk,Bvb],N Ah 63963010 [Bk,Bvb],N Al 77580413 [Bvb,Br],N Aob 89043882 [Br],N Av 92273982 [],N Av 75496894 [],N Aob 69791151 [Br],N Av 71302622 [],N Al 52419198 [Bvb],N Aob 57758194 [],N Aob 50538419 [],N 5586943 44695544 [Bh,Bk],N Ah 54525844 [Bk],N Al 60806270 [],UA,N 6618127 32677001 [Bh],N Ah 41942957 [Bk],N Al 41935358 [],R,N Aqb 31596221 [Bub,Bh],N Adb 30468658 [Bh],N Ah 38797235 [],N Ah 38797235 [Bk],N Al 37741822 [],N Adb 29453036 [Bh],N Ah 35651513 [],R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d9 : ¬Viable cfg r9 :=
  close_chunk cfg r9 l9 [r7,r8] (by decide +kernel)
    (closed_cons d7 (closed_cons d8 (closed_nil _)))
def r10 : St := ⟨Ac,[11,31,Ao,Ae,Ax,Ac],0,⟨121434482609372971857277579025088379644542976000,60814533084375394612841134859876628587088281751⟩⟩
def l10 : List Step := [
N 421755 5166498 [Bb,BA,⟨1654531,2,0,[11,31,Ao]⟩,BG,Bc,BL],R,N 1016648 10547723 [Bc,BL,Bs],N Ad 13631380 [BL],N AD 15642844 [],N AD 11130485 [],N Au 8634301 [],N 1654531 4756776 Zd,N Ad 4718554 [],N AP 5511675 [Bc,BL],N Ad 6029264 [BL],Uh,Uh,N Ad 5504980 [BL],Uh,Uh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d10 : ¬Viable cfg r10 :=
  close_chunk cfg r10 l10 [r9] (by decide +kernel)
    (closed_cons d9 (closed_nil _))
def r11 : St := ⟨Ax,[11,31,Ao,Ae,Ax],0,⟨926471577525123381479473716927248990208000,463981606033183500643476702396995739615081⟩⟩
def l11 : List Step := [
N 99994 1037437 [Bf,Bcb,BLb,⟨349183,10,0,[11,31]⟩,Bb,BA],R,N AB 1698296 [Bmb,Bb,BA],N 507901 2507760 [Bb,BA,BG],N Ab 5930996 [BA,Bd,BG],N 1251483 12984135 [],N Af 9895907 [BG],N AP 15297713 [],N AP 6186574 [],N AJ 3243433 [],N AP 2024697 [],N Ab 3047417 [BA,Bd,BG],N AJ 3874100 Zb,N Af 5636079 [],N Af 3801077 [BG],N AP 3824428 [],N AP 2699596 [],N AJ 1801907 [],N Ahb 1203292 [Bb,BA],N Ab 2129915 [BA,Bd,BG],N AJ 2477622 [Bd,BMb],N Af 3407862 [BMb],N 2406583 3760285 [],N 2406583 2406583 [],N Af 2818039 [BG,BMb],N AP 2249663 [],N 2406583 2707405 [],N AP AP [],N AJ 1036096 [],N 349183 1134844 Ze,N Ab 1998844 Zb,N Af 2424824 [],N Ab 1507324 [BA,Bd],N AJ 1531621 Zb,Ub,N Af 1638394 [],N AJ 855905 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d11 : ¬Viable cfg r11 :=
  close_chunk cfg r11 l11 [r10] (by decide +kernel)
    (closed_cons d10 (closed_nil _))
def r12 : St := ⟨Ae,[11,31,Ao,AR,Ae],0,⟨22649901660598557145498575125348352000,11343461507302239460271293117790766927⟩⟩
def l12 : List Step := [
N 29028 328379 [Bpb,BP,Bf,Bcb,BLb],R,N AY 539639 [Bf,Bb],N Ac 1114103 [Bb,BA],N Ab 1605628 [BA,Bd],N AJ 1666764 Zb,N Af 1769466 [],Ub,N AJ 991048 [],Ui,N Ac 524284 [Bcb,BLb,⟨349183,10,0,[11,31]⟩],N AB 539645 [Bmb,Bb],N 507901 539644 Ze,Ui,N Ab 655358 [],N Ahb 507638 [],N 349183 480126 [],N AB 365054 [],N Ahb Ahb []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d12 : ¬Viable cfg r12 :=
  close_chunk cfg r12 l12 [r11] (by decide +kernel)
    (closed_cons d11 (closed_nil _))
def r13 : St := ⟨Aa,[11,31,Ao,AR,Aa],0,⟨1382609062422082599529884942336000,692476741792457082001788237457467⟩⟩
def l13 : List Step := [
N 10471 138085 [Be,Bpb,BP,Bf],R,N Ax 155942 [BP,Bf],N AY 194428 [Bf],N Ac 278525 [Bj],Ud,N Ac 196606 [],N AY 134909 [Bf],N Ac 172030 [],N Ac Ac []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d13 : ¬Viable cfg r13 :=
  close_chunk cfg r13 l13 [r12] (by decide +kernel)
    (closed_cons d12 (closed_nil _))
def r14 : St := ⟨AR,[11,31,Ao,AR],0,⟨168775520315195629825425408000,84541172236901120986666858437⟩⟩
def l14 : List Step := [
N AR 40904 [Ba,Bpb],R,N Ax Ax []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d14 : ¬Viable cfg r14 :=
  close_chunk cfg r14 l14 [r13] (by decide +kernel)
    (closed_cons d13 (closed_nil _))
def r15 : St := ⟨Az,[11,31,Ao,Az],0,⟨33002643784746896719872000,16534553537434211028098349⟩⟩
def l15 : List Step := [
N Az 20456 [Bt,Beb,Ba],N 6207 58578 Zf,N 28541 269355 [BFb,BK,Bf],N 63463 539435 [BK,Bf,Bb],N AU 604724 [Bf,Bb],N 362215 3078827 Ze,N 1171735 12156750 Zd,N Ad 16777084 [],N Ab 917502 [],N Ac 876536 Ze,N Ab 1310717 Zb,N Af 1310716 [],N Ab Ab [],N AU 281267 [Bf],N Ac 532475 Ze,Uc,N Ac 425980 [⟨349051,2,0,[11,AK]⟩],N 349051 349051 [],N 25636 290007 [BK,⟨126943,5,0,[As]⟩,Bf,Bj],N AU 323457 [⟨126943,5,0,[As]⟩,Bf,Bj],N 126943 436366 [Bf,Bj],N Ac 704506 [Bj,Bb],N Ai 950152 [Bv,Bb],N AF 1212260 Ze,N Ab 1802236 Zb,N Af 2031610 [],N Ab 1409020 Zb,N Af 1441787 [],N Ab 950270 [],N Ai 556985 [Bv,Bb],N AF 556984 Ze,Uc,Uc,N Ac 532475 [Bj,Bb],N Ai 556985 [Bv,Bb],N AF 556984 Ze,N Ab 753662 [],Ui,Uc,N Ai 327638 [],N 126943 388762 [Bf,Bj],N Ac 532475 [Bj,Bb],N Ai 655277 [Bv,Bb],N AF 655276 Ze,N Ab 851966 [],N Ab 786430 [],N Ab 622590 [],N Ai 409548 [],N Ac 450556 [Bj],N Ai 507840 [],N Ai 294874 [],R,N Aa 36859 Zc,N Ae 50166 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d15 : ¬Viable cfg r15 :=
  close_chunk cfg r15 l15 [r14] (by decide +kernel)
    (closed_cons d14 (closed_nil _))
def r16 : St := ⟨Ar,[11,31,Ao,Ar],0,⟨12901737210612547584000,6466387773732581551857⟩⟩
def l16 : List Step := [
N Ar 10232 [BJ,Bt,Ba],R,N As 15124 Zf,N AK 19832 Za,N Aa 36859 Zc,N Ae 47095 [Bqb],N 40927 46042 [],N Aa 25084 Zc,N Ae 28666 [],N Aa 14846 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d16 : ¬Viable cfg r16 :=
  close_chunk cfg r16 l16 [r15] (by decide +kernel)
    (closed_cons d15 (closed_nil _))
def r17 : St := ⟨Ao,[11,31,Ao],1,⟨10079482195791052800,5055815303934778383⟩⟩
def l17 : List Step := [
N Ao 6519 [Bw,BR,Bt,BS],R,N AG 8684 [Btb,Bt,Ba],N 3517 8792 [Bt,Ba],N As 13636 Zf,N AK 18344 Za,N Aa 40442 Zc,N Ae 53238 [],Us,Ut,Uy,N As 8429 Zf,UD,N Aa 16382 [⟨14071,3,0,[AG]⟩,Be],N 14071 17588 Zc,N Ae 17404 [],N Ae Ae [],N Aa 12286 [],Uf,N As 7438 [BS,Bsb],N 5119 8318 Zf,UD,N Aa 9726 [],N Aa 9214 [],Uz,N 5119 6718 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d17 : ¬Viable cfg r17 :=
  close_chunk cfg r17 l17 [r16] (by decide +kernel)
    (closed_cons d16 (closed_nil _))
def r18 : St := ⟨607,[11,31,607],1,⟨8302703620915200,4168025807036091⟩⟩
def l18 : List Step := [
N 607 3793 [⟨619,2,1,[31]⟩,Bnb,Brb,Bw,BR],N 1256 8399 [⟨4951,3,0,[619]⟩,Ba],N 4951 10520 [Ba,⟨9901,1,0,[4951]⟩],N Aa 18941 [⟨9901,1,0,[4951]⟩,Be],N 9901 22895 [Be,Bo,Bwb],N Ae 26618 [Bo,Bwb],N Aq 32776 [Bwb],N 19801 45789 [],N 19801 32176 [],N Aq 24278 [Bwb],N 19801 27226 [],N 19801 24751 [],N Ae 18428 [],N 9901 11138 [],N Aa 11774 [],R,R,N Ar 6314 [BJ,Bt],N Az 8310 [Bt,Beb,Ba],N As 8429 [Beb,BI,Ba],N AR 10864 Zf,N AK 11899 Za,N Aa 20477 [Be,Bo],N Ae 20476 [Bo],N Aq 20636 [],N Aq Aq [],N Aa 15358 [],UD,Uy,N Aa 11262 [],N AR 8308 Za,Ue,UE,N As 7190 [],N AG 4067 [Btb,Bt],N 3517 4176 [Bt],Uv,Uv
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d18 : ¬Viable cfg r18 :=
  close_chunk cfg r18 l18 [r6,r17] (by decide +kernel)
    (closed_cons d6 (closed_cons d17 (closed_nil _)))
def r19 : St := ⟨31,[11,19,31],1,⟨13655762534400,6866599352613⟩⟩
def l19 : List Step := [
N 246 2321 [⟨379,2,1,[19]⟩,⟨439,3,1,[11]⟩,⟨607,5,0,[19]⟩,⟨619,2,1,[31]⟩,Bnb,Bw,BR,⟨2089,1,1,[11,19]⟩],N 703 5316 [⟨757,1,0,[379]⟩,Bnb,Bt],N 9933 75118 [⟨24223,5,0,[757]⟩,⟨46933,1,0,[31,757]⟩,BP],N 24223 140795 [BP,Bf],N AY 158717 [Bf],N Ac 245758 [],N Ac 155646 [],N 46933 52799 [],N AY 83326 [],N 2425 16217 [Bz,Ba],N AH 22789 Za,N Aa 58360 Zc,N Ae 102381 [],N Aa 29692 Zc,N Ae 40952 [],N As 6198 [],R,R,N 619 2785 [⟨1237,1,0,[619]⟩],N 1237 4484 [⟨2473,1,0,[1237]⟩,Bxb],N 2473 6645 [Bxb],N 3343 5641 [],UF,N 991 3034 [Bw,BR,⟨2089,1,1,[11,19]⟩],N Ar 4156 [BJ,Bxb],N Az 4954 [Bxb],UF,UF,N AG 2528 [],N 2089 2089 [],N Ar 2717 [BJ],N Az 2716 [],N AG AG [],N 2089 2089 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d19 : ¬Viable cfg r19 :=
  close_chunk cfg r19 l19 [r4,r18] (by decide +kernel)
    (closed_cons d4 (closed_cons d18 (closed_nil _)))
def r20 : St := ⟨43,[19,43],1,⟨18776673484800,9524637811689⟩⟩
def l20 : List Step := [
N 77 481 [BB,Byb,⟨379,2,1,[19]⟩],N 200 1700 [⟨379,2,1,[19]⟩,⟨607,5,0,[19]⟩,Bgb,Bw],N 427 3042 [⟨757,1,0,[379]⟩],N 983 8355 [BT,Ba],UG,Ue,Uf,N 607 2731 [Bgb,Brb,Bw,Bzb],N 859 3274 [Brb],N Ao 5988 [],N Ao 3714 [Bw,Bzb],N Ar 5755 [BJ,BT],N Az 7830 [Beb,BT],N AR 8308 [BT,Ba],UG,N Aa 11774 [],N Aa 9214 [],UG,UE,N 5503 5503 [],N 2539 2856 [],N Ar 3676 [BJ],N Az 4154 [],N 2539 2539 [],N 859 1718 [],N Ar 1918 [],N 160 1070 [Bgb],N 859 859 [],N 379 379 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d20 : ¬Viable cfg r20 :=
  close_chunk cfg r20 l20 [] (by decide +kernel)
    (closed_nil _)
def r21 : St := ⟨19,[11,19],1,⟨426742579200,221503204923⟩⟩
def l21 : List Step := [
N 27 168 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩,⟨43,2,0,[11]⟩,BAb,BB,Byb],R,N 108 722 [BAb,BB,⟨439,3,1,[11]⟩],N 262144 1064960 [⟨516223,7,0,[37,109]⟩,Bb],N 532610 1131796 [],N 524290 3276812 Zb,N 1048588 6553675 [],N 772 8009 [Bw,⟨1627,2,0,[11,37]⟩,BR,Bzb,BS,Bsb],N 1954 16609 [BJ,Ba,BU],N 8294 86050 [BU,⟨37591,3,0,[37,127]⟩],N 70684 534547 [BK,Bf,Bb],N 190148 772476 Ze,N Ab 1802236 Zb,N Af 2621432 [],N 153422 1304087 Ze,N Ab 2359291 Zb,Uq,N Ab 589822 [],N 37591 86928 [⟨75181,1,0,[37591]⟩],N 75181 84578 [],N Aa 28156 [BU,Be],N AM 30540 [Be,BBb],N Ae 40952 [BBb,Bqb],N 18793 54029 [Bqb],N 40927 61390 [],N 40927 40927 [],N 18793 39934 [],N Ae 32762 [],N AM 14682 [],N 1627 9456 [Bzb,⟨3253,1,0,[1627]⟩,BS,Ba],N 3509 15790 [⟨5077,1,0,[2539]⟩,Ba],N 11368 61103 [],N Aa 44026 Zc,N Ae 73714 [],N 3253 17484 [BS,Ba,BNb],N 5681 40477 Za,N 18548 175046 [Bf],N Ac 237566 [],N Aa 36859 [BNb,Be,BY],N 10159 45715 Zc,N Ae 88047 [],N Ae 50166 [BY,⟨40639,6,1,[127]⟩],N 20479 66556 [],N 40639 40639 [],N 20479 47357 [],N 10159 13333 [],N 5119 13756 Za,Us,Ut,N Aa 14846 [BNb],N 10159 10159 [],N AG 8684 [Btb,Ba],N 3517 14287 [Ba,BU],N Aa 28156 [BU,Be],N AM 32302 [Be,BBb],N Ae 47095 [BBb],N 18793 76346 [],N 18793 43458 [],N Ae 34809 [],N AM 9984 [],N Aa 13310 [BU],N AM AM [],N 2539 8251 [⟨5077,1,0,[2539]⟩,Ba],N 5077 8249 Za,N Aa 13822 [],N Aa 9726 [],N 5119 8318 Za,N Aa 9726 [BU],N AM AM [],Uz,N 439 466 [],R,N 109 129 [BB],N 127 340 [Byb],N 151 518 [],N 127 293 [Byb],N 151 405 [],N 151 188 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d21 : ¬Viable cfg r21 :=
  close_chunk cfg r21 l21 [r19,r20] (by decide +kernel)
    (closed_cons d19 (closed_cons d20 (closed_nil _)))
def r22 : St := ⟨Ai,[43,127,Am,AE,Ac,Ai],0,⟨132452584314499793437606539916019270418432000,66332452641959364955140839652495762546783363⟩⟩
def l22 : List Step := [
N 334306 4095248 [Bv,Bb,Bi,Bu],N 922790 11304177 [Bu,Bc,BZ,Bhb,Bx],N AC 14484220 [Bc,Bx],N Ad 20709212 [Bx,BN],N AA 19572222 [],UH,N AA 12582142 [],N Ad 14417806 [BZ,Bhb,Bx],N AW 13875510 [],N Aib 12751734 [],N AA 12582142 [],N AW 9911078 [],N Aib Aib [],UI,N 922586 13031527 [Bd,Bu,Bc,BZ,Bhb,Bx],N 7678598 108460196 [BZ,Bhb,Bx,BN,BOb,Br,BPb],N 243272974 2980093931 [Bbb,Bm,BCb],N Agb 3221216254 [Bm,BCb],N At 4563402749 [BCb],N Ajb 4091293306 [],N Ajb Ajb [],N At 3892314110 [BCb],N Ajb 3409411088 [],N Ajb Ajb [],N 26948722 355386271 [BOb,Br,⟨206499967,7,0,[127,AE]⟩],N 141436851 1732601424 [],N Av 570420983 [⟨206499967,7,0,[127,AE]⟩,BO],N 206499967 632406148 [BO],N AX 637529332 [],N AX 570420982 [],N 206499967 309749950 [],N 24497998 323067348 [Br,⟨255721471,17,0,[Am]⟩],N Av 507506904 [⟨255721471,17,0,[Am]⟩],N 255721471 591355901 [⟨511442941,1,0,[255721471]⟩,BO],N 511442941 607338492 [BO],N AX 603975157 [],N AX 603975157 [],N 255721471 319651838 [],N AN 181348017 [BOb,Br],N 33292033 251770999 [],N Av 218102140 [],N 33292033 126925875 [BPb],N Arb 107072341 [],N Av 121633886 [BPb],N Arb 107072341 [],N Arb 95801569 [],N AC 17980411 [Bc,Bx,Bh,BN],N Ad 24379199 [Bx,Bh,BN],N AA 25863293 [Bh,⟨Asb,1,0,[AA]⟩],N Ah 26214348 [⟨Asb,1,0,[AA]⟩],N Asb 27960316 [],N Asb 25164284 [],N Ah 26214348 [BN],N AN 22941616 [],N AN 21849158 [],N AA 15378174 [],N Ah 17825756 [BN],UH,UH,N Ad 16777084 [BZ,Bhb,Bx],N AW 16848833 [Bh],N Ah Ah [],N Aib 15436310 [],N AA 15378174 [],N AW 12388848 [],N Aib 11409446 [],UI,N Aj 6596878 [Bu,Bc],N AC 7741566 Zd,Uw,N Ad 7602116 [],N AC 4245374 Zd,N Ad Ad []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d22 : ¬Viable cfg r22 :=
  close_chunk cfg r22 l22 [] (by decide +kernel)
    (closed_nil _)
def r23 : St := ⟨Ac,[43,127,Am,Aa,AE,Ac],0,⟨505328196780383169933488508408692736000,253070083445408109370231847013272096733⟩⟩
def l23 : List Step := [
N 146919 1799757 [BV,Bj,Bb,Bi,Bp],N 356879 4371767 [Bb,Bi,Bp,Bc],N 1117674 15787145 [Bc,Bx],N Ad 22544206 [Bx,Bh,BN],N AA 21669246 [Bh],N Ah 23068626 [⟨Asb,1,0,[AA]⟩],N Asb 23766268 [],N Ah 23068626 [BN],N AN 19664242 [],N AN 18571784 [],N AA 14679166 [],N 729146 7564889 [Bp,Bc],N 2394213 24839959 [Bc,⟨Atb,5,0,[Aj]⟩],N 5578700 57879012 [⟨Atb,5,0,[Aj]⟩,Bg],N Atb 76890766 [Bg],N Ag 96468229 [],N Ag 71302604 [],N Atb 25164250 [],N Ad 8912825 [],N Ap 6552793 [Bq,Bc],N Ay 9436018 Zd,N Ad 11272102 [Bx],UI,Um,N Ad 4456412 [],R,N Ab 3047417 [Bi,Bp,Bd],N Aj 3757162 [Bp,Bd],N Ap 5176706 [Bd,Bq,Bu,Bc],N Af 7929833 [Bq,Bu,Bc],N Ay 11270799 [Bu,Bc],N AC 14484220 Zd,N Ad 20709212 [],N Ad 14417806 [],N AC 9239933 Zd,N Ad 11272102 [],Uw,N Ay 6028567 [Bu,Bc],N AC 6742654 Zd,N Ad 7602116 [],N Ad 6553548 [],UJ,Uo,Uj,N Af 5177328 [Bu,Bc],UJ,Uo,Uj,N Ap 3604036 [Bd,Bq],N Af 4718578 [Bq,Bu,Bc],N Ay 5635399 [Bu,Bc],N AC 5993470 Zd,N Ad 6553548 [],N Ad 6029264 [],UJ,Uj,Uj,N Ay 4062730 [Bu],N AC 4245374 Zd,N Ad Ad [],N Af 3604469 [],N Aj 1878580 [Bp],N Ap 2424533 [Bq],N Ay 2359004 [],N Ap 2096894 [Bq],N Ay Ay []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d23 : ¬Viable cfg r23 :=
  close_chunk cfg r23 l23 [r22] (by decide +kernel)
    (closed_cons d22 (closed_nil _))
def r24 : St := ⟨AE,[43,127,Am,Aa,AE],0,⟨3855348181002679213970096652288000,1930786241391368871605708715225123⟩⟩
def l24 : List Step := [
N 69271 718686 [Bf,BV,Bj,Bb,Bi],R,N Abb 998908 [Bj,Bb,Bi],N Ai 1523519 [Bv,Bb,Bi],N AF 2129647 [Bb,Bi],N Ab 4456439 [Bi,Bd],N 729512 7568687 Zb,N 2397502 24874083 [⟨Atb,5,0,[Aj]⟩],N Atb 25164250 [],N Af 6553581 [],N Aj 2533900 [],N Ab 2588666 [Bi,Bd],N Aj 3145531 Zb,N Af 4718578 [],N Af 3211254 [],N Aj 1616453 [],N Ab 1409020 [Bi,Bp,Bd],N Aj 1485389 [Bp,Bd],N Ap 1572670 Zb,N Af 1835002 [],N Af 1572859 [],N Ap 1572670 Zb,Ub,N Af 1572859 [],N Aj 830070 [],N Ai 950152 [Bv,Bb,Bi],N AF 1212260 [Bb,Bi],N Ab 1802236 [Bi,Bd],N Aj 1878580 Zb,N Af 2424824 [],N Af 2097146 [],N Aj 1048510 [],N Ab 1409020 [Bi,Bd],N Aj 1398014 Zb,Ux,Ux,N Aj 786382 [],N Ab 950270 [Bi],N Aj 786382 [],Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d24 : ¬Viable cfg r24 :=
  close_chunk cfg r24 l24 [r23] (by decide +kernel)
    (closed_cons d23 (closed_nil _))
def r25 : St := ⟨Aa,[43,127,397,Am,Aa],0,⟨303475140192276386490089472000,151994508493377066173794278141⟩⟩
def l25 : List Step := [
N 10734 131491 [Bib,BQb,Be,BDb,Bf],R,N 34384 421204 [Bf,Bj],N Ac 589819 [Bj,⟨499423,5,0,[15607]⟩,Bb],N Ai 704422 [⟨499423,5,0,[15607]⟩,Bv,Bb,Bi],N 499423 749134 [Bv,Bb,Bi],N AF 819094 [Bb,Bi],N Ab 1212413 [Bi,Bd],N Aj 1135886 Zb,N Af 1179644 [],N Af 1245180 [],Ua,N Ab 1015806 [Bi],N Aj 873758 [],Ua,N AF 753567 [Bb,Bi],N Ab 1015806 [Bi],N Aj 873758 [],Ua,N Ab 884734 [Bi],N Aj 742694 [],Ua,N 499423 593064 Ze,N Ab 753662 [Bi],Ua,Ui,N Ai 458694 [],N 31142 381489 [BDb,Bf,BV],N 354612 3014202 Ze,N 1095736 11368261 [Bu,BZ],N AC 15233404 [],N AW 9415524 [],N Ac 532475 [BV,Bb],N Abb 624317 Ze,N Ab 720894 [Bi],Ua,N Ab 589822 [],N Abb 405806 [],N 34141 136564 [⟨68281,1,0,[34141]⟩,Bf],N 68281 183504 [Bf],N Ac 278525 [BV,Bj],N Abb 280942 [Bj],Ud,Ud,N Ac 180222 [],N Ac 139262 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d25 : ¬Viable cfg r25 :=
  close_chunk cfg r25 l25 [r24] (by decide +kernel)
    (closed_cons d24 (closed_nil _))
def r26 : St := ⟨Am,[43,127,397,Am],0,⟨37045305199252488585216000,18556282321252236134024451⟩⟩
def l26 : List Step := [
N 4645 43836 [BT,Ba,Bib,BQb,BDb],N 29823 281454 [Bf,BV],N Ac 475132 [BV],N Abb 530669 Ze,Uc,N Abb 280942 [],R,N AE 68278 [BQb],N 15607 132659 [Bf],N Ac 155646 [],N 15607 62428 [BDb],N 34141 55478 [],N 34141 34141 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d26 : ¬Viable cfg r26 :=
  close_chunk cfg r26 l26 [r25] (by decide +kernel)
    (closed_cons d25 (closed_nil _))
def r27 : St := ⟨397,[43,61,127,397],0,⟨18978127663551479808000,9511164695670033897501⟩⟩
def l27 : List Step := [
N 1373 11670 [⟨Am,5,0,[61]⟩,BT,Ba],R,N 5503 15820 [Ba,Bib,Bab],N Aa 25084 [Bib,Bab,Be],N AE 31757 [Bab,Be,⟨31231,9,0,[61]⟩],N AV 30986 Zc,N Ae 40952 [],N Ae 37880 [⟨31231,9,0,[61]⟩],N 31231 40990 [],N 31231 31231 [],N AV 22270 Zc,N Ae 26618 [],N Ae 28666 [],N AE 16672 [Bab],Uk,Uk,N Aa 17405 [Bib,Bab,Be],N AE 19054 [Bab,Be],Uk,N Ae 20476 [],Uk,N Ae 17404 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d27 : ¬Viable cfg r27 :=
  close_chunk cfg r27 l27 [r26] (by decide +kernel)
    (closed_cons d26 (closed_nil _))
def r28 : St := ⟨199,[43,61,127,199],0,⟨47683737848119296000,23957593691864065233⟩⟩
def l28 : List Step := [
N 307 2896 [⟨397,1,0,[199]⟩,Bjb,⟨Am,5,0,[61]⟩],R,N 838 8694 [BT,⟨6367,5,0,[199]⟩,Ba],N 5503 8254 [⟨6367,5,0,[199]⟩,Ba],N 6367 8356 Za,N Aa 13822 [],Ue,N 6367 8356 Za,N Aa 10238 [],UE,N Am 3170 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d28 : ¬Viable cfg r28 :=
  close_chunk cfg r28 l28 [r27] (by decide +kernel)
    (closed_cons d27 (closed_nil _))
def r29 : St := ⟨127,[43,61,127],2,⟨238418689240596480,120389918049568167⟩⟩
def l29 : List Step := [
N 127 1317 [BW,Bjb,Bgb,Bw],R,N 487 1765 [Bgb,Bw],N 859 1664 [Bw],N Ar 1918 [],N Ar 1838 [],N 859 1073 [],N Ar Ar []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d29 : ¬Viable cfg r29 :=
  close_chunk cfg r29 l29 [r28] (by decide +kernel)
    (closed_cons d28 (closed_nil _))
def r30 : St := ⟨61,[43,61],2,⟨1862646009692160,947952110626521⟩⟩
def l30 : List Step := [
N 61 518 [BB,BW,Bjb],R,N 199 571 [⟨397,1,0,[199]⟩,Bjb],N 397 694 [Bjb],N 487 974 [],N 487 608 [],N 487 517 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d30 : ¬Viable cfg r30 :=
  close_chunk cfg r30 l30 [r29] (by decide +kernel)
    (closed_cons d29 (closed_nil _))
def r31 : St := ⟨43,[31,43],2,⟨30042677575680,15540198534861⟩⟩
def l31 : List Step := [
N 43 249 [⟨61,1,0,[31]⟩,BB,BW],R,N 127 412 [BW],N 199 422 [⟨397,1,0,[199]⟩],N 397 446 [],UK
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d31 : ¬Viable cfg r31 :=
  close_chunk cfg r31 l31 [r30] (by decide +kernel)
    (closed_cons d30 (closed_nil _))
def r32 : St := ⟨31,[11,31],2,⟨682788126720,361399965927⟩⟩
def l32 : List Step := [
N 31 152 [⟨43,2,0,[11]⟩,⟨61,1,0,[31]⟩,BAb,BB],R,N 61 209 [BAb,BB,BW],N 109 197 [BB],N 127 388 [],N 127 340 [BW],N 199 298 [],UK,N 109 129 [BB],N 127 190 [],N 127 206 [BW],UK
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d32 : ¬Viable cfg r32 :=
  close_chunk cfg r32 l32 [r31] (by decide +kernel)
    (closed_cons d31 (closed_nil _))
def r33 : St := ⟨3,[11],2,⟨21337128960,11658063417⟩⟩
def l33 : List Step := [
N 10 85 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩,⟨43,2,0,[11]⟩],R,R,N 43 131 [BB],N 127 127 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d33 : ¬Viable cfg r33 :=
  close_chunk cfg r33 l33 [r21,r32] (by decide +kernel)
    (closed_cons d21 (closed_cons d32 (closed_nil _)))
end FiveLarge.ThreePacked.Tree11
namespace FiveLarge.ThreePacked
theorem closed_11 : ¬Viable (fiveCfg [3,7,11,13,79,157,313]) (fiveRoot [3,7,11,13,79,157,313] [11] 2) := Tree11.d33
end FiveLarge.ThreePacked

/-! Branches with 13 supplied by the power of two. -/
namespace FiveLarge.ThreePacked.Tree23
open FivePreorder
abbrev N := Step.node
abbrev R := Step.ref
abbrev Aa : Nat := 131071
abbrev Ab : Nat := 524287
abbrev Ac : Nat := 4194271
abbrev Ad : Nat := 67108351
abbrev Ae : Nat := 1048573
abbrev Af : Nat := 33554167
abbrev Ag : Nat := 38273023
abbrev Ah : Nat := 16777183
abbrev Ai : Nat := 2147483647
abbrev Aj : Nat := 3967
abbrev Ak : Nat := 2991103
abbrev Al : Nat := 1048447
abbrev Am : Nat := 8191
abbrev An : Nat := 2031103
abbrev Ao : Nat := 2096893
abbrev Ap : Nat := 1310719
abbrev Aq : Nat := 262111
abbrev Ar : Nat := 8126431
abbrev As : Nat := 16381
abbrev At : Nat := 5119
abbrev Au : Nat := 524221
abbrev Av : Nat := 12058531
abbrev Aw : Nat := 2373247
abbrev Ax : Nat := 16248823
abbrev Ay : Nat := 2620927
abbrev Az : Nat := 23928823
abbrev AA : Nat := 33292033
abbrev AB : Nat := 4746493
abbrev AC : Nat := 149503
abbrev AD : Nat := 16121887
abbrev AE : Nat := 48228331
abbrev AF : Nat := 253951
abbrev AG : Nat := 10485751
abbrev AH : Nat := 33548287
abbrev AI : Nat := 18541
abbrev AJ : Nat := 4261412863
abbrev AK : Nat := 66572383
abbrev AL : Nat := 94207
abbrev AM : Nat := 1279
abbrev AN : Nat := 10403839
abbrev AO : Nat := 9343
abbrev AP : Nat := 126943
abbrev AQ : Nat := 37067647
abbrev AR : Nat := 9492991
abbrev AS : Nat := 536866807
abbrev AT : Nat := 81919
abbrev AU : Nat := 5077759
abbrev AV : Nat := 519962623
abbrev AW : Nat := 7535167
abbrev AX : Nat := 655351
abbrev AY : Nat := 3438583
abbrev AZ : Nat := 16252861
abbrev Aab : Nat := 1074559
abbrev Abb : Nat := 429823
abbrev Acb : Nat := 2619391
abbrev Adb : Nat := 83885839
abbrev Aeb : Nat := 32243773
abbrev Afb : Nat := 3471487
abbrev Agb : Nat := 10477567
abbrev Ahb : Nat := 83230711
abbrev Aib : Nat := 1073733343
abbrev Ajb : Nat := 5242807
abbrev Akb : Nat := 16248703
abbrev Alb : Nat := 2147477503
abbrev Amb : Nat := 2149117
abbrev Anb : Nat := 65011447
abbrev Aob : Nat := 867871
abbrev Apb : Nat := 63926143
abbrev Aqb : Nat := 74135293
abbrev Arb : Nat := 8588877823
abbrev Asb : Nat := 942079
abbrev Atb : Nat := 11677
abbrev Aub : Nat := 1015423
abbrev Avb : Nat := 303792127
abbrev Awb : Nat := 1483357
abbrev Axb : Nat := 741679
abbrev Ayb : Nat := 153064063
abbrev Azb : Nat := 499423
abbrev AAb : Nat := 7933
abbrev ABb : Nat := 32505727
abbrev ACb : Nat := 3438223
abbrev ADb : Nat := 8126401
abbrev AEb : Nat := 23928577
abbrev AFb : Nat := 46350427
abbrev AGb : Nat := 4898937727
abbrev AHb : Nat := 63487
abbrev AIb : Nat := 2990059
abbrev AJb : Nat := 2966713
abbrev AKb : Nat := 306151423
abbrev ALb : Nat := 4632871
abbrev AMb : Nat := 73556113
abbrev ANb : Nat := 730111
abbrev AOb : Nat := 45631
abbrev APb : Nat := 8123383
abbrev AQb : Nat := 20955133
abbrev ARb : Nat := 259979263
abbrev ASb : Nat := 6942967
abbrev ATb : Nat := 60293119
abbrev AUb : Nat := 83820511
abbrev AVb : Nat := 41937919
abbrev AWb : Nat := 15070333
abbrev AXb : Nat := 4159700983
abbrev AYb : Nat := 11960239
abbrev AZb : Nat := 235519
abbrev Aac : Nat := 167771839
abbrev Abc : Nat := 5200903
abbrev Acc : Nat := 2621119
abbrev Adc : Nat := 151895047
abbrev Aec : Nat := 34379203
abbrev Afc : Nat := 7873
abbrev Agc : Nat := 95657983
abbrev Ahc : Nat := 20968879
abbrev Aic : Nat := 186859
abbrev Ajc : Nat := 470947
abbrev Akc : Nat := 62983
abbrev Alc : Nat := 10471423
abbrev Amc : Nat := 912409
abbrev Anc : Nat := 167770111
abbrev Aoc : Nat := 26863
abbrev Apc : Nat := 260045791
abbrev Aqc : Nat := 1259659
abbrev Arc : Nat := 19396213
abbrev Asc : Nat := 1224734431
abbrev Atc : Nat := 5795263
abbrev Auc : Nat := 507901
abbrev Avc : Nat := 7995391
abbrev Awc : Nat := 4298233
abbrev Axc : Nat := 47857153
abbrev Ayc : Nat := 10155517
abbrev Azc : Nat := 880273663
abbrev AAc : Nat := 74167
abbrev ABc : Nat := 10076179
abbrev ACc : Nat := 16123903
abbrev ADc : Nat := 10485613
abbrev AEc : Nat := 747391
abbrev AFc : Nat := 373717
abbrev AGc : Nat := 6057343
abbrev AHc : Nat := 5113
abbrev AIc : Nat := 5368643551
abbrev AJc : Nat := 6125778943
abbrev AKc : Nat := 4127202943
abbrev ALc : Nat := 1530527743
abbrev AMc : Nat := 137437872127
abbrev ANc : Nat := 1951
abbrev AOc : Nat := 612366631
abbrev APc : Nat := 29911039
abbrev AQc : Nat := 7717486591
abbrev ARc : Nat := 163819
abbrev ASc : Nat := 23920471
abbrev ATc : Nat := 20479
abbrev AUc : Nat := 8321465311
abbrev AVc : Nat := 10729025407
abbrev AWc : Nat := 4718554
abbrev AXc : Nat := 167751679
abbrev AYc : Nat := 111087583
abbrev AZc : Nat := 31981567
abbrev Aad : Nat := 83771383
abbrev Abd : Nat := 1158217
abbrev Acd : Nat := 8596459
abbrev Add : Nat := 167771677
abbrev Aed : Nat := 16252801
abbrev Afd : Nat := 2182945087
abbrev Agd : Nat := 11960173
abbrev Ahd : Nat := 1342158847
abbrev Aid : Nat := 5839
abbrev Ajd : Nat := 1494781
abbrev Akd : Nat := 106569487
abbrev Ald : Nat := 436701037
abbrev Amd : Nat := 15990781
abbrev And : Nat := 2415919102
abbrev Aod : Nat := 109163611
abbrev Apd : Nat := 260046847
abbrev Aqd : Nat := 2663382751
abbrev Ard : Nat := 2130434143
abbrev Asd : Nat := 2989759
abbrev Atd : Nat := 32251903
abbrev Aud : Nat := 8182546303
abbrev Avd : Nat := 8912825
abbrev Awd : Nat := 4898908381
abbrev Axd : Nat := 8522758417
abbrev Ayd : Nat := 2684352511
abbrev Azd : Nat := 3086984191
abbrev AAd : Nat := 32505793
abbrev ABd : Nat := 20312191
abbrev ACd : Nat := 15607
abbrev ADd : Nat := 4980696
abbrev AEd : Nat := 75496894
abbrev AFd : Nat := 5767122
abbrev AGd : Nat := 167770877
abbrev AHd : Nat := 83885438
abbrev AId : Nat := 30146191
abbrev AJd : Nat := 102858748
abbrev AKd : Nat := 382730239
abbrev ALd : Nat := 40621759
abbrev AMd : Nat := 68718952447
abbrev ANd : Nat := 378583
abbrev AOd : Nat := 12058528
abbrev APd : Nat := 5242838
abbrev AQd : Nat := 2147205121
abbrev ARd : Nat := 79691166
abbrev ASd : Nat := 880185343
abbrev ATd : Nat := 40639
abbrev AUd : Nat := 574801
abbrev AVd : Nat := 35651302
abbrev AWd : Nat := 25165774
abbrev AXd : Nat := 9699251
abbrev AYd : Nat := 4456412
abbrev AZd : Nat := 137422045183
abbrev Aae : Nat := 88079710
abbrev Abe : Nat := 589822
abbrev Ace : Nat := 3086983363
abbrev Ade : Nat := 1341904897
abbrev Aee : Nat := 29198713
abbrev Afe : Nat := 39679
abbrev Age : Nat := 39845572
abbrev Ahe : Nat := 37748437
abbrev Aie : Nat := 6815690
abbrev Aje : Nat := 71302622
abbrev Ake : Nat := 6553548
abbrev Ale : Nat := 2818572286
abbrev Ame : Nat := 2449165183
abbrev Ane : Nat := 747440383
abbrev Aoe : Nat := 239288239
abbrev Ape : Nat := 98771621887
abbrev Aqe : Nat := 1224512503
abbrev Are : Nat := 4966055933
abbrev Ase : Nat := 3087007742
abbrev Ate : Nat := 216967
abbrev Aue : Nat := 249727
abbrev Ave : Nat := 34385887
abbrev Awe : Nat := 9265741
abbrev Axe : Nat := 10485677
abbrev Aye : Nat := 30146329
abbrev Aze : Nat := 46136979
abbrev AAe : Nat := 50331250
abbrev ABe : Nat := 2281694846
abbrev ACe : Nat := 2550136830
abbrev ADe : Nat := 17825756
abbrev AEe : Nat := 2228217
abbrev AFe : Nat := 1245180
abbrev AGe : Nat := 556984
abbrev AHe : Nat := 38797235
abbrev AIe : Nat := 55016887
abbrev AJe : Nat := 1531428991
abbrev AKe : Nat := 532610821
abbrev ALe : Nat := 14598559
abbrev AMe : Nat := 92273982
abbrev ANe : Nat := 4898342047
abbrev AOe : Nat := 622590
abbrev APe : Nat := 29209
abbrev AQe : Nat := 19592200063
abbrev ARe : Nat := 723973
abbrev ASe : Nat := 20971478
abbrev ATe : Nat := 155188061
abbrev AUe : Nat := 2952790014
abbrev AVe : Nat := 499711
abbrev AWe : Nat := 40665086
abbrev AXe : Nat := 40616959
abbrev AYe : Nat := 117211132
abbrev AZe : Nat := 7657144639
abbrev Aaf : Nat := 2281701374
abbrev Abf : Nat := 10159
abbrev Acf : Nat := 64502791
abbrev Adf : Nat := 5771362300
abbrev Aef : Nat := 18874330
abbrev Aff : Nat := 20709212
abbrev Agf : Nat := 12844954
abbrev Ahf : Nat := 13631380
abbrev Aif : Nat := 8388542
abbrev Ajf : Nat := 6029264
abbrev Akf : Nat := 1310717
abbrev Alf : Nat := 557054
abbrev Amf : Nat := 1114108
abbrev Anf : Nat := 357703
abbrev Aof : Nat := 47841278
abbrev Apf : Nat := 1310716
abbrev Aqf : Nat := 4860608503
abbrev Arf : Nat := 1530728239
abbrev Asf : Nat := 12244221943
abbrev Atf : Nat := 2965397503
abbrev Auf : Nat := 33302803
abbrev Avf : Nat := 912511
abbrev Awf : Nat := 192936508
abbrev Axf : Nat := 384303103
abbrev Ayf : Nat := 22544206
abbrev Azf : Nat := 2621432
abbrev AAf : Nat := 2424824
abbrev ABf : Nat := 556985
abbrev ACf : Nat := 50233342
abbrev ADf : Nat := 671083339
abbrev AEf : Nat := 120586009
abbrev AFf : Nat := 81330173
abbrev AGf : Nat := 96468254
abbrev AHf : Nat := 16636749061
abbrev AIf : Nat := 4294148101
abbrev AJf : Nat := 16249951
abbrev AKf : Nat := 48234114
abbrev ALf : Nat := 71302604
abbrev AMf : Nat := 39583432
abbrev ANf : Nat := 21458050807
abbrev AOf : Nat := 2684354558
abbrev APf : Nat := 6291406
abbrev AQf : Nat := 3221225470
abbrev ARf : Nat := 121633886
abbrev ASf : Nat := 1376251
abbrev ATf : Nat := 7602116
abbrev AUf : Nat := 75497323
abbrev AVf : Nat := 257917441
abbrev AWf : Nat := 68771743
abbrev AXf : Nat := 45449214
abbrev AYf : Nat := 95682557
abbrev AZf : Nat := 180353692
abbrev Aag : Nat := 7041480703
abbrev Abg : Nat := 23363551
abbrev Acg : Nat := 362203
abbrev Adg : Nat := 2064105853
abbrev Aeg : Nat := 47832991
abbrev Afg : Nat := 35651513
abbrev Agg : Nat := 20952577
abbrev Ahg : Nat := 15204232
abbrev Aig : Nat := 77594010
abbrev Ajg : Nat := 5504980
abbrev Akg : Nat := 11272102
abbrev Alg : Nat := 7864258
abbrev Amg : Nat := 5177328
abbrev Ang : Nat := 331347482
abbrev Aog : Nat := 44039843
abbrev Apg : Nat := 2227948
abbrev Aqg : Nat := 2588666
abbrev Arg : Nat := 1802236
abbrev Asg : Nat := 1409020
abbrev Atg : Nat := 1212413
abbrev Aug : Nat := 3014647
abbrev Avg : Nat := 1442527
abbrev Awg : Nat := 655358
abbrev Axg : Nat := 55017470
abbrev Ayg : Nat := 43057150
abbrev Azg : Nat := 128958847
abbrev AAg : Nat := 1605628
abbrev ABg : Nat := 3858284959
abbrev ACg : Nat := 205717498
abbrev ADg : Nat := 131563516
abbrev AEg : Nat := 241172479
abbrev AFg : Nat := 135422
abbrev AGg : Nat := 6122485471
abbrev AHg : Nat := 327619
abbrev AIg : Nat := 1777401343
abbrev AJg : Nat := 6576668668
abbrev AKg : Nat := 54525844
abbrev ALg : Nat := 28311496
abbrev AMg : Nat := 48234400
abbrev ANg : Nat := 77585077
abbrev AOg : Nat := 3407862
abbrev APg : Nat := 1114109
abbrev AQg : Nat := 753662
abbrev ARg : Nat := 27262922
abbrev ASg : Nat := 2861623
abbrev ATg : Nat := 6553581
abbrev AUg : Nat := 8522760703
abbrev AVg : Nat := 88506365
abbrev AWg : Nat := 7477757
abbrev AXg : Nat := 607576063
abbrev AYg : Nat := 9663676411
abbrev AZg : Nat := 62193662
abbrev Aah : Nat := 32505792
abbrev Abh : Nat := 74153982
abbrev Ach : Nat := 3178046
abbrev Adh : Nat := 64585726
abbrev Aeh : Nat := 4159668223
abbrev Afh : Nat := 85899272191
abbrev Agh : Nat := 104856798
abbrev Ahh : Nat := 147454
abbrev Aih : Nat := 1149601
abbrev Ajh : Nat := 724153
abbrev Akh : Nat := 60816927
abbrev Alh : Nat := 29884180
abbrev Amh : Nat := 23068626
abbrev Anh : Nat := 5368709117
abbrev Aoh : Nat := 2682256351
abbrev Aph : Nat := 125828158
abbrev Aqh : Nat := 134216668
abbrev Arh : Nat := 26214348
abbrev Ash : Nat := 19922904
abbrev Ath : Nat := 83885417
abbrev Auh : Nat := 4849064
abbrev Avh : Nat := 4718578
abbrev Awh : Nat := 3623878654
abbrev Axh : Nat := 1572859
abbrev Ayh : Nat := 1507323
abbrev Azh : Nat := 30408644
abbrev AAh : Nat := 15990658
abbrev ABh : Nat := 4126679071
abbrev ACh : Nat := 188973050
abbrev ADh : Nat := 71761918
abbrev AEh : Nat := 59801598
abbrev AFh : Nat := 6916925
abbrev AGh : Nat := 1342012159
abbrev AHh : Nat := 17264374
abbrev AIh : Nat := 76546046
abbrev AJh : Nat := 5839420
abbrev AKh : Nat := 3925822
abbrev ALh : Nat := 2339831803
abbrev AMh : Nat := 113245342
abbrev ANh : Nat := 275085427
abbrev AOh : Nat := 16777084
abbrev APh : Nat := 2097148
abbrev AQh : Nat := 1543221247
abbrev ARh : Nat := 47848425727
abbrev ASh : Nat := 66571722487
abbrev ATh : Nat := 873402073
abbrev AUh : Nat := 77580413
abbrev AVh : Nat := 4563402749
abbrev AWh : Nat := 57671566
abbrev AXh : Nat := 24117200
abbrev AYh : Nat := 1777399807
abbrev AZh : Nat := 205519324
abbrev Aai : Nat := 150993751
abbrev Abi : Nat := 243267772
abbrev Aci : Nat := 3758096382
abbrev Adi : Nat := 5439477
abbrev Aei : Nat := 10353408
abbrev Afi : Nat := 8126400
abbrev Agi : Nat := 3892314110
abbrev Ahi : Nat := 28049186
abbrev Aii : Nat := 2227949
abbrev Aji : Nat := 2097146
abbrev Aki : Nat := 83870717
abbrev Ali : Nat := 2359291
abbrev Ami : Nat := 1507324
abbrev Ani : Nat := 67108732
abbrev Aoi : Nat := 41942957
abbrev Api : Nat := 63963007
abbrev Aqi : Nat := 3211254
abbrev Ari : Nat := 1703930
abbrev Asi : Nat := 97517375
abbrev Ati : Nat := 29360070
abbrev Aui : Nat := 26919925
abbrev Avi : Nat := 25424374
abbrev Awi : Nat := 137543551
abbrev Axi : Nat := 289439736
abbrev Ayi : Nat := 138739708
abbrev Azi : Nat := 55335402
abbrev AAi : Nat := 62914063
abbrev ABi : Nat := 12812189
abbrev ACi : Nat := 37062967
abbrev ADi : Nat := 56622656
abbrev AEi : Nat := 14319505
abbrev AFi : Nat := 11141110
abbrev AGi : Nat := 26404337
abbrev AHi : Nat := 110034940
abbrev AIi : Nat := 6356093
abbrev AJi : Nat := 10028570
abbrev AKi : Nat := 482339839
abbrev ALi : Nat := 153092092
abbrev AMi : Nat := 2883227
abbrev ANi : Nat := 2158046
abbrev AOi : Nat := 65011198
abbrev APi : Nat := 3551934
abbrev AQi : Nat := 142605245
abbrev ARi : Nat := 741606847
abbrev ASi : Nat := 29197087
abbrev ATi : Nat := 102759635
abbrev AUi : Nat := 1760559103
abbrev AVi : Nat := 275086687
abbrev AWi : Nat := 7077832
abbrev AXi : Nat := 3506168
abbrev AYi : Nat := 85898166271
abbrev AZi : Nat := 16642930621
abbrev Aaj : Nat := 1929003007
abbrev Abj : Nat := 3858006013
abbrev Acj : Nat := 373816831
abbrev Adj : Nat := 5043148
abbrev Aej : Nat := 545736271
abbrev Afj : Nat := 11958943
abbrev Agj : Nat := 8589934588
abbrev Ahj : Nat := 71916910
abbrev Aij : Nat := 24379199
abbrev Ajj : Nat := 18874219
abbrev Akj : Nat := 686657626111
abbrev Alj : Nat := 134216702
abbrev Amj : Nat := 109051070
abbrev Anj : Nat := 90176823
abbrev Aoj : Nat := 8187281404
abbrev Apj : Nat := 511703623
abbrev Aqj : Nat := 4026531838
abbrev Arj : Nat := 45088678
abbrev Asj : Nat := 10603200506
abbrev Atj : Nat := 14417806
abbrev Auj : Nat := 222461945
abbrev Avj : Nat := 10399252459
abbrev Awj : Nat := 28415476
abbrev Axj : Nat := 255950840
abbrev Ayj : Nat := 33554366
abbrev Azj : Nat := 239206393
abbrev AAj : Nat := 61948637
abbrev ABj : Nat := 27419888
abbrev ACj : Nat := 23357682
abbrev ADj : Nat := 196022902783
abbrev AEj : Nat := 549686607871
abbrev AFj : Nat := 8254406143
abbrev AGj : Nat := 274842779647
abbrev AHj : Nat := 24373234
abbrev AIj : Nat := 23357510
abbrev AJj : Nat := 61740101887
abbrev AKj : Nat := 16077178
abbrev ALj : Nat := 382681183
abbrev AMj : Nat := 671006719
abbrev ANj : Nat := 6123642367
abbrev AOj : Nat := 165673699
abbrev APj : Nat := 96468229
abbrev AQj : Nat := 51242601
abbrev ARj : Nat := 2079833983
abbrev ASj : Nat := 11794171
abbrev ATj : Nat := 14221254
abbrev AUj : Nat := 13646167
abbrev AVj : Nat := 47447690
abbrev AWj : Nat := 6174015484
abbrev AXj : Nat := 1099376361463
abbrev AYj : Nat := 310377607
abbrev AZj : Nat := 3355443198
abbrev Aak : Nat := 1777393663
abbrev Abk : Nat := 117439614
abbrev Ack : Nat := 26214193
abbrev Adk : Nat := 10878944
abbrev Aek : Nat := 41942708
abbrev Afk : Nat := 13107188
abbrev Agk : Nat := 593007031
abbrev Ahk : Nat := 52625406
abbrev Aik : Nat := 209713543
abbrev Ajk : Nat := 12451828
abbrev Akk : Nat := 665845759
abbrev Alk : Nat := 13421772793
abbrev Amk : Nat := 82837340
abbrev Ank : Nat := 22108157
abbrev Aok : Nat := 22976852
abbrev Apk : Nat := 39186755071
abbrev Aqk : Nat := 69369854
abbrev Ark : Nat := 172228603
abbrev Ask : Nat := 11403580
abbrev Atk : Nat := 17129504
abbrev Auk : Nat := 43515561
abbrev Avk : Nat := 44866543
abbrev Awk : Nat := 9796632583
abbrev Axk : Nat := 24494569471
abbrev Ayk : Nat := 934306783
abbrev Azk : Nat := 100662526
abbrev AAk : Nat := 4527751166
abbrev ABk : Nat := 158334664
abbrev ACk : Nat := 301987579
abbrev ADk : Nat := 83230082
abbrev AEk : Nat := 90177358
abbrev AFk : Nat := 145915900
abbrev AGk : Nat := 57271142
abbrev AHk : Nat := 133211713
abbrev AIk : Nat := 12845019
abbrev AJk : Nat := 24502937023
abbrev AKk : Nat := 266286891007
abbrev ALk : Nat := 23924212771
abbrev AMk : Nat := 137412739231
abbrev ANk : Nat := 3086442493
abbrev AOk : Nat := 18792371
abbrev APk : Nat := 607551103
abbrev AQk : Nat := 10086302
abbrev ARk : Nat := 30852220
abbrev ASk : Nat := 10158038
abbrev ATk : Nat := 65003713
abbrev AUk : Nat := 612228103
abbrev AVk : Nat := 7784628220
abbrev AWk : Nat := 4966041727
abbrev AXk : Nat := 2181021403
abbrev AYk : Nat := 4126683103
abbrev AZk : Nat := 15300820984
abbrev Aal : Nat := 21474836479
abbrev Abl : Nat := 7381975036
abbrev Acl : Nat := 9854517245
abbrev Adl : Nat := 4794089470
abbrev Ael : Nat := 1039917313
abbrev Afl : Nat := 6979321852
abbrev Agl : Nat := 2129762718751
abbrev Ahl : Nat := 2263586276
abbrev Ail : Nat := 33277345663
abbrev Ajl : Nat := 1289823943
abbrev Akl : Nat := 6987202687
abbrev All : Nat := 3062857981
abbrev Aml : Nat := 191346245263
abbrev Anl : Nat := 246960619519
abbrev Aol : Nat := 274842779713
abbrev Apl : Nat := 171798560701
abbrev Aql : Nat := 274825478461
abbrev Arl : Nat := 21267426532812408088767255751006617600
abbrev Asl : Nat := 53168566332031020221918139377516544000
abbrev Atl : Nat := 40564396920800033738646041395200
abbrev Ba : Edge := ⟨Ac,5,0,[Aa]⟩
abbrev Bb : Edge := ⟨Ag,19,0,[73]⟩
abbrev Bc : Edge := ⟨Ad,9,0,[Aa]⟩
abbrev Bd : Edge := ⟨Ah,5,0,[Ab]⟩
abbrev Be : Edge := ⟨Ai,31,0,[]⟩
abbrev Bf : Edge := ⟨Ab,19,0,[]⟩
abbrev Bg : Edge := ⟨Af,3,0,[Ac]⟩
abbrev Bh : Edge := ⟨Ae,1,0,[Ab]⟩
abbrev Bi : Edge := ⟨Ak,10,0,[23,127]⟩
abbrev Bj : Edge := ⟨Ao,1,0,[Al]⟩
abbrev Bk : Edge := ⟨An,9,0,[Aj]⟩
abbrev Bl : Edge := ⟨Aa,17,0,[]⟩
abbrev Bm : Edge := ⟨Al,7,0,[Am]⟩
abbrev Bn : Edge := ⟨Ax,3,0,[An]⟩
abbrev Bo : Edge := ⟨Az,3,0,[Ak]⟩
abbrev Bp : Edge := ⟨Ay,9,0,[At]⟩
abbrev Bq : Edge := ⟨Av,2,0,[23,Aa]⟩
abbrev Br : Edge := ⟨AA,1,0,[127,Aa]⟩
abbrev Bs : Edge := ⟨Ap,18,1,[]⟩
abbrev Bt : Edge := ⟨AB,1,0,[Aw]⟩
abbrev Bu : Edge := ⟨AG,3,0,[Ap]⟩
abbrev Bv : Edge := ⟨AE,2,0,[23,Au]⟩
abbrev Bw : Edge := ⟨AH,11,0,[As]⟩
abbrev Bx : Edge := ⟨AJ,25,0,[127]⟩
abbrev By : Edge := ⟨Ar,5,0,[AF]⟩
abbrev Bz : Edge := ⟨Aq,5,0,[Am]⟩
abbrev BA : Edge := ⟨AK,5,0,[127,As]⟩
abbrev BB : Edge := ⟨Aw,7,0,[AI]⟩
abbrev BC : Edge := ⟨AD,5,0,[127,Aj]⟩
abbrev BD : Edge := ⟨AR,9,0,[AI]⟩
abbrev BE : Edge := ⟨AS,3,0,[Ad]⟩
abbrev BF : Edge := ⟨Au,1,0,[Aq]⟩
abbrev BG : Edge := ⟨AY,3,0,[Abb]⟩
abbrev BH : Edge := ⟨AZ,1,0,[Ar]⟩
abbrev BI : Edge := ⟨AC,11,0,[73]⟩
abbrev BJ : Edge := ⟨AL,12,0,[23]⟩
abbrev BK : Edge := ⟨AV,17,0,[Aj]⟩
abbrev BL : Edge := ⟨AN,14,1,[127]⟩
abbrev BM : Edge := ⟨Acb,11,0,[AM]⟩
abbrev BN : Edge := ⟨AU,8,1,[Aj]⟩
abbrev BO : Edge := ⟨Aib,5,0,[Af]⟩
abbrev BP : Edge := ⟨Aeb,1,0,[AD]⟩
abbrev BQ : Edge := ⟨AQ,7,0,[73,Aj]⟩
abbrev BR : Edge := ⟨Akb,7,0,[AP]⟩
abbrev BS : Edge := ⟨AW,6,0,[23,At]⟩
abbrev BT : Edge := ⟨Alb,11,0,[Ae]⟩
abbrev BU : Edge := ⟨Afb,7,0,[37,733]⟩
abbrev BV : Edge := ⟨Ahb,3,0,[AN]⟩
abbrev BW : Edge := ⟨Adb,4,1,[Ae]⟩
abbrev BX : Edge := ⟨Aqb,1,0,[AQ]⟩
abbrev BY : Edge := ⟨Anb,3,0,[Ar]⟩
abbrev BZ : Edge := ⟨Arb,13,0,[Al]⟩
abbrev Bab : Edge := ⟨Agb,13,0,[AM]⟩
abbrev Bbb : Edge := ⟨Apb,7,0,[Azb]⟩
abbrev Bcb : Edge := ⟨Ajb,3,0,[AX]⟩
abbrev Bdb : Edge := ⟨Avb,15,0,[73,127]⟩
abbrev Beb : Edge := ⟨Asb,13,1,[23]⟩
abbrev Bfb : Edge := ⟨AX,3,0,[AT]⟩
abbrev Bgb : Edge := ⟨Aab,7,1,[23,73]⟩
abbrev Bhb : Edge := ⟨AGb,7,0,[73,Ab]⟩
abbrev Bib : Edge := ⟨AJb,1,0,[Awb]⟩
abbrev Bjb : Edge := ⟨ABb,7,0,[AF]⟩
abbrev Bkb : Edge := ⟨AFb,2,0,[23,127,Aj]⟩
abbrev Blb : Edge := ⟨ASb,3,0,[Aob]⟩
abbrev Bmb : Edge := ⟨Amb,1,0,[Aab]⟩
abbrev Bnb : Edge := ⟨APb,3,0,[Aub]⟩
abbrev Bob : Edge := ⟨AKb,15,0,[AO]⟩
abbrev Bpb : Edge := ⟨ACb,4,0,[23,AO]⟩
abbrev Bqb : Edge := ⟨AQb,1,0,[Agb]⟩
abbrev Brb : Edge := ⟨AHb,11,0,[31]⟩
abbrev Bsb : Edge := ⟨AXb,3,0,[AV]⟩
abbrev Btb : Edge := ⟨ARb,11,0,[AP]⟩
abbrev Bub : Edge := ⟨AMb,1,0,[73,127,Aj]⟩
abbrev Bvb : Edge := ⟨Ayb,7,0,[73,As]⟩
abbrev Bwb : Edge := ⟨ADb,1,0,[31,Aa]⟩
abbrev Bxb : Edge := ⟨AOb,6,0,[23,31]⟩
abbrev Byb : Edge := ⟨ATb,19,1,[23]⟩
abbrev Bzb : Edge := ⟨AWb,1,0,[AW]⟩
abbrev BAb : Edge := ⟨Am,13,0,[]⟩
abbrev BBb : Edge := ⟨Aac,6,1,[Ab]⟩
abbrev BCb : Edge := ⟨AVb,10,1,[Am]⟩
abbrev BDb : Edge := ⟨Ahc,4,1,[Aq]⟩
abbrev BEb : Edge := ⟨Agc,13,0,[Atb]⟩
abbrev BFb : Edge := ⟨ALb,3,0,[73,AAb]⟩
abbrev BGb : Edge := ⟨Axb,4,1,[73,127]⟩
abbrev BHb : Edge := ⟨AT,14,1,[]⟩
abbrev BIb : Edge := ⟨AF,13,0,[31]⟩
abbrev BJb : Edge := ⟨Aob,5,0,[37,733]⟩
abbrev BKb : Edge := ⟨Awb,1,0,[Axb]⟩
abbrev BLb : Edge := ⟨Abc,3,0,[127,At]⟩
abbrev BMb : Edge := ⟨ANb,10,0,[23,31]⟩
abbrev BNb : Edge := ⟨AIb,2,1,[AC]⟩
abbrev BOb : Edge := ⟨Aec,2,0,[23,73,At]⟩
abbrev BPb : Edge := ⟨As,1,0,[Am]⟩
abbrev BQb : Edge := ⟨Awc,1,0,[Amb]⟩
abbrev BRb : Edge := ⟨Axc,1,0,[AEb]⟩
abbrev BSb : Edge := ⟨Acc,6,1,[Am]⟩
abbrev BTb : Edge := ⟨AYb,4,1,[AC]⟩
abbrev BUb : Edge := ⟨Adc,3,0,[127,AC]⟩
abbrev BVb : Edge := ⟨Ayc,1,0,[AU]⟩
abbrev BWb : Edge := ⟨ADc,1,0,[Ajb]⟩
abbrev BXb : Edge := ⟨Aoc,4,0,[23,73]⟩
abbrev BYb : Edge := ⟨Aqc,2,1,[Akc]⟩
abbrev BZb : Edge := ⟨Abb,8,0,[23,73]⟩
abbrev Bac : Edge := ⟨Amc,1,1,[23,Aj]⟩
abbrev Bbc : Edge := ⟨Asc,5,0,[73,Ab]⟩
abbrev Bcc : Edge := ⟨Azc,8,0,[23,AC]⟩
abbrev Bdc : Edge := ⟨Auc,1,0,[AF]⟩
abbrev Bec : Edge := ⟨Arc,1,0,[37,Aq]⟩
abbrev Bfc : Edge := ⟨AUb,5,0,[Acb]⟩
abbrev Bgc : Edge := ⟨Alc,11,0,[AHc]⟩
abbrev Bhc : Edge := ⟨AEb,1,0,[127,AL]⟩
abbrev Bic : Edge := ⟨AIc,5,0,[Anc]⟩
abbrev Bjc : Edge := ⟨ACc,11,0,[Afc]⟩
abbrev Bkc : Edge := ⟨AMc,15,0,[Ac]⟩
abbrev Blc : Edge := ⟨Aub,7,0,[AAb]⟩
abbrev Bmc : Edge := ⟨ABc,2,1,[127,Aj]⟩
abbrev Bnc : Edge := ⟨AKc,7,0,[Aeb]⟩
abbrev Boc : Edge := ⟨AP,5,0,[Aj]⟩
abbrev Bpc : Edge := ⟨Atc,6,0,[23,31,127]⟩
abbrev Bqc : Edge := ⟨AGc,7,0,[37,AM]⟩
abbrev Brc : Edge := ⟨AVc,7,0,[AUb]⟩
abbrev Bsc : Edge := ⟨AZb,11,1,[23]⟩
abbrev Btc : Edge := ⟨ASc,3,0,[AIb]⟩
abbrev Buc : Edge := ⟨Aic,2,1,[AO]⟩
abbrev Bvc : Edge := ⟨AYc,5,0,[Afb]⟩
abbrev Bwc : Edge := ⟨AOc,3,0,[73,Ae]⟩
abbrev Bxc : Edge := ⟨Anc,11,0,[AT]⟩
abbrev Byc : Edge := ⟨AJc,11,0,[Ak]⟩
abbrev Bzc : Edge := ⟨AQc,15,0,[AZb]⟩
abbrev BAc : Edge := ⟨AFc,1,0,[Aic]⟩
abbrev BBc : Edge := ⟨ATc,12,1,[]⟩
abbrev BCc : Edge := ⟨Apc,5,0,[Ar]⟩
abbrev BDc : Edge := ⟨Avc,17,0,[61]⟩
abbrev BEc : Edge := ⟨AZc,19,0,[61]⟩
abbrev BFc : Edge := ⟨Aad,3,0,[Alc]⟩
abbrev BGc : Edge := ⟨Add,1,0,[Adb]⟩
abbrev BHc : Edge := ⟨APc,11,1,[23,127]⟩
abbrev BIc : Edge := ⟨Aqd,5,0,[Ahb]⟩
abbrev BJc : Edge := ⟨Ard,5,0,[127,Au]⟩
abbrev BKc : Edge := ⟨Aed,1,0,[ADb]⟩
abbrev BLc : Edge := ⟨Ajc,2,0,[23,At]⟩
abbrev BMc : Edge := ⟨ALc,17,0,[Atb]⟩
abbrev BNc : Edge := ⟨AEc,7,0,[Aid]⟩
abbrev BOc : Edge := ⟨Aud,7,0,[Apb]⟩
abbrev BPc : Edge := ⟨Amd,1,0,[Avc]⟩
abbrev BQc : Edge := ⟨Agd,1,0,[73,AT]⟩
abbrev BRc : Edge := ⟨AXc,12,1,[Am]⟩
abbrev BSc : Edge := ⟨AAc,3,0,[73,127]⟩
abbrev BTc : Edge := ⟨Aod,2,0,[23,127,AO]⟩
abbrev BUc : Edge := ⟨Ahd,11,0,[AX]⟩
abbrev BVc : Edge := ⟨Atd,13,0,[31,127]⟩
abbrev BWc : Edge := ⟨Apd,23,0,[31]⟩
abbrev BXc : Edge := ⟨Akc,3,0,[Afc]⟩
abbrev BYc : Edge := ⟨229,1,1,[23]⟩
abbrev BZc : Edge := ⟨Abd,1,0,[73,AAb]⟩
abbrev Bad : Edge := ⟨Acd,2,1,[Abb]⟩
abbrev Bbd : Edge := ⟨ARc,2,1,[Am]⟩
abbrev Bcd : Edge := ⟨Awd,1,0,[73,Af]⟩
abbrev Bdd : Edge := ⟨Axd,1,0,[127,Af]⟩
abbrev Bed : Edge := ⟨AMd,19,0,[Aa]⟩
abbrev Bfd : Edge := ⟨Ayd,11,0,[Ap]⟩
abbrev Bgd : Edge := ⟨AO,7,0,[73]⟩
abbrev Bhd : Edge := ⟨AUc,5,0,[Apc]⟩
abbrev Bid : Edge := ⟨ANd,3,0,[37,AM]⟩
abbrev Bjd : Edge := ⟨Azb,5,0,[ACd]⟩
abbrev Bkd : Edge := ⟨AKd,20,1,[73]⟩
abbrev Bld : Edge := ⟨Akd,4,0,[23,73,Aj]⟩
abbrev Bmd : Edge := ⟨ATd,6,1,[127]⟩
abbrev Bnd : Edge := ⟨Asd,6,1,[AO]⟩
abbrev Bod : Edge := ⟨Aqe,3,0,[Ayb]⟩
abbrev Bpd : Edge := ⟨Azd,10,0,[23,Aa]⟩
abbrev Bqd : Edge := ⟨AAd,1,0,[31,Ab]⟩
abbrev Brd : Edge := ⟨ABd,7,0,[31,At]⟩
abbrev Bsd : Edge := ⟨Ajd,1,0,[AEc]⟩
abbrev Btd : Edge := ⟨Aue,7,0,[ANc]⟩
abbrev Bud : Edge := ⟨AM,8,1,[]⟩
abbrev Bvd : Edge := ⟨Ave,5,0,[Aab]⟩
abbrev Bwd : Edge := ⟨AId,4,0,[23,AT]⟩
abbrev Bxd : Edge := ⟨Ame,7,0,[73,Aq]⟩
abbrev Byd : Edge := ⟨ALd,6,1,[AP]⟩
abbrev Bzd : Edge := ⟨Ane,8,0,[23,AP]⟩
abbrev BAd : Edge := ⟨Ace,2,0,[23,Af]⟩
abbrev BBd : Edge := ⟨Ape,11,0,[AE]⟩
abbrev BCd : Edge := ⟨Ald,1,0,[73,Ak]⟩
abbrev BDd : Edge := ⟨ASd,12,0,[23,AO]⟩
abbrev BEd : Edge := ⟨AI,1,0,[73,127]⟩
abbrev BFd : Edge := ⟨AQe,7,0,[Ayb]⟩
abbrev BGd : Edge := ⟨Afd,6,0,[23,127,Atb]⟩
abbrev BHd : Edge := ⟨AZd,17,0,[Al]⟩
abbrev BId : Edge := ⟨AQd,1,0,[Am,Aa]⟩
abbrev BJd : Edge := ⟨Awe,1,0,[ALb]⟩
abbrev BKd : Edge := ⟨AIe,3,0,[73,AL]⟩
abbrev BLd : Edge := ⟨Aoe,4,1,[Ak]⟩
abbrev BMd : Edge := ⟨Aye,1,1,[23,Aa]⟩
abbrev BNd : Edge := ⟨ANe,5,0,[73,Ao]⟩
abbrev BOd : Edge := ⟨Ade,1,0,[At,Aa]⟩
abbrev BPd : Edge := ⟨ARe,1,0,[31,Atb]⟩
abbrev BQd : Edge := ⟨Afe,8,1,[31]⟩
abbrev BRd : Edge := ⟨Axf,19,0,[733]⟩
abbrev BSd : Edge := ⟨Ate,3,0,[37,733]⟩
abbrev BTd : Edge := ⟨4513,1,0,[37,61]⟩
abbrev BUd : Edge := ⟨ANc,5,0,[61]⟩
abbrev BVd : Edge := ⟨2557,1,0,[AM]⟩
abbrev BWd : Edge := ⟨Aqf,3,0,[AXg]⟩
abbrev BXd : Edge := ⟨AKe,1,0,[127,Ao]⟩
abbrev BYd : Edge := ⟨Aee,1,0,[31,Ajc]⟩
abbrev BZd : Edge := ⟨AUd,1,0,[31,73,127]⟩
abbrev Bae : Edge := ⟨Acg,2,0,[23,31,127]⟩
abbrev Bbe : Edge := ⟨Asf,3,0,[ALc]⟩
abbrev Bce : Edge := ⟨Acf,3,0,[127,AHb]⟩
abbrev Bde : Edge := ⟨Avf,7,0,[7129]⟩
abbrev Bee : Edge := ⟨991,5,0,[31]⟩
abbrev Bfe : Edge := ⟨ANf,3,0,[Aoh]⟩
abbrev Bge : Edge := ⟨Agg,1,0,[AM,Am]⟩
abbrev Bhe : Edge := ⟨739,2,1,[37]⟩
abbrev Bie : Edge := ⟨487,3,0,[61]⟩
abbrev Bje : Edge := ⟨733,1,0,[367]⟩
abbrev Bke : Edge := ⟨367,4,0,[23]⟩
abbrev Ble : Edge := ⟨1471,6,0,[23]⟩
abbrev Bme : Edge := ⟨AVf,1,0,[127,Aub]⟩
abbrev Bne : Edge := ⟨AWf,5,0,[Amb]⟩
abbrev Boe : Edge := ⟨AXe,10,1,[AAb]⟩
abbrev Bpe : Edge := ⟨ADf,2,1,[Af]⟩
abbrev Bqe : Edge := ⟨AZe,6,1,[AEb]⟩
abbrev Bre : Edge := ⟨AJe,7,0,[127,AL]⟩
abbrev Bse : Edge := ⟨ALe,5,1,[23,Aj]⟩
abbrev Bte : Edge := ⟨AHf,1,0,[Aj,Ao]⟩
abbrev Bue : Edge := ⟨Aag,11,0,[ACb]⟩
abbrev Bve : Edge := ⟨APe,1,1,[23,127]⟩
abbrev Bwe : Edge := ⟨AIf,1,0,[As,Aa]⟩
abbrev Bxe : Edge := ⟨AJf,5,0,[31,As]⟩
abbrev Bye : Edge := ⟨Abg,5,0,[ANb]⟩
abbrev Bze : Edge := ⟨Atf,13,0,[31,Atb]⟩
abbrev BAe : Edge := ⟨Auf,2,0,[23,31,Atb]⟩
abbrev BBe : Edge := ⟨Aeg,5,0,[Ajd]⟩
abbrev BCe : Edge := ⟨127,7,0,[]⟩
abbrev BDe : Edge := ⟨AIg,9,0,[Afb]⟩
abbrev BEe : Edge := ⟨AYh,11,0,[Aob]⟩
abbrev BFe : Edge := ⟨Anf,3,0,[61,733]⟩
abbrev BGe : Edge := ⟨AVe,13,0,[61]⟩
abbrev BHe : Edge := ⟨ASg,3,0,[Anf]⟩
abbrev BIe : Edge := ⟨Avg,5,0,[61,739]⟩
abbrev BJe : Edge := ⟨AUg,9,0,[127,Aa]⟩
abbrev BKe : Edge := ⟨AEf,1,1,[23,Ab]⟩
abbrev BLe : Edge := ⟨ABg,5,1,[23,Al]⟩
abbrev BMe : Edge := ⟨Arf,4,1,[73,Aq]⟩
abbrev BNe : Edge := ⟨Aeh,15,0,[AP]⟩
abbrev BOe : Edge := ⟨Afh,13,0,[AG]⟩
abbrev BPe : Edge := ⟨Abf,4,1,[127]⟩
abbrev BQe : Edge := ⟨ATh,1,0,[Ald]⟩
abbrev BRe : Edge := ⟨Aih,1,0,[AUd]⟩
abbrev BSe : Edge := ⟨Adg,1,0,[127,ADb]⟩
abbrev BTe : Edge := ⟨Akj,13,0,[AUb]⟩
abbrev BUe : Edge := ⟨ANg,1,0,[37,Al]⟩
abbrev BVe : Edge := ⟨40927,5,0,[AM]⟩
abbrev BWe : Edge := ⟨Api,7,0,[AVe]⟩
abbrev BXe : Edge := ⟨31231,9,0,[61]⟩
abbrev BYe : Edge := ⟨AHc,1,0,[2557]⟩
abbrev BZe : Edge := ⟨At,10,1,[]⟩
abbrev Baf : Edge := ⟨11743,5,0,[367]⟩
abbrev Bbf : Edge := ⟨Awi,7,0,[Aab]⟩
abbrev Bcf : Edge := ⟨ABh,5,0,[127,Aub]⟩
abbrev Bdf : Edge := ⟨Azg,7,0,[127,AAb]⟩
abbrev Bef : Edge := ⟨ACi,3,0,[ALb]⟩
abbrev Bff : Edge := ⟨AGh,8,1,[Al]⟩
abbrev Bgf : Edge := ⟨AKi,10,1,[AL]⟩
abbrev Bhf : Edge := ⟨AGj,19,0,[Au]⟩
abbrev Bif : Edge := ⟨ANh,2,0,[23,AIb]⟩
abbrev Bjf : Edge := ⟨AEg,21,1,[23]⟩
abbrev Bkf : Edge := ⟨ANj,9,0,[AYb]⟩
abbrev Blf : Edge := ⟨AUi,20,0,[23,73]⟩
abbrev Bmf : Edge := ⟨AVi,5,0,[Acd]⟩
abbrev Bnf : Edge := ⟨AYi,17,0,[AX]⟩
abbrev Bof : Edge := ⟨AGg,5,0,[73,Ay]⟩
abbrev Bpf : Edge := ⟨ARh,8,0,[23,Ar]⟩
abbrev Bqf : Edge := ⟨AZi,1,0,[AUc]⟩
abbrev Brf : Edge := ⟨ASh,3,0,[AUc]⟩
abbrev Bsf : Edge := ⟨Abj,1,0,[Aaj]⟩
abbrev Btf : Edge := ⟨Acj,9,0,[ANb]⟩
abbrev Buf : Edge := ⟨Aej,4,0,[23,127,Atb]⟩
abbrev Bvf : Edge := ⟨228127,5,0,[7129]⟩
abbrev Bwf : Edge := ⟨Afj,5,0,[AFc]⟩
abbrev Bxf : Edge := ⟨AHg,2,1,[As]⟩
abbrev Byf : Edge := ⟨Ajh,1,0,[127,2851]⟩
abbrev Bzf : Edge := ⟨619,2,1,[31]⟩
abbrev BAf : Edge := ⟨1459,2,1,[73]⟩
abbrev BBf : Edge := ⟨151,3,0,[19]⟩
abbrev BCf : Edge := ⟨AYj,3,0,[37,Ae]⟩
abbrev BDf : Edge := ⟨Aak,13,0,[Ate]⟩
abbrev BEf : Edge := ⟨3995647,11,0,[ANc]⟩
abbrev BFf : Edge := ⟨Apj,3,0,[61,Ae]⟩
abbrev BGf : Edge := ⟨12107551,5,0,[378361]⟩
abbrev BHf : Edge := ⟨72223,5,0,[37,61]⟩
abbrev BIf : Edge := ⟨15583,5,0,[487]⟩
abbrev BJf : Edge := ⟨Akk,20,1,[127]⟩
abbrev BKf : Edge := ⟨Apk,9,0,[73,Al]⟩
abbrev BLf : Edge := ⟨765460459,2,1,[Ag]⟩
abbrev BMf : Edge := ⟨ADj,13,0,[AEb]⟩
abbrev BNf : Edge := ⟨AJj,8,0,[23,AG]⟩
abbrev BOf : Edge := ⟨ALj,5,0,[73,ARc]⟩
abbrev BPf : Edge := ⟨Awk,3,0,[Am,AC]⟩
abbrev BQf : Edge := ⟨ARi,6,0,[23,127,Aj]⟩
abbrev BRf : Edge := ⟨241141567,6,0,[23,ARc]⟩
abbrev BSf : Edge := ⟨AHk,1,0,[73,Amc]⟩
abbrev BTf : Edge := ⟨58417,1,0,[APe]⟩
abbrev BUf : Edge := ⟨AQh,12,0,[23,As]⟩
abbrev BVf : Edge := ⟨AJk,6,0,[23,127,Aa]⟩
abbrev BWf : Edge := ⟨ALk,2,0,[23,Apc]⟩
abbrev BXf : Edge := ⟨Afc,1,0,[31,127]⟩
abbrev BYf : Edge := ⟨ATk,1,0,[31,Al]⟩
abbrev BZf : Edge := ⟨AUk,3,0,[Am,AO]⟩
abbrev Bag : Edge := ⟨94949219803,2,0,[23,127,Ar]⟩
abbrev Za : List Edge := [Bc]
abbrev Zb : List Edge := [Ba]
abbrev Zc : List Edge := [Be]
abbrev Zd : List Edge := [Bg]
abbrev Ze : List Edge := [Bh]
abbrev Zf : List Edge := [Bf]
abbrev Zg : List Edge := [Bd]
abbrev Zh : List Edge := [Bb]
abbrev Zi : List Edge := [Bi]
abbrev Zj : List Edge := [Bj]
abbrev Zk : List Edge := [Bl]
abbrev Zl : List Edge := [Bo]
abbrev Zm : List Edge := [BF,Bf]
abbrev Zn : List Edge := [Bt]
abbrev Zo : List Edge := [Bm,Bh]
abbrev Zp : List Edge := [Bx]
abbrev Zq : List Edge := [Bn]
abbrev Zr : List Edge := [BA]
abbrev Zs : List Edge := [BE]
abbrev Zt : List Edge := [Bu]
abbrev Zu : List Edge := [Bk]
abbrev Zv : List Edge := [Bg,Bb]
abbrev Zw : List Edge := [Bq]
abbrev Zx : List Edge := [BH]
abbrev Zy : List Edge := [Bv]
abbrev Zz : List Edge := [Bp]
abbrev ZA : List Edge := [BX]
abbrev ZB : List Edge := [By]
abbrev ZC : List Edge := [BT,Be]
abbrev ZD : List Edge := [Bz]
abbrev ZE : List Edge := [BI]
abbrev ZF : List Edge := [BD]
abbrev ZG : List Edge := [BW]
abbrev ZH : List Edge := [Ba,Bt]
abbrev ZI : List Edge := [BV]
abbrev ZJ : List Edge := [BZ]
abbrev ZK : List Edge := [BC]
abbrev ZL : List Edge := [Bcb]
abbrev ZM : List Edge := [Bb,Bc]
abbrev ZN : List Edge := [Bd,Bg]
abbrev ZO : List Edge := [Bi,Ba]
abbrev ZP : List Edge := [Br,Bc]
abbrev ZQ : List Edge := [Bmb]
abbrev ZR : List Edge := [BG,Ba]
abbrev ZS : List Edge := [Bk,Bj]
abbrev ZT : List Edge := [BJ,Bl]
abbrev ZU : List Edge := [BEb]
abbrev ZV : List Edge := [Bbb]
abbrev ZW : List Edge := [BGc]
abbrev ZX : List Edge := [Bn,Bd]
abbrev ZY : List Edge := [BQ,Bb]
abbrev ZZ : List Edge := [Bhb]
abbrev Zab : List Edge := [BB,Bp]
abbrev Zbb : List Edge := [BU,Ba]
abbrev Zcb : List Edge := [Bw,Bb]
abbrev Zdb : List Edge := [Bfb,Bh]
abbrev Zeb : List Edge := [Bl,BI]
abbrev Zfb : List Edge := [Br,Bb,Bc]
abbrev Zgb : List Edge := [BB,Bp,Ba]
abbrev Zhb : List Edge := [Bo,Bg,Bb]
abbrev Zib : List Edge := [Bj,BB,Bp]
abbrev Zjb : List Edge := [Bp,Ba,Bt]
abbrev Zkb : List Edge := [BM,BU,Ba,Bqc,Bab]
abbrev Ua : Step := N Ak Ak []
abbrev Ub : Step := N Av Av []
abbrev Uc : Step := N Ac AWc []
abbrev Ud : Step := N Ai And []
abbrev Ue : Step := N Ad AEd []
abbrev Uf : Step := N AE AE []
abbrev Ug : Step := N Adb Adb []
abbrev Uh : Step := N Af AVd []
abbrev Ui : Step := N Ac AYd []
abbrev Uj : Step := N Ab Abe []
abbrev Uk : Step := N Af Ahe []
abbrev Ul : Step := N Ad Aje []
abbrev Um : Step := N Ad AHd []
abbrev Un : Step := N Ai Ale []
abbrev Uo : Step := N Ad ARd []
abbrev Up : Step := N Ac ADd []
abbrev Uq : Step := N Ac APd []
abbrev Ur : Step := N Ac AFd []
abbrev Us : Step := N Ah ADe []
abbrev Ut : Step := N Au AGe Zf
abbrev Uu : Step := N AA AA []
abbrev Uv : Step := N Ab AOe []
abbrev Uw : Step := N Af Age []
abbrev Ux : Step := N Ac Aie []
abbrev Uy : Step := N Alb ABe Zc
abbrev Uz : Step := N Ai ACe []
abbrev UA : Step := N Ad Aae []
abbrev UB : Step := N Ag AWe []
abbrev UC : Step := N AD AD []
abbrev UD : Step := N Ai Aaf []
abbrev UE : Step := N Ad AMe []
abbrev UF : Step := N AK AK []
abbrev UG : Step := N Ah Aef []
abbrev UH : Step := N Ah ASe []
abbrev UI : Step := N Ah Ah []
abbrev UJ : Step := N Ac Ake []
abbrev UK : Step := N Ae AFe []
abbrev UL : Step := N Ab Alf []
abbrev UM : Step := N Ac Avd []
abbrev UN : Step := N Ac Ac []
abbrev UO : Step := N Ae Amf []
abbrev UP : Step := N Af Af []
abbrev UQ : Step := N Af AAe []
abbrev UR : Step := N Ad ATe []
abbrev US : Step := N Ai AUe []
abbrev UT : Step := N Ad AGd []
abbrev UU : Step := N Ah AWd []
abbrev UV : Step := N Ae Apf []
abbrev UW : Step := N AU AU []
abbrev UX : Step := N Ad AGf []
abbrev UY : Step := N Af Aze []
abbrev UZ : Step := N Ai Ase []
abbrev Uab : Step := N Ai AQf []
abbrev Ubb : Step := N Ae AEe []
abbrev Ucb : Step := N Ag Aof []
abbrev Udb : Step := N Ag AXf []
abbrev Ueb : Step := N Ad Ad []
abbrev Ufb : Step := N Ac AXd []
abbrev Ugb : Step := N Ac APf []
abbrev Uhb : Step := N Ac Ajf []
abbrev Uib : Step := N Aq ABf Zm
abbrev Ujb : Step := N Ag Axg []
abbrev Ukb : Step := N AW AW []
abbrev Ulb : Step := N Ai AOf []
abbrev Umb : Step := N Ac Ahf []
abbrev Unb : Step := N Ao Apg []
abbrev Uob : Step := N Ae ASf []
abbrev Upb : Step := N Ab Awg []
abbrev Uqb : Step := N Ag Ayg []
abbrev Urb : Step := N Az Az []
abbrev Usb : Step := N Ai Are []
abbrev Utb : Step := N Ag AJd []
abbrev Uub : Step := N Ak Ach []
abbrev Uvb : Step := N Ag Adh []
abbrev Uwb : Step := N Aa Ahh []
abbrev Uxb : Step := N Ah Ash []
abbrev Uyb : Step := N Ac Ajg []
abbrev Uzb : Step := N Afb Afb []
abbrev UAb : Step := N Ai Awh []
abbrev UBb : Step := N Af Aog []
abbrev UCb : Step := N Ad ARf []
abbrev UDb : Step := N Ae Ayh []
abbrev UEb : Step := N Ab AQg []
abbrev UFb : Step := N Ag ACf []
abbrev UGb : Step := N AN AN []
abbrev UHb : Step := N Aab Aab []
abbrev UIb : Step := N Ag AZg []
abbrev UJb : Step := N Ag AYe []
abbrev UKb : Step := N Ak AKh []
abbrev ULb : Step := N Ad AMh []
abbrev UMb : Step := N Ad AZf []
abbrev UNb : Step := N Ac Axe []
abbrev UOb : Step := N AMb AMb []
abbrev UPb : Step := N Afd Afd []
abbrev UQb : Step := N Ai Adf []
abbrev URb : Step := N Ai Aci []
abbrev USb : Step := N Ac Aif []
abbrev UTb : Step := N Ae Axh []
abbrev UUb : Step := N Aa 172030 []
abbrev UVb : Step := N Ah ARg []
abbrev UWb : Step := N Ah Amh []
abbrev UXb : Step := N Ab 688126 []
abbrev UYb : Step := N Ah Ati []
abbrev UZb : Step := N Az Aui []
abbrev Uac : Step := N Az Avi []
abbrev Ubc : Step := N Av ABi []
abbrev Ucc : Step := N Av AEi []
abbrev Udc : Step := N AG AFi []
abbrev Uec : Step := N Ag AYf []
abbrev Ufc : Step := N Ak APi []
abbrev Ugc : Step := N Adc Adc []
abbrev Uhc : Step := N AB Adj []
abbrev Uic : Step := N Af AKf []
abbrev Ujc : Step := N Ah AXh []
abbrev Ukc : Step := N Ad Aph []
abbrev Ulc : Step := N Ac AOd []
abbrev Umc : Step := N Ae AAf []
abbrev Unc : Step := N Ac ATf []
abbrev Uoc : Step := N Ae Ari []
abbrev Upc : Step := N Af Aig []
abbrev Uqc : Step := N Asb Asb []
abbrev Urc : Step := N Az Awj []
abbrev Usc : Step := N Ax ACj []
abbrev Utc : Step := N Ao 2621116 []
abbrev Uuc : Step := N Ao AMi []
abbrev Uvc : Step := N AVb AVb []
abbrev Uwc : Step := N Ah AHe []
abbrev Uxc : Step := N Ah Azh []
abbrev Uyc : Step := N Ae Azf []
abbrev Uzc : Step := N Ad AQi []
abbrev UAc : Step := N Ad Awf []
abbrev UBc : Step := N Ag ADg []
abbrev UCc : Step := N Ad Agh []
abbrev UDc : Step := N AE AQj []
abbrev UEc : Step := N Ac AWi []
abbrev UFc : Step := N Ao 2359004 []
abbrev UGc : Step := N AP 134876 Zk
abbrev UHc : Step := N Ay Ay []
abbrev UIc : Step := N AB 6229771 []
abbrev UJc : Step := N AL AFg Zk
abbrev UKc : Step := N Af Akh []
abbrev ULc : Step := N Ah Afg Zd
abbrev UMc : Step := N Ah Arh []
abbrev UNc : Step := N Ai Agi []
abbrev UOc : Step := N Ad Abk []
abbrev UPc : Step := N Ao Ao []
abbrev UQc : Step := N Al 1245030 Ze
abbrev URc : Step := N Ae 1638394 []
abbrev USc : Step := N Ab 917502 []
abbrev UTc : Step := N Ab 884734 []
abbrev UUc : Step := N Ab 720894 []
abbrev UVc : Step := N Ad Abi []
abbrev UWc : Step := N Axb Axb []
abbrev UXc : Step := N Ak AFh []
abbrev UYc : Step := N Ag Abh []
abbrev UZc : Step := N Ag ACg []
abbrev Uad : Step := N Ag AFf []
abbrev Ubd : Step := N Ax AHh []
abbrev Ucd : Step := N Ai Ai []
abbrev Udd : Step := N An ANi []
abbrev Ued : Step := N Akb AIj []
abbrev Ufd : Step := N Avb Avb []
abbrev Ugd : Step := N AFb AFb []
abbrev Uhd : Step := N Af AOi []
abbrev Uid : Step := N Af Aqh []
abbrev Ujd : Step := N Af ALf []
abbrev Ukd : Step := N Ah ALg []
abbrev Uld : Step := N Ad Azk []
abbrev Umd : Step := N AJ AAk []
abbrev Und : Step := N AE AGk []
abbrev Uod : Step := N Aa 139262 []
abbrev Upd : Step := N Ayb Ayb []
abbrev Uqd : Step := N Aec Aec []
abbrev Urd : Step := N Atc Atc []
abbrev Usd : Step := N Abc Abc []
abbrev Utd : Step := N Ay 2784734 []
abbrev Uud : Step := N AR AQk []
abbrev Uvd : Step := N Aq 327638 []
abbrev Uwd : Step := N AOb AOb []
abbrev Uxd : Step := N Ai AVh []
abbrev Uyd : Step := N Apb Ahj []
abbrev Uzd : Step := N Ai Anh []
abbrev UAd : Step := N Ai AZj []
abbrev UBd : Step := N Ac Afi []
abbrev UCd : Step := N Ad Ang []
abbrev UDd : Step := N AS 570420982 []
abbrev UEd : Step := N Al Aii Zj
abbrev UFd : Step := N Ab Aqg Ze
abbrev UGd : Step := N Al Al []
abbrev UHd : Step := N Ab 1703932 Ze
abbrev UId : Step := N Ae 1441787 []
abbrev UJd : Step := N Ab Ali Ze
abbrev UKd : Step := N Ai Aqj []
abbrev ULd : Step := N Ac 7339974 []
abbrev UMd : Step := N Aq 376784 []
abbrev UNd : Step := N Ad Amj []
abbrev UOd : Step := N Az 29911028 []
abbrev UPd : Step := N Ag AVg Za
abbrev UQd : Step := N Ag ADh []
abbrev URd : Step := N Af AAi []
abbrev USd : Step := N Af Aek []
abbrev UTd : Step := N AG 15728626 []
abbrev UUd : Step := N Af Anj []
abbrev UVd : Step := N Af ADi []
abbrev UWd : Step := N Ac AAh []
abbrev UXd : Step := N AG 15073266 []
abbrev UYd : Step := N Ac Alg []
abbrev UZd : Step := N Ag Auj []
abbrev Uae : Step := N Aac Aac []
abbrev Ube : Step := N Ag AIh []
abbrev Uce : Step := N AJ Acl []
abbrev Ude : Step := N AJ Adl []
abbrev Uee : Step := N Ag Axi []
abbrev Ufe : Step := N Ao 2490060 []
abbrev Uge : Step := N APc APc []
abbrev Uhe : Step := N Ac Ahg []
abbrev Uie : Step := N Af 195033595 []
abbrev Uje : Step := N Amc Amc []
abbrev Uke : Step := N Ab 851966 []
abbrev Ule : Step := N Ae 1769466 []
abbrev Ume : Step := N AAc AAc []
abbrev Une : Step := N Ad 130022430 []
abbrev Uoe : Step := N AH AH []
abbrev Upe : Step := N Ar 8634332 []
abbrev Uqe : Step := N Ay 3276158 []
abbrev Ure : Step := N AR 13646174 []
abbrev Use : Step := N AR 12459550 []
abbrev Ute : Step := N AB 5636460 []
abbrev Uue : Step := N Ay 3112350 []
abbrev Uve : Step := N Ay 2948542 []
abbrev Uwe : Step := N Ar ASk []
abbrev Uxe : Step := N AB 7713050 []
abbrev Uye : Step := N Agc 131529726 []
abbrev Uze : Step := N Aa 180222 []
abbrev UAe : Step := N ACb ACb []
abbrev UBe : Step := N 229 229 []
abbrev UCe : Step := N Ai Agj []
abbrev UDe : Step := N Ai AJg []
abbrev UEe : Step := N AQb 22264828 []
abbrev UFe : Step := N Arc Arc []
abbrev UGe : Step := N Af ALf ZV
abbrev UHe : Step := N ASb 7810837 []
abbrev UIe : Step := N AS 637529332 []
abbrev UJe : Step := N AUb 120491984 []
abbrev UKe : Step := N Ad AZh []
abbrev ULe : Step := N Af 52428385 []
abbrev UMe : Step := N Alb 2415912190 Zc
abbrev UNe : Step := N Acb 4092798 [BU]
abbrev UOe : Step := N Ad 419427193 []
abbrev UPe : Step := N Ac Agf []
abbrev UQe : Step := N Ao 3800618 []
abbrev URe : Step := N Ae Ae []
abbrev USe : Step := N Aq 442312 []
abbrev UTe : Step := N Aq 278492 []
abbrev UUe : Step := N Ab Ami Ze
abbrev UVe : Step := N Ab Atg Ze
abbrev UWe : Step := N Ae 1179644 []
abbrev UXe : Step := N Ae Aqi []
abbrev UYe : Step := N Ab Atg Zo
abbrev UZe : Step := N AA 37453537 []
abbrev Uaf : Step := N Az 32902131 []
abbrev Ubf : Step := N Ah 22020052 []
abbrev Ucf : Step := N AS 1543492069 []
abbrev Udf : Step := N Ag AEh []
abbrev Uef : Step := N Ag Ahk []
abbrev Uff : Step := N Av 15073163 []
abbrev Ugf : Step := N AG Ajk []
abbrev Uhf : Step := N ALb ALb []
abbrev Uif : Step := N AXe AXe []
abbrev Ujf : Step := N AG Afk []
abbrev Ukf : Step := N AG 11796469 []
abbrev Ulf : Step := N Ak 3738878 []
abbrev Umf : Step := N Ap 1474558 []
abbrev Unf : Step := N AXc AXc []
abbrev Uof : Step := N Ah AWd Zl
abbrev Upf : Step := N Ag AHi []
abbrev Uqf : Step := N Ak AIi []
abbrev Urf : Step := N Ag Azj []
abbrev Usf : Step := N Ag Ark []
abbrev Utf : Step := N AD 19144740 []
abbrev Uuf : Step := N Arf Arf []
abbrev Uvf : Step := N AV ALh Zc
abbrev Uwf : Step := N AJ 5060427774 []
abbrev Uxf : Step := N AV 552460286 []
abbrev Uyf : Step := N AEb AEb []
abbrev Uzf : Step := N AD Atk []
abbrev UAf : Step := N An 2538878 []
abbrev UBf : Step := N ALd ALd []
abbrev UCf : Step := N Ag Ag []
abbrev UDf : Step := N Af Aze Zh
abbrev UEf : Step := N ARb 324974078 []
abbrev UFf : Step := N AG 13762547 []
abbrev UGf : Step := N Ak AWg []
abbrev UHf : Step := N Ak 4860542 []
abbrev UIf : Step := N AJb 3152132 []
abbrev UJf : Step := N Amb Amb []
abbrev UKf : Step := N Acc Acc []
abbrev ULf : Step := N Ap 1720318 []
abbrev UMf : Step := N AYb AYb []
abbrev UNf : Step := N Ag ACh []
abbrev UOf : Step := N Ahb 208076777 []
abbrev UPf : Step := N Ax 22342131 []
abbrev UQf : Step := N Af 58719792 []
abbrev URf : Step := N Af APj []
abbrev USf : Step := N Ak AWg Zb
abbrev UTf : Step := N AU 6029838 []
abbrev UUf : Step := N Aqb 83402204 []
abbrev UVf : Step := N Ag AJd Za
abbrev UWf : Step := N Ao Auh Zb
abbrev UXf : Step := N Af 115342448 []
abbrev UYf : Step := N Af ATi []
abbrev UZf : Step := N Ai Afl []
abbrev Uag : Step := N Ah Aah []
abbrev Ubg : Step := N AJ 6658457598 []
abbrev Ucg : Step := N AY 4942962 Zb
abbrev Udg : Step := N Asc Asc []
abbrev Ueg : Step := N Ag AFk []
abbrev Ufg : Step := N Aqb 78768748 []
abbrev Ugg : Step := N Aqb 92669116 ZG
abbrev Uhg : Step := N Ag ACf Zy
abbrev Uig : Step := N AJ 19176357883 []
abbrev Ujg : Step := N Ak AIi Zb
abbrev Ukg : Step := N Ac Akg []
abbrev Ulg : Step := N AJb 3708391 []
abbrev Umg : Step := N Amb 2686396 []
abbrev Ung : Step := N An An []
abbrev Uog : Step := N An 2284990 []
abbrev Upg : Step := N An 2411934 []
abbrev Uqg : Step := N Aab 1208878 []
abbrev Urg : Step := N Al 1113974 []
abbrev Usg : Step := N Ae 1966074 []
abbrev Utg : Step := N Ab 983038 []
abbrev Uug : Step := N Ab Arg Ze
abbrev Uvg : Step := N Ab APg Ze
abbrev Uwg : Step := N Ab Akf Ze
abbrev Uxg : Step := N Ab Asg Ze
abbrev Uyg : Step := N Ab AAg Ze
abbrev Uzg : Step := N AL AFg [Boc,Bl]
abbrev UAg : Step := N Azd Azd []
abbrev UBg : Step := N Ad Alj []
abbrev UCg : Step := N AK 153948635 []
abbrev UDg : Step := N AH 41935358 Zh
abbrev UEg : Step := N AZ 17268664 []
abbrev UFg : Step := N Ar ATj []
abbrev UGg : Step := N Ar 9142234 []
abbrev UHg : Step := N AB 9196330 []
abbrev UIg : Step := N Aw 2818230 Zz
abbrev UJg : Step := N AB AUj []
abbrev UKg : Step := N Ac ADd Zn
abbrev ULg : Step := N AB AB []
abbrev UMg : Step := N Aw 3114886 Zz
abbrev UNg : Step := N Auc 539644 Zf
abbrev UOg : Step := N Aq 360402 []
abbrev UPg : Step := N AOb 131188 Zk
abbrev UQg : Step := N AHb 67454 []
abbrev URg : Step := N Agc 107615230 []
abbrev USg : Step := N AQd AQd []
abbrev UTg : Step := N Ard Ahl Zc
abbrev UUg : Step := N AHb 134909 ZT
abbrev UVg : Step := N Aa 221182 []
abbrev UWg : Step := N AC 158846 []
abbrev UXg : Step := N Aoc Aoc []
abbrev UYg : Step := N Af 67108334 []
abbrev UZg : Step := N AQb 60246007 Zd
abbrev Uah : Step := N Afb 3688454 []
abbrev Ubh : Step := N AMc 618470424571 []
abbrev Uch : Step := N Apb 75912294 []
abbrev Udh : Step := N Agb 12442110 []
abbrev Ueh : Step := N Acb 6057341 Zbb
abbrev Ufh : Step := N Acb 2946814 []
abbrev Ugh : Step := N Acb 5566205 Zb
abbrev Uhh : Step := N AQd 2281405441 Zc
abbrev Uih : Step := N Ah 31457218 []
abbrev Ujh : Step := N Au 2096884 Zf
abbrev Ukh : Step := N Al 1376086 Ze
abbrev Ulh : Step := N Aob Aob []
abbrev Umh : Step := N Aq 311256 []
abbrev Unh : Step := N Aq 294874 []
abbrev Uoh : Step := N Avc 9994238 []
abbrev Uph : Step := N Avc 8994814 []
abbrev Uqh : Step := N Aa 163838 []
abbrev Urh : Step := N 72223 72223 []
abbrev Ush : Step := N Ae 1900538 []
abbrev Uth : Step := N 4513 4513 []
abbrev Uuh : Step := N AG 16383985 []
abbrev Uvh : Step := N AJ 10653532157 []
abbrev Uwh : Step := N AJ 5593104382 []
abbrev Uxh : Step := N AOc AOc []
abbrev Uyh : Step := N Ak 8038588 Zb
abbrev Uzh : Step := N ALb 6659751 []
abbrev UAh : Step := N Aac 251657758 []
abbrev UBh : Step := N Af 127925261 []
abbrev UCh : Step := N Ae 5636079 []
abbrev UDh : Step := N AIb 6914511 Zi
abbrev UEh : Step := N Ap 5898235 Zi
abbrev UFh : Step := N AIb AIb []
abbrev UGh : Step := N Ap 1966078 []
abbrev UHh : Step := N Arb Arb []
abbrev UIh : Step := N Arb 9662487550 []
abbrev UJh : Step := N Ah 126877446 []
abbrev UKh : Step := N Ah 63963010 []
abbrev ULh : Step := N Az 35893234 []
abbrev UMh : Step := N Agd 14950216 []
abbrev UNh : Step := N AV 714948606 []
abbrev UOh : Step := N AQ 55601470 []
abbrev UPh : Step := N Ajb 15073069 [BWb]
abbrev UQh : Step := N Ajb 12123990 [BWb]
abbrev URh : Step := N Ajb 5570482 []
abbrev USh : Step := N Ak 4112766 []
abbrev UTh : Step := N AV 584957950 []
abbrev UUh : Step := N AZe AZe []
abbrev UVh : Step := N Ax 20311028 []
abbrev UWh : Step := N AS 671083508 []
abbrev UXh : Step := N Ad 255850588 []
abbrev UYh : Step := N Akb 19295334 []
abbrev UZh : Step := N Ahb 447365071 []
abbrev Uai : Step := N Awc 8596466 []
abbrev Ubi : Step := N AY 5157874 []
abbrev Uci : Step := N AY 3653494 []
abbrev Udi : Step := N Ao 3407450 []
abbrev Uei : Step := N Al 2621117 [Bh,Bj]
abbrev Ufi : Step := N Ao 3145339 Zi
abbrev Ugi : Step := N Ap 1638398 []
abbrev Uhi : Step := N Az 59822057 []
abbrev Uii : Step := N AS AXk [Bcc,Be]
abbrev Uji : Step := N Azc 2200684157 Zc
abbrev Uki : Step := N AS 1744817122 []
abbrev Uli : Step := N Azc 935290766 []
abbrev Umi : Step := N AEf AEf []
abbrev Uni : Step := N ATb 139427837 Za
abbrev Uoi : Step := N Ad AGd [BUb]
abbrev Upi : Step := N Af 54525521 []
abbrev Uqi : Step := N Av 21102429 Zq
abbrev Uri : Step := N Aib 1140841676 []
abbrev Usi : Step := N AA 35372785 []
abbrev Uti : Step := N Aib Aib []
abbrev Uui : Step := N AU 17454796 [BVb]
abbrev Uvi : Step := N Ayc 20311034 []
abbrev Uwi : Step := N AN 11054078 []
abbrev Uxi : Step := N Aib 2080358352 []
abbrev Uyi : Step := N Az 38884337 []
abbrev Uzi : Step := N Ax 19295476 []
abbrev UAi : Step := N AGb 7042222982 []
abbrev UBi : Step := N AJ 6125780990 []
abbrev UCi : Step := N AJ 5326766078 []
abbrev UDi : Step := N AJ 6924795902 []
abbrev UEi : Step := N Ahb 239288293 []
abbrev UFi : Step := N Ahb 192471018 []
abbrev UGi : Step := N Ahb 104038388 []
abbrev UHi : Step := N Akd Akd []
abbrev UIi : Step := N AE 66313954 []
abbrev UJi : Step := N AE 54256872 []
abbrev UKi : Step := N AJ 5859442686 []
abbrev ULi : Step := N Avb 759480317 []
abbrev UMi : Step := N AA 54099553 []
abbrev UNi : Step := N Ax 18279925 []
abbrev UOi : Step := N AY 6877166 Zb
abbrev UPi : Step := N An 2792766 []
abbrev UQi : Step := N Ao 3538506 []
abbrev URi : Step := N Al 1310558 []
abbrev USi : Step := N Al 1638198 Ze
abbrev UTi : Step := N Ab 1900540 Ze
abbrev UUi : Step := N Ap 1392638 []
abbrev UVi : Step := N AKb 344420350 []
abbrev UWi : Step := N AKb 325285886 []
abbrev UXi : Step := N AFc 537217 Zf
abbrev UYi : Step := N Ae 2818039 []
abbrev UZi : Step := N Aa 352252 ZE
abbrev Uaj : Step := N Aa 589819 Zf
abbrev Ubj : Step := N Aa 532475 Zf
abbrev Ucj : Step := N Aa 229374 []
abbrev Udj : Step := N Aa 163838 ZE
abbrev Uej : Step := N AC 168190 []
abbrev Ufj : Step := N AGg AGg []
abbrev Ugj : Step := N Ade Ade []
abbrev Uhj : Step := N AK 166430957 []
abbrev Uij : Step := N Anb 138149324 []
abbrev Ujj : Step := N AK 141466313 []
abbrev Ukj : Step := N AK 91537026 []
abbrev Ulj : Step := N AK 87376252 []
abbrev Umj : Step := N Aec 42974003 []
abbrev Unj : Step := N Aec 40825303 []
abbrev Uoj : Step := N Avb 1044285436 []
abbrev Upj : Step := N Af 136313803 Zh
abbrev Uqj : Step := N AK 70733156 []
abbrev Urj : Step := N Ag 397082613 []
abbrev Usj : Step := N Abc 13002257 []
abbrev Utj : Step := N AWb AWb []
abbrev Uuj : Step := N Ak AKj [Ba,Bwb]
abbrev Uvj : Step := N ADb 16252802 [BKc]
abbrev Uwj : Step := N Aed Aed []
abbrev Uxj : Step := N Atc 15574768 []
abbrev Uyj : Step := N ADb ADb []
abbrev Uzj : Step := N Abc 6176071 []
abbrev UAj : Step := N Ae 3997684 []
abbrev UBj : Step := N Ar 11173842 []
abbrev UCj : Step := N Alb 2550129534 Zc
abbrev UDj : Step := N AZ 18284468 []
abbrev UEj : Step := N AB 6823083 []
abbrev UFj : Step := N ABd ABd []
abbrev UGj : Step := N Ay 3931390 []
abbrev UHj : Step := N Aw 2669902 Zz
abbrev UIj : Step := N AR 23732477 []
abbrev UJj : Step := N AZ 19300272 []
abbrev UKj : Step := N Av 13565847 []
abbrev ULj : Step := N Ay 3767582 []
abbrev UMj : Step := N AR 10679614 []
abbrev UNj : Step := N Aw 5488133 ZH
abbrev UOj : Step := N AB 6526427 []
abbrev UPj : Step := N Aw 5933117 Zjb
abbrev UQj : Step := N Ay 7043740 ZH
abbrev URj : Step := N Au 1113969 Zf
abbrev USj : Step := N Al 1113974 Ze
abbrev UTj : Step := N AC 252286 []
abbrev UUj : Step := N Ab 786430 []
abbrev UVj : Step := N Aq 393166 []
abbrev UWj : Step := N AC 242942 []
abbrev UXj : Step := N AC 224254 []
abbrev UYj : Step := N AC 177534 []
abbrev UZj : Step := N Aa 237566 []
abbrev Uak : Step := N Ae 3801077 []
abbrev Ubk : Step := N Al 1310558 Ze
abbrev Uck : Step := N AF 539645 [Bdc,Bf]
abbrev Udk : Step := N AOb 57038 []
abbrev Uek : Step := N Asd Asd []
abbrev Ufk : Step := N ACb 3653111 []
abbrev Ugk : Step := N Aqc 1495844 []
abbrev Uhk : Step := N Ap 1802238 []
abbrev Uik : Step := N Ajb 9174912 []
abbrev Ujk : Step := N AX 1638377 []
abbrev Ukk : Step := N ACc ACc []
abbrev Ulk : Step := N AC 738170 Zf
abbrev Umk : Step := N AC 485884 []
abbrev Unk : Step := N AHg AHg []
abbrev Uok : Step := N AL 217853 Zk
abbrev Upk : Step := N Aa 155646 []
abbrev Uqk : Step := N AJb 18541956 [Ba,Bq,Bd]
abbrev cfg := fiveCfg [3,7,13,23,79,157,313]
def r0 : St := ⟨Ab,[37,733,AM,ACd,Aa,Aq,Ab],0,⟨100013551071929735800371788440833450150299153989632000,50086833540683088302162424580957878634052138782026333⟩⟩
def l0 : List Step := [
N 1061973 15000368 Zkb,N Acb 27176181 [BU,Ba,Bd,Bec],N 3678994 45067676 [Ba,Bd],N 29946486 394919283 [Bg,Bfc,Bvc],N 278525022 3411931519 [BO,BDe,Be],N Aib 4831800043 [BDe,Be],N AIg 5776554364 Zc,UCe,UDe,N AIg 4110240605 Zc,UQb,Uxd,N AUb 597221140 [Bvc],N AYc 1048389064 [],N AYc 548494940 [],N Ah AWh [],N Ac AVj [Bd,Bec,Bg],N Ah AKg [Bec,Bg],N Arc 59400902 Zd,UYg,UKc,N Arc 44853742 Zd,Uic,UY,N Ah ALg [Bec],N Arc 24245266 [],N Arc 23033002 [],N Afb 18659242 [Ba,Bab,Bd],N Ac Alh [Bab,Bd],N Agb 37981180 [Bd,Bqb,Bg],N Ah AMg [Bqb,Bg],UZg,UYg,UQ,N AQb 44529657 Zd,Uic,Uw,ULc,Uh,N Agb 22264829 [Bd,Bqb],N Ah Amh [Bqb],N AQb 23574524 [],UEe,UG,N Ac Aff [Bqc,Bab,Bd,Bec],N AGc 23093620 Zg,Ujc,N Agb 24229373 [Bd,Bec,Bqb],N Ah AWd [Bec,Bqb],N Arc 21820739 [Bqb],N AQb AQb [],N AQb 26193916 [],N Arc 20608476 [],N AQb 23574524 [],N Ah ASe [Bec],UFe,UFe,N AGc 16279108 [],N Agb 16371198 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d0 : ¬Viable cfg r0 :=
  close_chunk cfg r0 l0 [] (by decide +kernel)
    (closed_nil _)
def r1 : St := ⟨Aq,[37,733,AM,ACd,Aa,Aq],0,⟨190760709899768325424903466111819172192190464000,95533235690915640292745051052110539902862628259⟩⟩
def l1 : List Step := [
N 351000 4299750 [Bid,Bjd,BF,Bf,BJb,BM,BU,Ba],N 4817707 49983709 [],N 1181077 14468193 Zkb,N Acb 27176181 [BU,Ba,Bec],N 5654345 58663829 [],N 4415095 54084913 [Bec,Bg],N Arc 59400902 Zd,UGe,Uyd,UKc,N Arc 23033002 [],N Afb 18659242 [Ba,Bab],N Ac 31719174 [Bab],N Agb 47149051 [Bqb,Bg],UZg,UGe,Uyd,UQ,N Agb 22264829 [Bqb],UEe,N Ac Aff [Bqc,Bab,Bec],N AGc 23093620 [],N Agb 24229373 [Bec,Bqb],UFe,N AQb 24884220 [],UFe,N AGc 15143357 [],N Agb 15716350 [],N 1062244 13012489 Zkb,N Acb 22264823 Zbb,N 3682248 38203323 Zb,N 30163399 312945264 [Bg,Bfc,Bvc],N 298489250 3096825968 [BO,BDe,Be],N Aib 4294933372 [BDe,Be],N AIg 5443291612 Zc,N Ai 8724152315 [],N Ai AWj [],N AIg 3776977853 Zc,Uzd,N Ai 4160749566 [],N AUb 523878193 [Bvc],N AYc 888700664 [],N AYc 444350332 [],N Ac AMf Zd,Uw,N Afb 15621691 [Ba,Bab],N Ac Aij [Bab],N Agb 32087548 [Bqb],N AQb 36671482 Zd,Uk,N Agb 17680894 [],N Ac Ajj [Bqc,Bab],N AGc 19686364 [],N Agb 19645438 [],N AGc 14007605 [],N Agb 13751806 [],R,N Aob 6183580 [BM,Ba],N Acb 8021884 [Ba,Blb],N Ac AXd [Blb],N ASb 10414450 [],UHe,Ux,N Acb 4911358 Zbb,N Afb 4122390 [],Up,Uah,Ui
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d1 : ¬Viable cfg r1 :=
  close_chunk cfg r1 l1 [r0] (by decide +kernel)
    (closed_cons d0 (closed_nil _))
def r2 : St := ⟨Acb,[Aa,Azb,Ab,Aob,Al,Acb],0,⟨454197167387523523792713081144369610721786596276090915047273847062528000,227462002091862758395043604582597875388758589810523336629898969896592323⟩⟩
def l2 : List Step := [
N 3749525 45931681 [Ba,Blb,Bd],N 35360754 466319943 [Bbb,Bfc],N 79133414 1043571896 [Bfc],N 1415162646 17335742413 [BEe,Be,⟨Aoh,5,0,[AUb]⟩,BOc,BZ,Brc],N 6943820481 85061800892 [BOc,BZ,Brc],N 45868207198 561885538175 [BHd,Bkc],N AZd 858887782393 [Bkc,BTe],N 137955283689 1689952225190 [BTe,⟨AXj,3,0,[AZd]⟩],N Akj 2102888979964 [⟨AXj,3,0,[AZd]⟩],N AXj 2542307835882 [],N AXj 1855197609968 [],N Akj 901238134270 [],N AMc 858986700793 [BTe],N Akj 901238134270 [],N 36253827914 444109391946 [Bkc],Ubh,N 19682006088 241104574578 [BHd,Bkc],N AZd 292021846013 [Bkc],N AMc 343594680317 [],N AMc 292055478269 [],N 4149872309 58616946364 [BOc,BZ,Brc],N 8420348973 118937429243 [BZ,Brc],N 429133342853 6061508467798 [BTe],N 1144232608910 16162285600853 [⟨14560431455263,5,0,[Ab,Aob]⟩],N 14560431455263 14560431455263 [],N 39131571998 552733454471 [BHd,Bkc],N AZd 798765637625 [Bkc],N AMc 1297069918198 [⟨AXj,3,0,[AZd]⟩],N AXj 1374220451828 [],N AMc 798857631737 [],N Arb 113265826290 [Brc],N 31911654535 450752120306 [Bkc],Ubh,N AVc 101255177278 [],N 2995697147 36697290050 [BOc,BZ,Bfe],N Aud 58300642408 [BZ,Bfe],N 10507388896 128715513976 [Bfe],N ANf 262861122385 [Bkc],N AMc 292055478269 [],N ANf 73762049648 [],N Arb 57438120440 [Bfe],N ANf 73762049648 [],N ANf 41574973438 [],N Aud 21990593188 [BZ,Brc],N Arb 26303438332 [Brc],N AVc 32857640308 [],N AVc 24810871253 [],N Arb 21472194557 [Brc],N AVc 24810871253 [],N AVc 19446358550 [],N AUb 791056072 [],N 8151969 99861620 [Bd,Bbb,Bc,Bfc],N Ah 205520491 [Bbb,Bc,Bfc],N Apb 259699955 [Bc,Bfc],N Ad 390067289 [Bfc],N AUb 633892614 Zs,UIe,N AUb 377192299 [],N Ad 255850588 [Bfc],N AUb 340520825 [],N AUb 240983968 [],N Apb 111870750 [Bc,Bfc],N Ad Alj [Bfc],N AUb 151924676 [],UJe,N Ad Amj [Bfc],UJe,N AUb 104775638 [],N Ah 60817288 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d2 : ¬Viable cfg r2 :=
  close_chunk cfg r2 l2 [] (by decide +kernel)
    (closed_nil _)
def r3 : St := ⟨Al,[AM,Aa,Azb,Ab,Aob,Al],0,⟨173397936386582658797428212785398142287136326397916354271248384000,86837742853916333374835450141883313865229967504096691417928430653⟩⟩
def l3 : List Step := [
N 1542094 18890651 [Bj,BM,Ba,Blb,Bab,Bd],N 5828440 71398390 [Blb,Bab,Bd,Bbb,Bc],N 36308384 478816814 [Bbb,Bc,⟨335279617,1,0,[AM,Aa]⟩],N 84042124 1108305510 [⟨335279617,1,0,[AM,Aa]⟩],N 335279617 1278253539 [],N 79110343 1043267647 Zs,N AS 1241504490 [],N 335279617 398144545 [],N 13135343 160907951 [Bd,Bqb,Bbb,Bc],N 60511738 797998544 [Bbb,Bc],N 1132930332 13878396567 [BEe,Be,BOc],N 3124539226 38275605518 [BOc],N Aud 61880506416 [],N 2398049788 33872453255 [BOc],N Aud 47561050385 [],N Aud 15853683462 [],N 615595235 7541041628 [BEe,Be],N AYh 11886361208 Zc,N Ai 24293408756 [],N Ai 12482248697 [],N 35199522 464193696 [Bbb,Bc],N 78330473 1032983112 [],N 74029103 976258795 Zs,N AS 1140841964 [],N Apb 207759964 Za,N Ad 272627675 [],UKe,N Ah 112197410 [Bbb,Bc],N Apb 127852286 Za,UR,Ukc,N Apb Ahj Za,Ue,Ul,R,N Ac Alh [Blb,Bab,Bd],N ASb 46431091 [Bab,Bd,Bg],N Agb 74652664 [Bd,Bqb,Bg,Bbb],N Ah 112197410 [Bqb,Bg,Bbb],N AQb 197764067 [Bg,Bbb],N Af 379581513 ZV,N Apb 723164492 [],N Apb 259699955 [],N Af Aai ZV,N Apb 195773812 [],N Apb 127852286 [],N AQb 103465968 [Bg,Bbb],N Af Aqh ZV,N Apb 159815357 [],N Apb 111870750 [],N Af Anj ZV,N Apb 95889214 [],Uch,N Ah 60817288 Zd,UGe,Uyd,UQ,N Agb 39945724 [Bd,Bqb,Bg],N Ah AMg [Bqb,Bg],UZg,UGe,Uyd,ULe,N AQb 48458744 Zd,UQ,Uw,ULc,Uh,N ASb 23866448 [Bab,Bd],N Agb 30123004 [Bd,Bqb],N Ah Afg [Bqb],N AQb 40600570 [],N AQb 32742394 [],UMc,N Agb 22264829 [Bd,Bqb],N Ah AXh [Bqb],N AQb 24884220 [],UEe,Uxb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d3 : ¬Viable cfg r3 :=
  close_chunk cfg r3 l3 [r2] (by decide +kernel)
    (closed_cons d2 (closed_nil _))
def r4 : St := ⟨Aob,[AM,Am,Aa,Azb,Ab,Aob],0,⟨165385347090730926853242328456345133270449584908280004608000,82825114530268419266625256347610622058368203165345211935299⟩⟩
def l4 : List Step := [
N Aob 8190532 [Bm,Bh,BM,Ba,Blb],R,N 1541822 18887319 [BM,Ba,Blb,Bab],N 3747915 45911958 [Ba,Blb],N 35218026 464437717 [Bbb,Bfc],N 78422162 1034192261 [Bfc],N 1217666082 14916409504 [BEe,BT,Be,⟨Aoh,5,0,[AUb]⟩,BOc,Brc],N 3866623295 47366135363 [BOc,Brc],N Aud 92565055052 [Brc],N 23144326358 283517997885 [Bkc],N AMc 343594680317 [],N AVc 76444306024 [],N 2812301999 34450699487 [BOc,Brc],N Aud 54720778400 [Brc],N AVc 85832203256 [],N AVc 48280614331 [],N 2812291462 39723616900 [BOc,Brc],N Aud 61880506416 [Brc],N AVc 101255177278 [],N AVc 57668511562 [],N Aoh 27828409641 [BOc,Bfe],N Aud 36821458363 [Bfe],N ANf 45598357964 [],N ANf 28163691683 [],N Aud 17387910893 [Brc],N AVc 20116922638 [],N AVc 16093538110 [],N AUb 791056072 [],N 8144360 99768410 [Bbb,Bc,Bfc],N Apb 111870750 [Bc,Bfc],N Ad Alj [Bfc],N AUb 151924676 [],UJe,N Ad Amj [Bfc],UJe,N AUb 104775638 [],N Ac Alh [Blb,Bab,Bge],N ASb 46431091 [Bab,Bge,Bg],N Agb 74652664 [Bqb,Bg,Bbb],N AQb 103465968 [Bg,Bbb],N Af Aqh ZV,N Apb 159815357 [],N Apb 111870750 [],N Af Anj ZV,N Apb 95889214 [],Uch,N Agg 48452833 Zd,ULe,UQ,N Agb 39945724 [Bqb,Bg],N AQb 48458744 Zd,UQ,Uw,N Agg 26190721 [],N ASb 23866448 [Bab,Bge],N Agb 30123004 [Bqb],N AQb 32742394 [],N Agg Agg [],N Agb 22264829 [Bqb],UEe,N Acb 9986428 [Ba,Blb],N Ac Agf [Blb],N ASb 14753804 [],N ASb 10848385 [],N Ac Avd [Blb],N ASb 9546579 [],UHe
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d4 : ¬Viable cfg r4 :=
  close_chunk cfg r4 l4 [r3] (by decide +kernel)
    (closed_cons d3 (closed_nil _))
def r5 : St := ⟨Ao,[37,733,AM,Aa,Azb,Ab,Ao],0,⟨418952440476714144178374731320315267888631549359620330847469568000,209811659942753222586489042212914278344136008980099373705785998999⟩⟩
def l5 : List Step := [
N Ao 11270799 Zkb,N Acb 15225209 Zbb,N Afb 18659242 [Ba,Bd],N Ac Alh Zg,ULc,Uh,UG,N Ac Aff Zg,UH,N Afb 11933236 [Ba,Bab],N Ac Ahg [Bab],N Agb 17026046 Zg,UI,Udh,N Ac Ahf [Bqc,Bab],N AGc 14007605 [],N Agb 13751806 [],N AGc 10221766 [],N Agb 11132414 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d5 : ¬Viable cfg r5 :=
  close_chunk cfg r5 l5 [] (by decide +kernel)
    (closed_nil _)
def r6 : St := ⟨Afb,[AM,Aa,Azb,Ab,Al,Afb],0,⟨693591745546330635189712851141592569148545305591665417084993536000,347351271590724255561491733571805118041812186604799689124708757341⟩⟩
def l6 : List Step := [
N Afb 8027813 Zb,Ufb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d6 : ¬Viable cfg r6 :=
  close_chunk cfg r6 l6 [] (by decide +kernel)
    (closed_nil _)
def r7 : St := ⟨Ac,[37,733,AM,Azb,Ab,Al,Ac],0,⟨838001582542154628193566361048446587799758321496305242088669184000,419671848186698845220550586783113007265863199753621372312435945853⟩⟩
def l7 : List Step := [
N Ac AXd [Bqc],N AGc 8328846 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d7 : ¬Viable cfg r7 :=
  close_chunk cfg r7 l7 [] (by decide +kernel)
    (closed_nil _)
def r8 : St := ⟨Al,[37,733,AM,Aa,Azb,Ab,Al],0,⟨199796670922189745489459520281099220031452018728471887872000,100058352974020716644334757287526964105529470974484331678243⟩⟩
def l8 : List Step := [
N Al 7928880 [Bh,Bj,BM,BU,Ba,Bqc],N 1180586 16675777 [Bj,BM,BU,Ba,Bqc,Bab],N 2701678 38161201 [BU,Ba,Bqc,Bab],N 12183346 149245988 [Bbb,Bc,Bvc],N Apb 183787660 [Bc,Bvc],N Ad Abi [Bvc],N AYc 298547878 [],N AYc 215232192 [],N Ad Awf [Bvc],N AYc 208289218 [],N AYc 159688400 [],N 7591873 107235206 [Bab,Bg,Bbb],N 27565085 415199092 [Bg,Bbb,⟨147829207,3,0,[37,Azb]⟩,BCf,BRd],N 154434956 2181393753 [BCf,BRd,⟨732154117,1,0,[733,Azb]⟩,BO,BT,Be],N AYj 3802125685 [BRd,⟨732154117,1,0,[733,Azb]⟩,BO,Be],N 1535571640 18810752590 Zc,N 5389034617 76120113965 [],N 732154117 5536915509 [BO,Be],N Aib 11139983433 Zc,N Ai 26306674675 [],UCe,N Aib 5301558380 Zc,N Ai AVk [],Uzd,N Axf 3626860534 [BO,BT,Be],N Aib 4831800043 ZC,N Alb 5771345788 Zc,N Ai Aoj [],N Ai AJg [⟨AWk,7,0,[37,Ae]⟩],N AWk 5897174550 [],N Alb 4160737662 Zc,UQb,N Ai Are [⟨AWk,7,0,[37,Ae]⟩],N AWk AWk [],N 732154117 2379500880 [BO,BT,Be],N Aib 2885658358 ZC,N Alb 3086998910 Zc,Uxd,URb,UMe,UZ,US,N Aib 2684333357 ZC,N Alb 2684346878 Zc,UAd,UZ,Uy,Ulb,Uz,N Apb 723164492 [BCf,BRd],N AYj 775944017 [BRd],N Axf 888700925 [],N Axf 888700925 [],N 147829207 425008969 [BRd],N Axf 432340990 [],N AYj 349174807 [],N Axf 408322046 [],N Af Aai [Bbb,⟨147829207,3,0,[37,Azb]⟩],N Apb 171801508 [],N 147829207 147829207 [],N Apb 123856902 [],N AGc 62844933 [],N Agb 51732986 [Bqb],N AQb 64175094 ZV,N Apb Apb [],N Acb 32087539 Zbb,N 5643113 69128134 [Bbb,Bc],N Apb Ahj Za,Ul,Ul,N 4408244 62266446 Zd,N Af Aig [Bbb,BUe],Uch,N ANg ANg [],N Afb 21696793 [Ba,Bab],N Ac AMf [Bab,Bg],N Agb 56316922 [Bqb,Bg],N AQb 68104182 [Bg,Bbb],N Af Ath ZV,N Apb 87898446 [],Uyd,UKc,Uw,N Agb 26193917 [Bqb],N AQb 27503611 [],N Ac Aij [Bqc,Bab],N AGc 27258043 [],N Agb 28158460 [Bqb],N AQb 28813307 [],N AGc 18550612 [],N Agb 18335742 [],R,N Acb 9986428 Zbb,N Afb 10631428 Zb,Umb,Ulc,R,R,N AGc 6814510 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d8 : ¬Viable cfg r8 :=
  close_chunk cfg r8 l8 [r5,r6,r7] (by decide +kernel)
    (closed_cons d5 (closed_cons d6 (closed_cons d7 (closed_nil _))))
def r9 : St := ⟨Ab,[37,733,AM,Am,Aa,Azb,Ab],0,⟨190564215795337246567745391551225449456198131646464000,95434822145535937099667181352540437528582246860818269⟩⟩
def l9 : List Step := [
N Ab Adi [BJb,Bm,Bh,BM,BU,Ba],R,R,N Ae 7929833 [BM,BU,Ba,Bqc],N Acb 9986428 Zbb,N Afb 10631428 Zb,Umb,Ulc,N Afb 8027813 Zb,Ufb,N Ac AXd [Bqc],N AGc 8328846 [],N AGc 6814510 [],Ueh,N Afb 5641166 Zb,Ugb,UJ,N Afb 4773294 Zb,Uc,Uyb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d9 : ¬Viable cfg r9 :=
  close_chunk cfg r9 l9 [r4,r8] (by decide +kernel)
    (closed_cons d4 (closed_cons d8 (closed_nil _)))
def r10 : St := ⟨Azb,[37,733,AM,Am,Aa,Azb],0,⟨363472396460222714553347380735827349579235328000,182027824732514704922432143754356750269570381987⟩⟩
def l10 : List Step := [
N Azb 2684398 [Bf,BJb,Bm,BM],R,N Aob 2983306 [Bm,BM],N Al 3997204 [Bj,BM],N Ao Auh [BM,Ba],N Acb 6057341 Zb,Ux,Uq,N Acb 4583934 Zb,Uc,Ufh,N Al 3407452 [Bj,BM],N Ao 3669562 [BM,BU],UNe,Uzb,Uzb,N Acb 3437950 [],N Acb Acb []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d10 : ¬Viable cfg r10 :=
  close_chunk cfg r10 l10 [r9] (by decide +kernel)
    (closed_cons d9 (closed_nil _))
def r11 : St := ⟨Ab,[37,733,AM,Am,ACd,Aa,Ab],0,⟨381567997924283267459604247195219792112910336000,191090162338410399800704375554470734284528840003⟩⟩
def l11 : List Step := [
N Ab 3047417 [BJb,Bm,Bh,BM],N Aob 3471484 [Bm,Bh,BM],N Al 4718011 [Bh,Bj,BM,Ba],N Ae 7471082 [Bj,BM,Ba,Blb],N Ao Aei [BM,Ba,Blb],N Acb 15225209 [Ba,Blb],N Ac Aff [Blb],N ASb 26470061 [],N ASb 17357417 [],N Ac Agf [Blb,Bab],N ASb 14753804 [Bab],N Agb 15716350 [],N Agb 13096958 [],N ASb 10848385 [Bab],N Agb 11132414 [],N Acb 9495292 [Ba,Blb],N Ac Akg [Blb],N ASb 13018063 [],N ASb 9980514 [],N Ac Aif [Blb],N ASb 8678708 [],N ASb 7376902 [],N Ao 5635399 [BM,Ba],N Acb 7039612 [Ba,Blb],N Ac Alg [Blb],UHe,N ASb ASb [],Uhb,Ugh,Ur,Uc,N Ae Avh [BM,Ba],Ugh,Ur,Uc,N Acb 3601662 [],N Al 3800620 [Bh,Bj,BM,BU],N Ae Amg [Bj,BM,BU,Ba],N Ao 6028567 [BM,BU,Ba],N Acb 7039612 Zbb,N Afb 7376909 Zb,USb,UBd,N Afb 5641166 Zb,Ugb,N Ac Ake [Bqc],N AGc AGc [],Ueh,N Afb 5424198 Zb,Ur,Ugb,N Afb 4556326 Zb,Ui,Uq,N Ao 4455897 [BM,BU,Ba],N Acb 4747646 Zbb,N Afb 4122390 [],Up,Uah,Ui,UNe,Uzb,Uzb,N Ae 3801077 [BM,BU],UNe,Uzb,Uzb,N Acb 3110526 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d11 : ¬Viable cfg r11 :=
  close_chunk cfg r11 l11 [] (by decide +kernel)
    (closed_nil _)
def r12 : St := ⟨Aa,[37,733,AM,Am,ACd,Aa],0,⟨727783199165884528083046430960120758272000,364476255063372541758053080763915058516669⟩⟩
def l12 : List Step := [
N 150055 1838173 [BSd,Bz,Bid,Bjd,Bf,BJb,Bm],N 486575 5048215 [Bjd,Bf,Bm,BM,Ba],N 18914614 196239120 [Bge,Bbb,Bc],N 194463823 2017562163 [BDf],N Aak 1999567870 [],N Apb 287667643 Za,N Ad 478147000 [],N Ad 272627675 [],N 6764646 82866913 [Bab,Bd,Bge,Bc],N 19089295 233843863 [Bqb,Bc],N 214390952 2626289162 [BDf,BId,Be],N Aak 2888264702 [BId,Be],N AQd 2415605761 Zc,UAb,UNc,Uhh,US,Uab,UCd,N Ah 142606055 [Bge,Bc],N 24693921 256199430 Za,UOe,UT,N Agg 103453348 Za,UOc,UA,N Al 9894718 [Bj,BM,Ba],N Ao 16775144 [BM,Ba,Bab],N 4119928 42744253 Zb,N 232438839 2411552954 [BDf,Be],N Aak 2555003390 Zc,UAb,UZ,N Ac Ack [Bab],N Agb 36016636 [Bqb,Bg],N AQb 41910266 Zd,UBb,Uh,N Agb 18990590 [],N Acb 14079226 Zb,N Ac Ayf [],N Ac AOd [Bab],Udh,N Acb 6057341 Zb,Ux,Uq,R,N ANd 2531773 [Bjd,Bf,Bm],N Azb 5181513 [Bf,Bm,Ba],N 8843395 108331588 [Bd,Bbb,Bc],N 18700688 229083428 [Bbb,Bc],N Apb 343603018 Za,N Ad 570420983 [BRd,BE],N Axf 600473598 Zs,UIe,UDd,UCd,N Apb 123856902 Za,UR,UCb,N Al 9894718 [Bj,Ba],N Ao 17823590 Zb,N Ac Alh [],UPe,Uq,N Ab 5930996 [Bm,Bh,Ba],N Al 10877637 [Bh,Bj,Ba],N 4809550 58916987 [],N Ao 17823590 [Ba,Bd],N Ac Ahi Zg,Uih,Us,Umb,N Ae Adk Zb,Umb,Ugb,N Al 3407452 Zj,UQe,R,R,N Aob 1844225 [Bm],UEd,Unb,UEd,Unb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d12 : ¬Viable cfg r12 :=
  close_chunk cfg r12 l12 [r1,r10,r11] (by decide +kernel)
    (closed_cons d1 (closed_cons d10 (closed_cons d11 (closed_nil _))))
def r13 : St := ⟨ACd,[37,733,AM,Am,ACd],0,⟨5552545159651828980125781486206976000,2780754362623101538540585490031471939⟩⟩
def l13 : List Step := [
N 69960 725835 [Bl,BSd,Bz,Bid,Bjd,Bf],R,N Ate 827186 [Bz,Bjd,Bf],N Aq 1408846 [Bjd,BF,Bf],N Azb 2247403 Zm,N Au 4193768 [Bf,BM],N 19163878 198825234 ZV,N Apb 287667643 [],N Acb 5075070 [],N Ab Adi [Bh,BM],N Ae Adk [BM,Bab],N Acb 16371193 [],N Agb Agb [],N Acb 6548477 [],Ujh,N Ab 4947958 [Bh,BM],N Ae 9895907 [BM],N Acb 14079226 [],N Acb 6057341 [],UFd,N Ae AOg [BM],N Acb 3601662 [],N Azb 1061273 [Bf,Bm],N Ab Arg Zo,N Al 2096894 [Bh,Bj],N Ae Azf [Bj,BM],N Ao 2752171 [BM],Ufh,N Acb Acb [],UPc,N Ae Aji [],UGd,N Ab Akf Zo,Ukh,UTb,Uob,N Aq 999298 [Bid,Bjd,BF,Bf,BJb],N ANd 1088425 [Bjd,BF,Bf],N Azb 1435840 Zm,Ujh,N Ab Adi Ze,N Ae 9895907 [],UFd,N Ae AOg [],N Au 1408843 Zf,UFd,N Ae AOg [],UHd,N Ae 2031610 [],N Azb 1248557 [BF,Bf,BJb],N Au 1605426 [Bf,BJb],N Ab Aqg [BJb,Bh],N Aob 2983306 [Bh,BM],N Ae 3997684 [BM],N Acb 4583934 [],Ufh,N Ae AOg [BM],N Acb 3437950 [],N Aob 1410290 [],N Ab 1900540 [BJb,Bh],N Aob 2006951 Ze,Umc,Ubb,N Aob 976354 [],N Au 1212260 [Bf,BJb],N Ab Arg [BJb,Bh],N Aob 1844225 Ze,Ubb,Ubb,N Aob 922112 [],N Ab Asg [BJb,Bh],N Aob 1301806 Ze,UId,UDb,Ulh,N ANd 686181 [Bjd,Bf],N Azb 811562 Zf,N Ab Akf Zo,Ukh,UTb,Uob,N Ab 1048574 Zo,UGd,URe,N Azb 780348 Zf,N Ab Atg [BJb,Bm,Bh],N Aob 976354 [],UQc,UK,UK,N Ab 983038 [BJb],Ulh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d13 : ¬Viable cfg r13 :=
  close_chunk cfg r13 l13 [r12] (by decide +kernel)
    (closed_cons d12 (closed_nil _))
def r14 : St := ⟨40927,[37,733,ANc,Am,40927],0,⟨14560133796401208130355457756758016000,7292108271870037590046167895849173579⟩⟩
def l14 : List Step := [
N 40927 202076 [⟨81853,1,0,[40927]⟩,Bl],N 81853 266022 [Bl,BSd,Btd,Bz],N Aa 401404 [BSd,Btd,Bz],N Ate 393252 [Btd,Bz],N Aue 468238 ZD,Uib,Ut,Uj,Uj,N Aq 458694 [],N Aue 452630 ZD,Uib,Ut,UL,UL,USe,N Ate Ate [],N Aue 280942 ZD,UTe,UTe,N Aa 303101 [BSd,Btd,Bz],N Ate 244087 [],N Aue 296550 ZD,Umh,Unh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d14 : ¬Viable cfg r14 :=
  close_chunk cfg r14 l14 [] (by decide +kernel)
    (closed_nil _)
def r15 : St := ⟨Am,[37,733,AM,ANc,Am],0,⟨355749946159138197086480105472000,178173535120337126836713365158677⟩⟩
def l15 : List Step := [
N 12760 144347 [⟨ACd,3,0,[ANc]⟩,BPb,BVe,Bl],R,N 57733 598979 [Bl,BSd,Btd,Bid,Bf],N Aa 1359861 [BSd,Btd,Bid,Bf,BJb],N Ate 2047625 [Btd,Bf],N 927555 9623382 [BM,Ba],N Acb 15225209 Zb,N Ac Ayf [],N Ac AOd [Bab],Udh,N Ab 3964920 [Bh,BM],N Ae 5636079 [BM,BEf,Ba],N Acb 6548477 [BEf,Ba],N 3995647 7491838 Zb,UM,Unc,N 3995647 5993470 Zb,UJ,Ur,N Acb 4256510 [BEf,Ba],N 3995647 4245374 Zb,UN,UN,N Aue 2122679 [Bid,Bf,BJb],N ANd 3572876 Zf,N 878493 10761539 [Bh,Ba],N 5416075 66346918 [Bw],N AH Aki Za,Um,Umb,N Ab 3735544 [BJb,Bh,BM,BU],N Aob 4664806 [Bh,BM,Ba],N Ae 7471082 [BM,Ba,Blb],N Acb 9495292 [Ba,Blb],N Ac AOd [Blb],N ASb 13451998 [],N ASb 9980514 [],N Ac Aif [Blb],N ASb 9112643 [],N ASb 7376902 [],Ugh,Ur,Uc,N Ae Amg [BM,BU,Ba],Ueh,N Afb 5424198 Zb,Ur,Ugb,N Afb 4556326 Zb,Uc,Uq,UNe,Uzb,Uzb,N Aob 2332402 [],N ANd 1443347 Zf,UJd,N Ae Aug [],N Ab Arg [BJb,Bh],N Aob 1844225 Ze,Ubb,N Ae Aji [],N Aob 1084838 [],N Ate 664460 [Btd,Bf],N Aue 952084 Zf,UUe,URc,USc,N Aue 764788 [Bid,Bf],N ANd 757166 Zf,UVe,UWe,N Ab APg [BJb,Bh],Ulh,UO,N ANd 544212 Zf,UEb,UEb,R,UUb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d15 : ¬Viable cfg r15 :=
  close_chunk cfg r15 l15 [r13,r14] (by decide +kernel)
    (closed_cons d13 (closed_cons d14 (closed_nil _)))
def r16 : St := ⟨ANc,[37,733,AM,ANc],0,⟨43426507099504174449033216000,21752354428071923676805440747⟩⟩
def l16 : List Step := [
N 4988 47074 [BAb,⟨ACd,3,0,[ANc]⟩,BVe],R,N ACd 70231 [BVe],N 40927 86969 [⟨81853,1,0,[40927]⟩],N 81853 92084 [],N 40927 46042 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d16 : ¬Viable cfg r16 :=
  close_chunk cfg r16 l16 [r15] (by decide +kernel)
    (closed_cons d15 (closed_nil _))
def r17 : St := ⟨Ab,[37,61,733,AHc,Am,Ab],0,⟨1249960275679194705897133089037605666816000,625981556287345624524222206066474725438809⟩⟩
def l17 : List Step := [
N Ab Adi [BJb,Bm,Bh,BU],N Aob 9004161 [Bm,Bh,Blb,BDc],N 4746257 49242416 [Blb,BDc,Bgc,Bd,BEc],N 15001123 155636650 [Bd,BEc],N 141705049 1735886850 [],N AZc 301826038 [],N 11679478 121174584 [BPc,Bd],N 43319626 490053268 [],N 38438630 398800786 [⟨255852511,5,0,[Avc]⟩],N 255852511 463732676 [],N Alc 89007095 [Bd,BEc,BFc],N 17988993 186635802 [BEc,BFc],N 41115828 465122804 [BFc],N Aad 947663769 [],N Aad 240842725 [],N AZc 121929724 [BFc],N Aad 136128497 [],N Aad 89007094 [],N Ah Ani [BEc],N AZc 85950460 [],N AZc 55967742 [],N 4743676 49215638 [Blb,BDc,Bgc,BEc],N 14975376 155369526 [BEc],N AZc 301826038 [],N 11663865 121012599 [BPc],N 43105612 487632235 [],N Alc 89007095 [BEc,BFc],N AZc 121929724 [BFc],N Aad 136128497 [],N Aad 89007094 [],N AZc 55967742 [],N ASb 9546579 [BDc],Uoh,Uph,N Al 8911799 [Bh,Bj,BU,BDc],N 2443433 29932054 [BU,BDc,Bgc],N 8250887 85602952 [Bgc,BEc],N 38908880 440156705 [BFc,Bvc],N Aad 790592426 [Bvc,BFf],N 209999485 2178744656 [BFf,⟨2046820351,25,0,[61]⟩,BT,Be],N Apj 2974277308 Zc,N Ai 4294967294 [],N 2046820351 2174746622 ZC,Uy,Uab,Un,Uy,Un,Ulb,N Apj 703592481 [],N AYc 645696575 [BFf],N Apj Apj [],N AZc 115933180 [Bvc],N AYc 118030556 [],N Avc 42975226 [Bgc,BPc],N Alc 65446393 [BPc],N Amd 99942381 [BUe,BFc],N ANg 82434144 [],N Aad 99478516 [],N Amd 54968309 [],N Alc 39922300 [BEc],N AZc 39976958 [],N Ao 14022971 [BU,BDc,Bgc],N Afb 17140466 [BDc,Bgc,Bd],N Avc 21487612 [Bgc,BPc,Bd],N Alc 28141948 [BPc,Bd],N Amd 31981562 Zg,N Ah Aoi [],Uih,N Amd 23986171 Zg,UVb,UWb,N Alc 20288382 Zg,UH,UI,N Avc 15990782 [Bgc,BPc],N Alc 17670526 [BPc,Bd],N Amd 18989052 Zg,UG,Us,N Amd Amd [],N Alc 15052670 [],N Afb 9329620 [BDc],Uoh,Uph,N Ae 8912870 [BU,BDc],N Afb 9329620 [BDc],Uoh,Uph,N Afb 4773294 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d17 : ¬Viable cfg r17 :=
  close_chunk cfg r17 l17 [] (by decide +kernel)
    (closed_nil _)
def r18 : St := ⟨Am,[37,61,733,AHc,Am],0,⟨2384110022886647617143884828639232000,1193967342862488721872223049716042407⟩⟩
def l18 : List Step := [
N 236737 2456146 [Bz,BFe,⟨378361,1,0,[37,AHc]⟩,BGe,Bf,BJb,Bm],N 2445537 25372446 [BU,BDc,Bgc,Bec],N 8274921 70336828 [Bgc,BEc],N 39449202 335318217 [BFc,Bvc],N Aad 670171064 [Bvc],N 226762632 2352662307 [⟨2046820351,25,0,[61]⟩,Be],N 2046820351 2174746622 Zc,Ud,Ud,N AYc 548494940 [],N AZc 91947004 [],N Avc 35979259 [Bgc,BPc,Bec],N Alc 56283898 [BPc,Bec],N Amd 85950447 [Bec,BFc],N Arc 112740487 [BFc],N Aad 125657074 [],N Aad Aad [],N Arc 59400902 [],N Amd 45973495 [Bec],N Arc 48490532 [],N Arc 33943372 [],N Alc 32068732 [Bec,BEc],N Arc 29094319 [],N AZc 33980414 [],N Arc 20608476 [],N 700050 5950425 [Bm,BHe],N 2106701 17906958 [BHe,Bgc],N 7985712 67878552 [Bgc,⟨22892983,3,0,[ASg]⟩],N 33640992 285948432 [BUe,BFc],N ANg 383076317 [BFc],N 204110296 1543584113 [],N Aad 486921163 [],N 22892983 103018423 [BUe,⟨96860671,9,0,[37,AHc]⟩],N ANg ANg [],N 96860671 96860671 [],N Alc 22251773 [],N ASg 7690611 [],N 632469 5375986 [Bm],N 1594102 13549867 [Bj,BDc,BGf],N 6648224 56509904 [BDc,BGf,BEc],N 39457008 335384568 [⟨255852511,5,0,[Avc]⟩],N 255852511 367787984 [],N 14744258 125326193 [BEc],N AZc 227868664 [],N AZc 67960829 [],N Avc 15990782 [BGf,BPc],N 12107551 18161326 [BPc],N Amd 18989052 [],N Amd Amd [],N 12107551 13620994 [],N AVe 4716022 [Bf,BJb,Bm,BU],N 3168836 38818241 [BU,Bgc,Bd],N 36347513 377105447 [BWe,Bvc],N 84188114 952378039 [Bvc,⟨127926013,1,0,[Api]⟩],N 347674318 3607121049 [⟨2046816223,5,0,[Api]⟩,Be],N 2046816223 4349484473 Zc,UDe,Uzd,N 246236110 2554699641 [BDe,Be],N AIg 2777189598 Zc,UKd,Uab,N AYc 597095758 [],N Alc 56283898 Zg,N Ah AUf [BWe],N Api 79953758 [],N Ah AMg [],N 933985 7938872 [Bm,Blb],N 8555191 72719123 [Bgc,BWe],N 46750621 397380278 [BWe,BFc],N 173730148 1802450285 [BEe],N AYh AYh [],N 105788320 998377270 [],N Api 71958382 [],UHe,N Al 7928880 [Bj,BU],N Ao 13105581 [BU,Bgc],N Afb 17140466 [Bgc],N Alc 19633918 [],N Alc 13743742 [],N Afb 8678717 [],Uah,R,N Aob 2657854 [Bm],N Al 3800620 Zj,N Ao 5242232 [],N Al 3210868 Zj,N Ao 3538506 [BU],Uzb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d18 : ¬Viable cfg r18 :=
  close_chunk cfg r18 l18 [r17] (by decide +kernel)
    (closed_cons d17 (closed_nil _))
def r19 : St := ⟨AHc,[37,61,733,AHc],0,⟨291029055528155226702134378496000,145765760329933917943135520658777⟩⟩
def l19 : List Step := [
N 7917 74716 [BAb,BXe,⟨40903,3,0,[AHc]⟩,BHf],R,N 31231 107356 [⟨40903,3,0,[AHc]⟩],N 40903 132934 Zk,Uqh,N 40903 102257 [BHf],Urh,Urh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d19 : ¬Viable cfg r19 :=
  close_chunk cfg r19 l19 [r18] (by decide +kernel)
    (closed_cons d18 (closed_nil _))
def r20 : St := ⟨2557,[37,61,733,2557],0,⟨56908301824042867951140864000,28508852010548389975187858529⟩⟩
def l20 : List Step := [
N 3106 29312 [BTd,BYe,BAb],N 9969 75390 [],R,N Am 58360 [BPb,BXe],N As 88047 [BXe,BHf],N 31231 119068 [],Urh,N 31231 72221 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d20 : ¬Viable cfg r20 :=
  close_chunk cfg r20 l20 [r19] (by decide +kernel)
    (closed_cons d19 (closed_nil _))
def r21 : St := ⟨AM,[37,61,733,AM],0,⟨22247186014090253303808000,11149335944680637456076597⟩⟩
def l21 : List Step := [
N 1402 11917 [BUd,BVd,BTd,BAb],R,R,N 4513 12974 [BAb],N Am 23548 [BPb],N As 26618 [],N Am 18941 [BPb],N As 18428 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d21 : ¬Viable cfg r21 :=
  close_chunk cfg r21 l21 [r16,r20] (by decide +kernel)
    (closed_cons d16 (closed_cons d20 (closed_nil _)))
def r22 : St := ⟨733,[37,61,733],1,⟨17380614073508010393600,8717229041970787690443⟩⟩
def l22 : List Step := [
N 733 6917 [Bhe,Bud,BUd,BTd,BZe],N 7033 50110 [BAb,BXe],N 49795 516622 [Bl,Bz,BFe,BGe],N Aa 819193 [Bz,BFe,BGe,Bf],N Aq 1179499 [BFe,BGe,BF,Bf],N Anf 1430812 Zm,Ujh,N Ab 4947958 [Bh,BHe,Ba],N Ae 9895907 [BHe,Ba],N ASg 14129263 Zb,N Ac Aff [],Ulc,N ASg 6080948 Zb,Ux,Uq,UFd,N Ae AOg [BHe],N ASg 3577028 [],N AVe 1530364 Zm,N Au 2129647 Zf,N Ab 4456439 [Bh,Ba],N Ae ATg Zb,ULd,Ui,UFd,UXe,N Au 1507135 [Bf,BIe],N Ab Aqg [Bh,BIe],N Ae Aqi [BIe],N Avg 3335843 [],N Avg 2344106 [],N Avg Avg [],N Ab Arg [Bh,BIe],N Ae Aji [BIe],N Avg 1803158 [],N Avg 1532684 [],N Anf 894257 Zf,N Ab Akf Zo,Ukh,UTb,Uob,N AVe 968190 Zf,N Ab Asg Zo,N Al 1507142 Ze,Uoc,UDb,UYe,N Al 1179502 Ze,UK,UWe,N Aq ABf [BFe,BGe,BF,Bf],N Anf 536554 Zm,Ut,UXb,Uj,N AVe 530942 Zm,Ut,UTc,UUc,Ut,UUc,Upb,N Anf 380059 [],N AVe AVe [],N 31231 66365 [],R,N ANc 8779 [BZe,BAb],N At 10877 [BAb],N Am 15358 [],N Am 11262 [],N 4513 5077 [],N At 7358 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d22 : ¬Viable cfg r22 :=
  close_chunk cfg r22 l22 [r21] (by decide +kernel)
    (closed_cons d21 (closed_nil _))
def r23 : St := ⟨367,[37,61,367],1,⟨23679310726850150400,11892536210055644871⟩⟩
def l23 : List Step := [
N 367 3119 [Bie,Bje,Bhe,Bud,BUd],N 1239 10531 [Bud,BZe,BAb,⟨9739,2,1,[487]⟩],N 40138 416431 [BVe,⟨108631,3,0,[37,367]⟩,Bl,Bid],N 2083469 17709486 [],N 108631 536365 [Bl,Bf],N Aa 991224 Zf,UHd,Ush,N Ab Ab [],N Aa 589819 [Bid,Bf],N ANd 544212 Zf,UEb,UEb,N ANd ANd [],N At 13756 [BAb,Baf],N Am 22012 [Baf,BIf,BPb],N 11743 27155 [BIf,BPb],N 15583 33113 [BPb],N As 40952 [],N As 30714 [],N 15583 24348 [BPb],N As 27642 [],N As 23547 [],N 11743 14678 [],N Am 14846 [⟨9739,2,1,[487]⟩,Baf,⟨11839,6,1,[37]⟩],N 9739 12173 [Baf],N 11743 12476 [],N 11743 16146 [⟨11839,6,1,[37]⟩,BIf],N 11839 11839 [],N 15583 16556 [BPb],N As As [],N 11839 11839 [],N 9739 9739 [],R,N 739 4941 [BUd],N ANc 8779 [BAb],N Am 8702 [],N AM 4636 [BUd,BVd,BTd],N ANc 6340 [BVd],N 2557 8310 [BYe,BAb],N AHc 8308 [BAb],N Am 11262 [],N Am 9214 [],N 2557 5912 [BTd,BYe],Uth,N AHc 6071 [],Uth,N ANc 3902 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d23 : ¬Viable cfg r23 :=
  close_chunk cfg r23 l23 [r22] (by decide +kernel)
    (closed_cons d22 (closed_nil _))
def r24 : St := ⟨61,[23,37,61],1,⟨64345953062092800,32404730817590313⟩⟩
def l24 : List Step := [
N 178 1513 [BYc,Bke,Bie,Bhe,⟨919,3,1,[23]⟩,Bud,Ble],N 818 6544 [⟨1831,3,0,[229]⟩,BUd,BTd],N 1831 9841 [BUd,BTd,BAb],N 6130 43676 [BAb,⟨ACd,3,0,[ANc]⟩],N 24370 229991 Zk,N Aa 352252 [Btd,Bz],N Aue 374590 ZD,USe,UMd,N ACd 77059 [],N 4513 9589 [BAb],N Am 20477 [BPb],N As 21499 [],N Am 14846 [],N ANc 8779 [BAb],N Am 13822 [],Uth,R,N 487 2617 [Bhe,⟨919,3,1,[23]⟩,Bud,Ble],N 739 3325 [Ble],N 1471 5056 [],N 919 2813 [],N AM 3436 [Ble,BVd],N 1471 4504 [BVd],N 2557 5912 [BYe],N AHc 6071 [],N 2557 3675 [],N 1471 3125 [],N 739 1570 [Ble],N 1471 1562 [],N 919 1320 [],N AM 1678 [Ble],N 1471 1746 [],N 1471 1562 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d24 : ¬Viable cfg r24 :=
  close_chunk cfg r24 l24 [r23] (by decide +kernel)
    (closed_cons d23 (closed_nil _))
def r25 : St := ⟨Aab,[127,Aa,Ab,Aub,Aab],0,⟨23205612468287946688527735549650771981887340544000,11621382172699756645186356459357142252850599830897⟩⟩
def l25 : List Step := [
N Aab 11148549 [Bmb,Ba,Bnb],N Amb 20282291 [Ba,BQb,Bnb,Bd],N Ac AMf [BQb,Bnb,Bd,Bg],N 20512887 212821202 Zd,N 52778018 597051328 [Bme],N AVf 596434081 [],N APb 64987064 ZN,N Ah 104857393 [Bg,Bne],N Af Aai [Bne],N AWf 197718760 [],N AWf 120350550 [],N Af Ath [Bne],N AWf 81666444 [],N Ah AMg Zd,UQ,Uk,N Awc 36534980 [Bnb,Bd,Br],N APb 61433083 [Bd,Br],N Ah Asi ZP,N AA 114441363 [],UNd,N AA 58261057 [],N Ah Arj [Br],UZe,Uu,N APb 26400994 Zg,UYb,UH,N Ac Ahf [Bnb],N APb 16246766 [],N APb 11169651 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d25 : ¬Viable cfg r25 :=
  close_chunk cfg r25 l25 [] (by decide +kernel)
    (closed_nil _)
def r26 : St := ⟨Ap,[23,73,127,Aa,Ab,Aub,Ap],0,⟨28305595196577554983981418943230959510962044928000,14175458415981674649993174829908952543800838632177⟩⟩
def l26 : List Step := [
N Ap 12369910 [Bi,Ba,Bnb,Bu,Bq],N Ak 14768570 [Ba,Bnb,Bu],N Ac Ayf [Bnb,Bu,Bd],N APb 26400994 [Bu,Bd,Bo],N AG 34078690 [Bd,Bo,Bg],N Ah Aoi Zhb,N Az 46362094 Zv,N Af AAe Zh,Ujb,UFb,N Af Aek Zh,Uqb,UB,N Az 37388785 Zd,Uk,UP,N Ah Azh Zl,Uaf,UZb,N AG 26214377 [Bd,Bo],N Ah ALg Zl,UOd,Uac,Ubf,N APb 18785322 [Bu,Bd],N AG 20316142 Zg,UH,Us,Uuh,N Ac AAh [Bnb,Bu],N APb 18785322 [Bu,Bd],N AG 20316142 Zg,UH,UG,N AG 17039345 Zg,UI,N APb 13708208 [Bu,Bq],N AG 14417907 Zw,Ub,Ub,N AG Afk Zw,Ub,Ub
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d26 : ¬Viable cfg r26 :=
  close_chunk cfg r26 l26 [] (by decide +kernel)
    (closed_nil _)
def r27 : St := ⟨Aub,[23,73,127,Aa,Ab,Aub],1,⟨21595455319654506671128401903710143669862400,10815024742894300494608817625981581516557583⟩⟩
def l27 : List Step := [
N Aub 7679136 [Bh,Bgb,Bs,Bi,Ba],N Ae 14811093 [Bgb,Bs,Bi,Ba,Bnb,BL,Bq],N 31791787 329839789 [Br,Bvd,Bc,Bbf,Bme],N 705493344 5996693424 ZC,N Alb 8589910012 Zc,N Ai 22280142837 [],N Ai Asj [],N 421413600 4372166100 [BT,Be,Bcf,Bx],N Alb 5368693757 [Be,Bcf,Bx],N Ai Agj [Bcf,Bx,BJe],N ABh 8769193025 [],Uvh,N AUg AUg [],N ABh 4384596512 [],Uwh,N Ai AJg [Bcf,Bx],N ABh 5674183722 [],N AJ 7191134206 [],N ABh ABh [],N AJ AJ [],N Ad 696249141 [Bbf,Bme,BE],N Awi 1298067262 [Bme,BE],N AVf 1837661767 Zs,N AS 2415900631 ZC,UMe,UAb,UZ,Ucf,N AVf 693153122 Zs,N AS 771746034 [],N AS 704637683 [],N Awi 447016540 [Bme],N AVf 402996001 [],N AVf 274037281 [],N 5021874 70933970 [Bnb,Bu,Bq,Br,Bb,Bc],N 13153152 198119352 Zfb,N AA 266336264 Zh,N 50347095 663952314 [],N Ag Axi Za,UOe,UVc,N AG 138280840 [Bq,Br,Bb,Bc],N 48001996 633026322 [Bme,Bdb,⟨Agk,3,0,[73,Aub]⟩,Bwc],N AVf 644793602 [Bwc],Uxh,N Avb 607584254 [],N Agk Agk [],Uxh,N AA 178944677 Zh,N Ag 272695288 [],N Ag ACh Za,N Ad 230684956 [],UT,N Av 113802385 Zh,N Ag Ayi [],N AA 76987825 Zh,N Ag AVg [],UPd,UA,Ul,N Ak 20003000 [Ba,Bnb],N Ac 31719174 [Bnb,Bo],N APb 47217163 Zhb,N Az Azi Zv,N Af AAi Zh,UQd,Udf,N Af AAe Zh,Uef,Ucb,Uaf,N APb 24877859 Zl,Urb,N Ac Aff [Bnb,BL],N APb 23354725 [BL],N AN 24058877 [],N AN 18856958 [],N APb 17262188 [BL,Bq],N AN 15605758 Zw,Ub,Uff,N AN 13655038 Zw,Ub,Ubc,R,R,Uyh,N Ac AXd [Bnb],N APb 9138805 [],N Ac Aif [Bnb],N APb 8631094 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d27 : ¬Viable cfg r27 :=
  close_chunk cfg r27 l27 [r25,r26] (by decide +kernel)
    (closed_cons d25 (closed_cons d26 (closed_nil _)))
def r28 : St := ⟨Ae,[23,73,127,AAb,Aa,Ae],1,⟨22300470509217237999271036431856013043302400,11168097373932740692827966004835802296738733⟩⟩
def l28 : List Step := [
N Ae 7471082 [Bgb,BZc,Bs,Bi,Ba,BFb],N Aab 10141150 [Bmb,Ba],N Amb 18267494 [Ba,BQb],N Ac 33554168 [BQb,Bg],N 12518147 129875774 [Bg,Bdf],N Af Aik [Bdf],N Azg 185378342 [],N Azg Azg [],UP,N Awc 32505387 [],Umb,N Abd 12016501 [Bs,Bi,Ba,BL],N 3119697 38216288 [Ba,Bu,Bq,Br],N 12176787 149165640 [Bg,⟨106555963,2,0,[23,Abd]⟩],N Af 239073439 [⟨106555963,2,0,[23,Abd]⟩],N 106555963 246410664 [],N 106555963 133194953 [],N AG 56360911 [Bq,Br],N Av 75365818 [],N AA 49938049 [],N Av 43712174 [],Uu,N Ak 13459963 Zb,N Ac Aff [],N Ac Atj [BL],N AN 12354558 [],UGb,N Ap 12369910 [Bi,Ba,BFb,Bu,Bq],N Ak 14768570 [Ba,BFb,Bu],N Ac Aff [BFb,Bu],N ALb 26928562 [BJd,Bu,Bo],N Awe 35325637 [Bu,Bo,Bg],N AG 56360911 [Bo,Bg],N Az 68795365 Zd,N Af Ath [⟨74125927,3,0,[Awe]⟩],N 74125927 88024537 [],URd,N Az 40379888 Zd,USd,Uh,N AG 34078690 [Bo,Bg],N Az 37388785 [Bg,Bef],N Af Age [Bef],N ACi 39379402 [],N ACi 39379402 [],UP,UZb,N AG 24248298 Zl,Urb,N ALb 15925493 [BJd,Bu],N Awe 19689699 Zt,N AG 24248298 Zl,Urb,N AG 18350064 [],UTd,N Ac Ahg [BFb,Bu],N ALb 16794157 [BJd,Bu],N Awe 19689699 Zt,N AG 24248298 [],N AG 19005423 [],Uuh,N ALb 12450840 [BJd,Bu,Bq],N Awe 13319502 [Bu,Bq],N AG 14417907 Zw,Ub,Ub,N AG Afk Zw,Ub,Ub,N AG Ajk Zw,Ub,Ub,N Ak AWg [Ba,BFb],N Ac Avd [BFb],N ALb 8686633 [],N ALb 6949306 [],N Ac Aif [BFb],N ALb 7817969 [],Uzh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d28 : ¬Viable cfg r28 :=
  close_chunk cfg r28 l28 [] (by decide +kernel)
    (closed_nil _)
def r29 : St := ⟨Ab,[23,73,127,AAb,Aa,Ab],1,⟨Arl,10650758100707094968903420176597911921⟩⟩
def l29 : List Step := [
N Ab 4947958 [BGb,Beb,Blc,Bh,Bgb,BZc,Bs,Bi,Ba,BFb],N Axb 6999595 [Blc,Bh,BKb,Ba],N 1762257 18283416 [Ba,Bnb,Bq,Bd],N Ac 31719174 [Bnb,Bd],N APb 50771143 ZN,N Ah AUf Zd,UUd,UVd,N Ah AHe Zd,Uw,N APb 23354725 [Bq,Bd],N Av 21856087 Zg,UU,UU,Uff,UG,N 1670597 17332443 [Ba,Bq],N Ac Ahi [],Ucc,N Awb 11866856 [Bib,Ba],Uqk,N Ac 33554168 ZN,N Ah Aoi Zd,UBb,UP,N Av 16580479 [],Uxb,UWd,Unc,N Asb 6712312 [Blc,Bh,BZc,Ba,BFb],N 1170598 14339825 [Ba,Bnb],N Ac Aff [Bnb,Bd],N APb 24877859 Zg,UVb,UH,N APb 17262188 Zg,UI,N 1129435 13835578 [BZc,Ba,BFb],N 45450217 514155579 Za,N 140828814 1725152971 Zs,N AS AXk ZC,Uy,Ud,Ud,N Ac Ajj [BFb],N ALb 24901681 [BJd],N Awe 31850984 [],N ALb 15056830 [BJd],N Awe 17952373 [],N Abd 10930672 Zb,Umb,N Ac ATf [BFb],Uzh,N ALb 5791088 [],R,R,N Aab 5305634 [Bmb,Ba],N Amb 6984630 [Ba,BQb],N Ac Alg [BQb],N Awc 9939663 [],N Awc 7790546 [],Uyb,N Abd 6225416 [Bs,Bi,Ba],N Ap 9912312 ZO,N Ak 10842748 [Ba,Bu],N Ac Atj Zt,UTd,Udc,N Ac AOd Zt,Ugf,N Ak 5982206 Zb,UJ,UJ,N Ap 7045114 [Bi,Ba,BFb],N Ak AFh [Ba,BFb],N Ac ATf [BFb],N ALb 6949306 [],N ALb 5791088 [],N Ac 7339974 [BFb],Uzh,N ALb 6080642 [],N Ak 4486654 Zb,N Ac AWc [BFb],Uhf,N Ac ADd [BFb],Uhf,Uhf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d29 : ¬Viable cfg r29 :=
  close_chunk cfg r29 l29 [r27,r28] (by decide +kernel)
    (closed_cons d27 (closed_cons d28 (closed_nil _)))
def r30 : St := ⟨Axb,[23,AAb,Aa,Axb],0,⟨30085801908218969023278995981991936000,15067021721641653310956250628298933057⟩⟩
def l30 : List Step := [
N Axb 2410456 [Blc,BKb],N Aub 3300124 [BKb],N Awb 4542780 [Bib,Ba],N AJb 5377166 Zb,Ugb,Uc,N Awb 2874004 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d30 : ¬Viable cfg r30 :=
  close_chunk cfg r30 l30 [] (by decide +kernel)
    (closed_nil _)
def r31 : St := ⟨Asb,[73,127,AAb,Aa,Asb],0,⟨38214907051147295784503662677590016000,19138097150522594153983534164587686257⟩⟩
def l31 : List Step := [
N Asb 2708476 [Blc,BZc],N Aub 3680908 [],N Abd 2895542 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d31 : ¬Viable cfg r31 :=
  close_chunk cfg r31 l31 [] (by decide +kernel)
    (closed_nil _)
def r32 : St := ⟨Aub,[23,73,127,Aa,Aub],1,⟨41190062178906453459030917937679564800,20628062002098660646952561528288097009⟩⟩
def l32 : List Step := [
N Aub 3300124 [Bgb,Bs,Bi],N Aab 2887876 ZQ,N Amb 3089355 [],N Ap 4014076 Zi,N Ak 3364990 [],Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d32 : ¬Viable cfg r32 :=
  close_chunk cfg r32 l32 [] (by decide +kernel)
    (closed_nil _)
def r33 : St := ⟨Abd,[23,127,Aa,Abd],1,⟨46982414672815173476707140772665753600,23528886077905172956030595087573607111⟩⟩
def l33 : List Step := [
N Abd 2678376 [Bs],N Ap 3276797 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d33 : ¬Viable cfg r33 :=
  close_chunk cfg r33 l33 [] (by decide +kernel)
    (closed_nil _)
def r34 : St := ⟨Ap,[23,73,127,AAb,Aa,Ap],0,⟨Asl,26626925723889211081995399448108075377⟩⟩
def l34 : List Step := [
N Ap 3031037 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d34 : ¬Viable cfg r34 :=
  close_chunk cfg r34 l34 [] (by decide +kernel)
    (closed_nil _)
def r35 : St := ⟨Aa,[23,73,127,AAb,Aa],1,⟨Atl,20314747649106491232671075530383⟩⟩
def l35 : List Step := [
N 207990 2547877 [Bsc,BZb,Bf,BGb,Beb,Blc,Bgb,BZc,Bs],N 1779443 18461720 [Ba,BFb],N Ac 31719174 [BFb],N 9284691 78919873 [Bg,Bef],N Af 109051042 [Bef],N ACi 166783351 [],N ACi 106556029 [],N ALb 24901681 [BJd],N Awe 35325637 [Br],Uu,N Abb 4056454 [Bf,Blc,Bs,BG],N 1742100 21340725 [BG,Ba,Bad,BL,Bd],N 3531046 43255313 [Ba,BL,Bd,Br,Boe],N 22330545 294484062 [Bg,Boe,Bdf,BBb],N 66759453 880390286 [Bdf,BBb,BJf,Bpe],N 138413280 1695562680 [BBb,Bpe,BO],N 790973816 6723277436 [BO,Be,⟨AYk,5,0,[Azg]⟩],N 3003594507 25530553309 [⟨AYk,5,0,[Azg]⟩],N 11036424697 93809609924 [],N Ai Alk [⟨AYk,5,0,[Azg]⟩],N AYk 18570073963 [],N AYk 7737530818 [],N ADf 1677708347 [],N Aib 1811925016 [],N Aac 1268774532 [BO],N Aib 1342166678 [],N Akk 749076478 [],N ADf 754968756 [],N 49599602 561095497 [],N Azg 298217333 [BBb],UAh,UAh,N AN 55920634 Zg,N Ah Amk Za,N Ad AHd ZI,N Ahb Ahb [],N Ah AKg [Br,Boe],N AA 49938049 [Boe],Uif,N AXe 48232638 [],UZe,Uif,N Ac AMf [Bad,BL,Bd,Bg],N Acd 46205966 ZN,N Ah 63963010 Zd,Upc,ULe,N AN 42265595 ZN,N Ah AWh Zd,UYg,UY,N Ah Arj [Bg,Boe],N Af AKf [Boe],Uif,Uif,Uk,N Acd 23102983 Zg,Ujc,N AN Ank Zg,UWb,UWb,N Aub 6790640 [Bs,BG,Ba],N 1363103 14142193 [BG,Ba,Bnb,Bu],N AY 22995523 [Ba,Bnb,Bu],N 4892806 50762862 [Bnb,Bu,Bg],N 12303114 127644807 Zd,N Af Aik [],N AG 98959274 Zd,UBh,UVd,N APb 32493532 Zt,N AG 47185879 [Br],UZe,N AG 30146533 [],N Ac Aff [Bnb,Bu],N APb 27924128 Zt,N AG 38010847 Zd,Uk,N AG 26214377 [],N APb 17262188 Zt,N AG 19660783 [],UXd,N AY 8596457 [Ba,Bnb],N Ac Axe [Bnb,BL],N APb 11169651 [BL],UGb,UGb,N APb 8631094 [],UYd,N Ap 5898235 ZR,N AY 7306988 Zb,UM,UJ,N AY 4298228 Zb,Ui,R,R,R,R,N Aab 2081958 [],R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d35 : ¬Viable cfg r35 :=
  close_chunk cfg r35 l35 [r29,r30,r31,r32,r33,r34] (by decide +kernel)
    (closed_cons d29 (closed_cons d30 (closed_cons d31 (closed_cons d32 (closed_cons d33 (closed_cons d34 (closed_nil _)))))))
def r36 : St := ⟨Ab,[23,73,127,AAb,Ab],1,⟨162257587683200134954584165580800,81259455567647267274251513886351⟩⟩
def l36 : List Step := [
N Ab Atg [BGb,Beb,Blc,Bh,Bgb,BZc],UWc,Uqc,N Aub 1205814 [Bh,Bgb],N Ae AFe [Bgb],UHb,UHb,N Ae 1179644 [Bgb,BZc],UHb,N Abd Abd [],UHb,N Abd Abd []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d36 : ¬Viable cfg r36 :=
  close_chunk cfg r36 l36 [] (by decide +kernel)
    (closed_nil _)
def r37 : St := ⟨AAb,[23,73,127,AAb],1,⟨309481788031006116780441600,154990407100781189070588273⟩⟩
def l37 : List Step := [
N 80402 834170 [BHb,BJ,Bl,BI,Bsc,BZb,Bf,BGb],N 4343590 45064746 [BFb,BQc,Bwd,Bb],N 69563301 656503652 [Bxc,⟨482339071,8,0,[23,AT]⟩],N Anc 1121962616 [],N 482339071 482339071 [],N Agd 59053353 [],N AId 37682738 [],Udb,N 548707 5692834 [BGb,Blc,BZc,Bs,BFb],N 2108936 13180850 [],N 1193811 12385788 [Bs,Bnb,BL],N 13384484 138864021 [Bhc,Bb,BKd],N 30374514 258183369 [Bb,BRb],N 147182800 1389037675 [],N 83147510 784704625 [⟨Agk,3,0,[73,Aub]⟩],N Agk Agk [],UZd,N AIe 147857883 [],N APb 13708208 [BL],UGb,UGb,N Abd 8759016 [Bs],N 5098698 43338933 [Bu,Bhc],N AG 83886008 [Bhc],N AEb 107678596 [BRb],N Axc 164508963 [],N AEb 35892865 [],N Ap 9912312 [BFb],N ALb 9844850 [BJd],N Awe 9844849 [],Uhf,R,N 173957 1804803 [Bsc,Bf,Beb,Blc,Bs],N 665516 5656886 [Blc],N 1931322 16416237 [Bnb],N APb 21831591 [],N Ab 3276793 [Beb,Blc,Bh,Bs,BNb,Bi],N Asb 3768316 [Blc,Bh],N Aub 5902145 Ze,N 1188771 12333498 [Bnb],N APb 13708208 [],UCh,N Aub 4569403 [Bh,Bs,BNb,Bi],N Ae ATg [Bs,BNb,Bi],N Ap 11141111 [Bi,Bnb,Bu],N Ak 13459963 [Bnb,Bu],N APb 14723631 Zt,Uuh,Ujf,N APb 11677362 Zt,Ukf,Udc,UDh,UXc,UXc,UEh,N Ak 5795262 [],N AIb 3737573 Zi,Ua,Ulf,N Ae 4194292 [Bs,BNb,Bi],UEh,N Ak 5608318 [],N AIb 3737573 Zi,Ua,Ulf,N Ap 4014076 Zi,N Ak 3364990 [],UFh,Ua,N Asb 1707518 [Blc],N Aub 2348165 [],N Aub 2157773 [Bs],N Ap 2539518 [],UGh,N AZb 1059835 [Bf,Blc],N Ab AAg [Blc,Bh,BZc],N Aub 1903918 Ze,Umc,N Ae 1835002 [BZc],N Abd 1520159 [],N Abd 1375382 [],N Aub Aub [],N Abb 779054 Zf,N Ab Akf [Blc,Bh],N Aub 1332742 [Bh,Bs],N Ae 1441787 [Bs],Umf,N Ap Ap [],UV,R,UWc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d37 : ¬Viable cfg r37 :=
  close_chunk cfg r37 l37 [r35,r36] (by decide +kernel)
    (closed_cons d35 (closed_cons d36 (closed_nil _)))
def r38 : St := ⟨Al,[23,Aj,AAc,Al],1,⟨24848278641817149006269549391328051200,12444042465440801271012826929374821779⟩⟩
def l38 : List Step := [
N Al 5176706 [Bs,Bk,Bj,BN],N Ap 8765432 ZS,N An 14471608 [Bj,Bu],N 4195089 43524048 [Bu,Bn],N AG 74710975 Zq,N Ax 129990584 [],N Ax 58901983 [],UTd,N Ao 14022971 Zt,UXd,N An 6981916 Zj,N Ao Aei [],N Ao 6814902 [BN],N AU 5712478 [],UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d38 : ¬Viable cfg r38 :=
  close_chunk cfg r38 l38 [] (by decide +kernel)
    (closed_nil _)
def r39 : St := ⟨Ap,[23,Aj,Am,AAc,Ap],0,⟨31064140311586815507776850905530368000,15556955092875559376049205634660824083⟩⟩
def l39 : List Step := [
N Ap 4751356 Zu,N An 6220252 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d39 : ¬Viable cfg r39 :=
  close_chunk cfg r39 l39 [] (by decide +kernel)
    (closed_nil _)
def r40 : St := ⟨An,[23,Am,AAc,An],1,⟨48137283053150350437246393571187097600,24107209981700751477144734845666007571⟩⟩
def l40 : List Step := [
N An 4316093 [BSb],N Acc 3440218 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d40 : ¬Viable cfg r40 :=
  close_chunk cfg r40 l40 [] (by decide +kernel)
    (closed_nil _)
def r41 : St := ⟨Acc,[23,Aj,AAc,Acc],0,⟨62120696604542872515673873478320128000,31110123967137802470392752240500476883⟩⟩
def l41 : List Step := [
N Acc 2784938 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d41 : ¬Viable cfg r41 :=
  close_chunk cfg r41 l41 [] (by decide +kernel)
    (closed_nil _)
def r42 : St := ⟨AAc,[23,Aj,Am,AAc],1,⟨23700058221120312124463539814400,11869023866195240456611375614957⟩⟩
def l42 : List Step := [
N 341956 3547793 [Bf,Bac,Beb,Bm,Bs,Bk,BSb],N 983289 12045290 [Bm,Bh,Bs,Bk,BSb,BN],N 15822192 193821852 [Bd,Byb,BKe,BBb],N 277962712 3405043222 [⟨379735039,10,1,[AAc]⟩,BK,⟨AXg,13,0,[AAc]⟩,⟨934307839,11,1,[23,Aj]⟩,Bff,Be],N 1037140303 10760330643 [Be,⟨3037880311,3,0,[379735039]⟩,BZ],N Ai 24293408756 [⟨3037880311,3,0,[379735039]⟩,BZ],N 5904877563 72334750146 ZJ,N 18895777595 231473275538 [],N Arb 32745096700 [],N 3037880311 16328606671 ZJ,N Arb 19861779965 [],N Arb 11272902142 [],N 597232540 7316098615 [⟨AXg,13,0,[AAc]⟩,Bff,Be,BLe,Bsb],N 35081296799 429745885787 [BHd,⟨Aml,4,0,[23,AV]⟩,⟨Anl,31,1,[23]⟩],N AZd 618399203323 [⟨Aml,4,0,[23,AV]⟩,⟨Anl,31,1,[23]⟩],N Aml 657752718091 [],N Anl 617401548797 [],N Aml 442488192170 [],N Anl 401311006718 [],N AGh 11407103351 [Be,Bsb],N 2157131232 26424857592 [Bsb],N 4480753246 54889227263 [⟨27948498943,14,0,[23,AAc]⟩],N 27948498943 54150216702 [],N AXb 15078916063 [],N Ai 12482248697 [BLe,Bsb,BZ,⟨Avj,2,1,[AV]⟩],N ABg 11092569256 [Bsb],N AXb 14298972128 [],N AXb 15078916063 ZJ,N Arb 16640950782 [],N Arb 12346511870 [⟨Avj,2,1,[AV]⟩],N Avj Avj [],N Avj Avj [],N ABg 5305141818 [Bsb],N AXb 5979570162 [],N AXb 8839364588 ZJ,UHh,N AXg 6303601653 [⟨934307839,11,1,[23,Aj]⟩,Bff,Be,BLe,BWd],N 1134546643 9643646465 [Be,BWd,BZ],N 2405302951 24955018116 [BWd,BZ],N Aqf 50428813218 ZJ,N 10685719496 110864339771 [],N Arb 34355511292 [],N Aqf 12151521257 ZJ,N Arb 13956926462 [],UIh,N AGh 8387575993 [Be,BWd],N Ai 16240345080 [BWd],N Aqf 23999254483 [],N Aqf 10328793068 [],N Ai AYg [BLe,BWd,BZ],N ABg 8198855537 [BWd],N Aqf 10328793068 [],N Aqf 11240157162 ZJ,N Arb 11809707006 [],UIh,N ABg 4340570578 [],N Aqf 6683336691 [],N 934307839 3211683196 Zc,Usb,N AGh 3606657676 Zc,Uzd,N Ai AVh [BLe],N ABg ABg [],N ATb 229867516 [],N AEf 135659260 [],Uae,N 15793552 193471012 [BCb,Byb,BW,BRc],N AVb 262111993 [],N ATb 218562556 [],N Adb 209714597 ZW,N Add 209714596 [],Unf,N 3936173 48218119 [Bu,Bd],N AG 79298491 Zg,UJh,UKh,N An Aok [BSb,Bn,Bd],N 6986460 72484522 ZX,N Ax 129990584 Zg,N 45482836 514524582 [],UJh,N Ax 25388785 Zg,UYb,UU,N Acc 16381993 [],N AU 12694397 [BVb],N Ayc 13329115 [],N Amc 3307482 [Bm],N 1143439 7146493 Zj,N 2514724 15717025 [],N Asb 4651514 [Bm,Bk],N 1100023 9350195 ZS,N 2399645 20396982 Zq,N Ax 21326579 [],N 2313875 19667937 [],N An 6220252 [],R,R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d42 : ¬Viable cfg r42 :=
  close_chunk cfg r42 l42 [r38,r39,r40,r41] (by decide +kernel)
    (closed_cons d38 (closed_cons d39 (closed_cons d40 (closed_cons d41 (closed_nil _)))))
def r43 : St := ⟨An,[23,73,127,AT,Ab,Al,An],0,⟨29226160375036777117583739135762610532495917056000,14636473509217554262477016413271429463621023621883⟩⟩
def l43 : List Step := [
N An 17264375 [Bj,Bi,BQc,Bn,Bd],N 2703783 38190934 [Bi,BQc,Bn,Bd,Bwd],N 28147395 371193771 [Bb,Bxc],N 106392015 1502787211 [Bxc],N 290810591 3562429739 Zc,Usb,N Anc 419425277 [],N Agd 43355627 ZX,N Ax 55855328 Zg,N Ah AUf [],N Ah AKg [],N Ax 46715365 [Bd,Bwd,Bb],N Ah AWh [Bwd,Bb],N AId 56524108 Zh,N Ag AZg [⟨60292381,1,0,[AId]⟩],N 60292381 64060654 [],UIb,N AId 43335149 Zh,Uqb,Ucb,N Ah AMg [Bwd,Bb],N AId 41451012 Zh,Uqb,Ucb,N AId 33914464 [],N Ak 23928824 [BQc,Bn,Bd,Bo],N Agd 23920346 ZX,N Ax AGi [Bd,Bo],N Ah Aah Zl,ULh,Urc,N Ah Arh Zl,UZb,N Ax AGi [Bd,Bo],N Ah Azh Zl,Uaf,UZb,N Ah Arh Zl,UZb,Urb,UMh,N Ax AHh Zg,UI,UI
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d43 : ¬Viable cfg r43 :=
  close_chunk cfg r43 l43 [] (by decide +kernel)
    (closed_nil _)
def r44 : St := ⟨Al,[23,73,127,Aj,AT,Ab,Al],0,⟨14389297827701967559309488404218893041664000,7206170001825389585105736347822552309568261⟩⟩
def l44 : List Step := [
N Al 10877637 [Bh,Bk,Bj,Bi],N 2594608 36648838 [Bi,BQc,BC,Bwd],N 19573371 239773794 [Bo,BQ,Bb,Bxc],N 107535971 1518945590 [Bxc,BK,Bwc],N 299519878 3669118505 [BK,Bwc,BT,Be],N 706483408 8654421748 [BT,Be,Bsb,Bic,BZ],N Alb 13421734393 [Be,Bsb,Bic,BZ],N Ai 30333206513 [Bsb,Bic,BZ],N AXb 58755776384 [Bic,BZ,BKf],N 17400741434 245785472755 [BKf,BHd],N Apk 406562583861 [],N AZd 292021846013 [],N Arb 113265826290 [],N Apk 53881788222 [],N AIc 50666573512 [BZ,BKf],N Arb 81057534454 [],N Apk 41635927262 [],N Arb 38649950203 [],N AXb 18718654423 [Bic,BZ],N AIc 24158895979 ZJ,N Arb 29524267516 [],N Arb 21472194557 [],N AIc 16441470874 ZJ,N Arb 19861779965 [],N Arb 13956926462 [],N Ai AZk [Bsb,Bic,BZ],N AXb 20538523603 [Bic,BZ],N AIc 28856459086 ZJ,N Arb 34892316155 [],N Arb 24693023740 [],N AIc 18454712206 ZJ,N Arb 23082609148 [],N Arb 17177755646 [],N AXb 10399252457 [Bic,BZ],N AIc 12414988211 ZJ,N Arb 13420121598 [],N Arb 10736097278 [],N AIc 9730666436 ZJ,N Arb 10199292414 [],UHh,N AOc 6353303796 [Be,Bic],N Ai Asj [Bic,BZ],N AIc 11408367545 ZJ,N Arb 12346511870 [],N Arb 10199292414 [],N AIc 6039723994 [],N Alb 4160737662 Zc,N Ai AWj [Bic],N AIc 6039723994 [],Usb,N AV 1884864508 [Bwc],N AOc 2105010293 [],N AOc 1530916577 [],N 41472927 469162486 [BX,Bxc],N 94133035 1064879957 [Bxc],N 214466827 2225093329 ZC,Uy,US,Ulb,N Anc 608166652 [],N 40061285 528308195 [Bxc,BK],N Anc 671080444 [BK],UNh,N AV AV [],N Anc 262140798 [],N Agd 41113094 ZK,N AD 43327570 [BP],N Aeb 46350423 [],N AD 37281863 [Bwd,BP],N AId 32030327 [],N Aeb 40304716 Zh,UB,N AId 32030327 [],R,N Ao 16775144 [Bi,BQc,BC],N Ak 23928824 [BQc,Bd,Bo],N Agd 22425324 Zg,Uof,Uac,Uof,Uac,Urb,UMh,UC,N Ak 11964412 [BQc],N Agd Agd []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d44 : ¬Viable cfg r44 :=
  close_chunk cfg r44 l44 [r43] (by decide +kernel)
    (closed_cons d43 (closed_nil _))
def r45 : St := ⟨Ab,[23,73,127,Aj,Am,AT,Ab],0,⟨13724379108646272928470928843603968000,6873184816996366611860910802188906363⟩⟩
def l45 : List Step := [
N Ab 6422515 [Bfb,Bm,Bh,Bk,Bi],N 1303808 18416288 [Bk,Bi,Bcb,BC,Bd],N 3641123 51430862 [Bcb,Bn,Bd,Bb],N 11918526 179522797 [Bn,Bd,Bb],N 44722586 673633951 [Bdb],N Avb 702519293 [],N 41155272 619901284 [Bdb],N Avb 607584254 [],N Ag Axj [],N Ax 66010843 [Bd,Bb],N Ah Asi Zh,UJb,Ube,N Ah Ani Zh,UYc,Ujb,N Ak 28228534 [Bcb,Bd,Bo],N Ajb 54394122 [BWb,Bd,Bo,BQ,Bb],N ADc 83884904 [Bd,Bo,BQ,Bb],N Ah 142606055 [Bo,BQ,Bb],N Az 293128081 ZY,N 55006773 622264119 ZA,N 213186563 2211810590 Zc,Ulb,N 52550764 693013200 [BK],UNh,N AQ 183021506 ZA,N Aqb 227039334 [],UZc,N Az 118148563 ZY,N AQ 134370220 ZA,N Aqb 171437864 [],N Ag 155484155 [],N AQ 85718933 ZA,N Aqb 88035660 [],Utb,N Ah Ani [Bo,BQ,Bb],N Az 86741983 ZY,N AQ 92669117 ZA,N Aqb 97302571 [],Upf,N AQ 64868382 [],Uad,N Az 64308711 ZY,UOh,N Ag Aqk [],N AQ 44017830 [],Ujb,N Ah Aah Zl,ULh,UOd,N Ajb 25886359 [BWb,BC,Bd],N ADc 30146137 [BC,Bd],N AD 28213302 Zg,N Ah Ayj [BP],N Aeb 34259008 [],N Ah Ayj [],N AD 22167594 Zg,Ujc,UVb,UC,UG,R,N Ae Adk [Bk,Bi],N An 17264375 [Bi,BQc,Bn],N Ak 23928824 [BQc,Bn,Bo],N Agd 23920346 Zq,N Ax AGi Zl,Urc,N Ax AGi Zl,UZb,Urb,UMh,Ubd,N Ak 11964412 [BQc],N Agd Agd [],N An 8124412 Zi,N Ak 8599420 [],Uqf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d45 : ¬Viable cfg r45 :=
  close_chunk cfg r45 l45 [r44] (by decide +kernel)
    (closed_cons d44 (closed_nil _))
def r46 : St := ⟨AX,[23,73,127,Aj,Am,AX],0,⟨17155264468402008545340118712451072000,8591379421964278830964070738212662099⟩⟩
def l46 : List Step := [
N AX 4669375 [Bm,Bk,Bi],N Al 7011488 [Bk,Bj,Bi,Bcb],N An AJi [Bj,Bi,Bcb],N Ao 16775144 [Bi,Bcb,Bn],N Ak 25424375 [Bcb,Bn,Bo],N Ajb 44563859 [BWb,Bn,Bo,Bb],N ADc 79297448 [Bn,Bo,Bb],N Ax 153348266 [Bo,Bb],N 36311830 376735236 Zh,N 708632077 7352057798 Zc,N Ai Alk [],Urf,N Az 118148563 Zh,Usf,Utb,N Ax AAj [Bo,Bb],N Az 82255328 Zh,Upf,UQd,N Az Azi Zh,UIb,Ucb,N Ax ABj Zl,UOd,Uac,N Ajb 23592631 [BWb,Bn],N ADc 26214032 Zq,N Ax 29450991 [],Usc,N Ax Ax [],N Ak Ask ZL,UPh,N ADc 15728419 [],UQh,N ADc 12451665 [],N Ao Aei [Bi,Bcb],N Ak Ask ZL,N Ajb 14090043 [BWb],N ADc 15728419 [],UQh,N ADc 11796314 [],N Ak AWg ZL,N Ajb 8191885 [],N Ajb 7536534 [],N An AJh [Bi,Bcb],N Ak 5421374 ZL,URh,URh,USh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d46 : ¬Viable cfg r46 :=
  close_chunk cfg r46 l46 [] (by decide +kernel)
    (closed_nil _)
def r47 : St := ⟨AT,[23,73,127,Aj,Am,AT],0,⟨26177175729076906067792756736000,13109584668314046718421228834949⟩⟩
def l47 : List Step := [
N 238081 2916492 [Bz,BZb,Bf,Bfb,Bm,Bk],N 2596980 31813005 [Bi,BQc,BC,Bwd],N 19709171 204482648 [Bo,BQ,Bb,Bxc],N 111766870 1264362716 [Bxc,BK],N 334822421 3473782617 [BK,Be,Bxd],N 940342203 9756050355 [Be,Bxd,Bsb,Bic],N Ai 20266876918 [Bxd,Bsb,Bic],N 5277630656 54755418056 [Bic],N 311315424531 3229897529508 [⟨1064883451903,11,0,[AV]⟩],N 1064883451903 4791975533563 [],N AXb 35357458355 [Bic],N 5844102539 71590256102 [],N AIc 31205240639 [],N Ame 13164262858 [Bsb,Bic],N AXb 20538523603 [Bic],N AIc 35902803746 [],N AIc 17448091540 [],N AXb 12739084259 [Bic],N AIc 16441470874 [],N AIc 11408367545 [],N Ai Are [Bxd],N Ame 4745257542 [],N Ame 2908383654 [],N AV 1689878524 [],N 42087371 357742653 [BX,Bxc],N 97359187 918827326 [Bxc],N 231980509 2189316053 Zc,Ud,N Anc 482339068 [],N 40634324 459675790 [Bxc],N Anc 576709756 [BK],UTh,N Anc 220198270 [],N Agd 34385497 ZK,N AD 34259009 [BP],N Aeb 34259008 [],N AD 31236156 [Bwd],N AId AId [],N AId AId [],N 533703 5537168 [Bfb,Bm,Bk,BG],N 2875233 29830542 [BG,Bcb,BC],N 17549907 182080284 [],N 6366981 66057427 [BWb,BC],N 16209684 168175471 [],N AD 86655142 [BP],N Aeb 128975092 [],N AD 27205684 [],N 1087067 11278319 [Bk,Bj,BG],N 2338841 24265475 [BG,Bn],N 7312899 75871326 Zq,N Ax 138114995 [],N Ax AGi [],N 2257288 23419363 [BG,BC],N 6570651 68170503 ZK,N AD 93708467 [BP],N Aeb 145096978 [],Utf,N AY 16978003 ZK,UC,N An 7362748 [BG],N AY 9241191 [],N AY 6232431 [],R,R,N Al 3800620 [Bk,Bj,Bi],N An 4696925 [Bj,Bi],N Ao 5635399 Zi,N Ak 5047486 [],UKb,N Ao 4455897 Zi,Ulf,Uub,N An 3173598 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d47 : ¬Viable cfg r47 :=
  close_chunk cfg r47 l47 [r45,r46] (by decide +kernel)
    (closed_cons d45 (closed_cons d46 (closed_nil _)))
def r48 : St := ⟨AEb,[73,Aj,Aq,Ab,AEb],1,⟨98990687687676663805216931833378601976070353715200,49574537790043299165254311481816434743237741341733⟩⟩
def l48 : List Step := [
N 35510450 468294059 [BQ,Bb,BRb,BBb,Bkd],N 845294258 8769927926 [Be,Bqe],N Ai 17179869176 [Bqe],N AZe 17707146977 [],UUh,N 491966293 6026587089 [BK,BLf,Be],N 9137057908 111928959373 [⟨Avj,2,1,[AV]⟩,⟨Aal,32,1,[]⟩],N 75280448565 781034653861 [BMf,⟨Aol,1,0,[Aq,Ab]⟩,⟨AEj,21,0,[Aq]⟩],N ADj 1225143142393 [⟨Aol,1,0,[Aq,Ab]⟩,⟨AEj,21,0,[Aq]⟩],N Aol 1838011089330 [],N AEj 1580348997628 [],N Aol 841706012870 [],N AEj 858885324798 [],N Aal 202668769270 [BMf],N ADj ADj [],N 1376924236 14285588948 Zc,N 3837370933 47007793929 [⟨24494734687,5,0,[765460459]⟩],N 24494734687 56644073963 [],N Ai AYg [Bqe],N AZe 8135716178 [],N 137642352 1944198222 [BBb,Bkd,BK,Bbc,BMe],N 766442228 7951838115 [Be,Bxd],N Ai 14361296888 [Bxd],N Ame 25410088773 [],N Ame 9337442260 [],N AKd 2224619513 [BK,Be],N AV 3704733688 Zc,N Ai Anh [Bsb],N AXb 5719588851 [],Un,N AV ALh [Bbc,BMe,Be],N Asc 2219831156 Zc,Un,N Arf 2009080813 [],N Ai Ale [Bxd],N Ame Ame [],N Asc 1760555744 [],Uuf,N Aac 482344036 [],N AKd AKd []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d48 : ¬Viable cfg r48 :=
  close_chunk cfg r48 l48 [] (by decide +kernel)
    (closed_nil _)
def r49 : St := ⟨Ab,[73,127,Aj,AL,Aq,Ab],1,⟨4136923125464315673301477916212931749478400,2071771246156564143586737793969797482869029⟩⟩
def l49 : List Step := [
N 14295565 215326947 [BC,Bd,BDb,Bhc,BQ,Bb,BKd,Bub,BBb],N 126194414 1782496097 [BBb,Bkd,Bgf,Bbc,BMe],N 509215509 5283110905 [Be,Bxd,⟨3521080831,9,0,[73,AL]⟩],N Ai Aoj [Bxd,⟨3521080831,9,0,[73,AL]⟩],N Ame 9337442260 [⟨AFj,9,0,[AD]⟩],N AFj 9802107294 [],N 3521080831 8802702077 [⟨AFj,9,0,[AD]⟩],N AFj AFj [],N Ame 5204476013 [],N 3521080831 4401351038 [],N AKd 2224619513 Zc,Ud,N AKi 2170529275 [Bbc,Be],N Asc 1837101646 [],Ucd,N Asc 1530918038 [],Uuf,N 96646395 1546342320 [Bdb,Bkd,Bgf,BK,BJf,BMe,Bre],N Avb 2031609848 [Bgf,BK],N AKi 2170529275 [BK,Be],N AV 3477250040 Zc,N Ai Are [Bsb],N AXb 4939644916 [],Uz,Uvf,US,N AKd 1889730554 [BK,Bre],N AV ALh [Bre,Be],N AJe 2201429174 Zc,UD,Uz,N AJe AJe [],N AKi 1658043196 [BK],Uvf,UD,N AV 1884864508 [BJf,BMe,Bre],N Akk 2039152636 [],Uuf,N AJe 1627143302 [],N Akk 1539768317 [],Uuf,N AJe AJe [],N 44919518 592376143 [BKd,Bub,Bdb,BK],N 244750113 2539282422 [BK,Be],N AV 4907147254 [Be,Bsb,Bx],N Ai Abl [Bsb,Bx],N AXb 8319401966 Zp,Uce,N AJ 8256487422 [],N AXb 4939644916 Zp,Uwf,Ude,Uab,N 115380521 1088903666 [],N Avb 550623230 [BK],Uxf,UTh,R,N AQ 296541176 [BX,BBb],N Aqb 430911390 [BBb],N Aac 450886816 [],N Aac 272629238 [],N Ag 361201654 [BBb],N Aac 325057938 [],N AIe 247575991 [BBb],N Aac 209714798 [],N AMb 183890282 [BBb],Uae,N Aac 178257578 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d49 : ¬Viable cfg r49 :=
  close_chunk cfg r49 l49 [r48] (by decide +kernel)
    (closed_cons d48 (closed_nil _))
def r50 : St := ⟨Aq,[73,127,Aj,AL,Aq],1,⟨7890554667404776903727489311624396800,3951597590931234502451401224844021467⟩⟩
def l50 : List Step := [
N 505739 6195302 [BF,Bf,BGb,Bs,Bk,BN],N 14344810 175723922 [BC,Bhc,BQ,Bb,BKd,Bub],N 130138118 1594191945 [Bkd,Bgf],N AKd 2057175034 [],N AKi 1748481916 [],N 35815866 371589609 [BQ,Bb,BRb],N 1060577318 9014907203 [Be,Bqe],N Ai 22280142837 [Bqe,⟨Aal,32,1,[]⟩],N AZe 23450005456 [],N Aal Aal [],UUh,N 557873117 5787933588 [BLf,Be],N 2057109124 17485427554 Zc,N 48881123704 507141658429 [BMf,Bhf],N ADj 673828728316 [Bhf],N AGj 893239033852 [],N AGj 635573927933 [],N Ai AYg [Bqe],UUh,N 142347368 1743755258 [Bkd,BK],N AKd 2224619513 [BK,Be],N AV 3249766393 Zc,N Ai Are [Bsb],N AXb 5199626228 [],Ud,Uvf,Ud,N AQ 247889888 ZA,N Aqb 366043008 [],Uee,N AIe 199436215 [],N AMb 147112226 [],R,N 1589796 13513266 Zu,N 7317015 62194627 Zq,N Ax 108664003 [],N Ap 9912312 Zu,N An 17264375 [Bu,Bn],N AG 19005423 Zq,UVh,Ubd,N An 8124412 [],UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d50 : ¬Viable cfg r50 :=
  close_chunk cfg r50 l50 [r49] (by decide +kernel)
    (closed_cons d49 (closed_nil _))
def r51 : St := ⟨Ae,[73,127,Aj,Am,AL,Ae],1,⟨16549681164390105538153247102441165212876800,8288104623217365672303628649069640175362447⟩⟩
def l51 : List Step := [
N Ae Amg [Bs,Bk,BSb,BN],N Ap 6471674 Zu,N An 9139963 [],N An AJh [BSb],N Acc 6061337 [],N Acc 4750778 [],UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d51 : ¬Viable cfg r51 :=
  close_chunk cfg r51 l51 [] (by decide +kernel)
    (closed_nil _)
def r52 : St := ⟨Ap,[73,127,Aj,Am,AL,Ab,Ap],0,⟨20687140913077569280726228231971881877504000,10360152515503300501382488238091110205022341⟩⟩
def l52 : List Step := [
N Ap 4505596 Zu,N An 5458588 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d52 : ¬Viable cfg r52 :=
  close_chunk cfg r52 l52 [] (by decide +kernel)
    (closed_nil _)
def r53 : St := ⟨An,[73,127,Am,AL,Ab,An],1,⟨32056987500851061459625370076653302893772800,16054193808662497574430122709636137273322117⟩⟩
def l53 : List Step := [
N An 4316093 [BSb],N Acc 3767858 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d53 : ¬Viable cfg r53 :=
  close_chunk cfg r53 l53 [] (by decide +kernel)
    (closed_nil _)
def r54 : St := ⟨Acc,[73,127,Aj,AL,Ab,Acc],0,⟨41369231254643156733014779162129317494784000,20717783599141765326422494972711262055007941⟩⟩
def l54 : List Step := [
N Acc 3276398 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d54 : ¬Viable cfg r54 :=
  close_chunk cfg r54 l54 [] (by decide +kernel)
    (closed_nil _)
def r55 : St := ⟨Ab,[73,127,Aj,Am,AL,Ab],1,⟨15783035974943213867741568170144563200,7904175124876728346337001476358479739⟩⟩
def l55 : List Step := [
N Ab 3735544 [BGb,Bm,Bh,Bs,Bk,BSb],N Axb 3986524 [Bm,Bh,BKb,Bk],N Al 6552793 [Bh,BKb,Bk,Bj],N 1588907 16484909 ZS,N 7298217 75719001 Zq,N Ax 138114995 [],N 6558795 68047497 [],N Awb 11217887 [Bk,Bj,Bib],N 2400671 24906961 [Bib,Bn,Bd],N 12582305 130541414 ZX,N 55760717 630793110 [],N 50322240 569270340 [],N Ax ABj Zg,N Ah Afg [],UVb,N 2314828 24016340 [Bib,Bd],N 10534748 109298010 Zg,N 28313220 293749657 [],UMc,N AJb 18541956 Zg,Us,N An AJi Zj,N Ao 16775144 Zq,N Ax AHh Zg,UI,N Ao 9436018 [],N Ae ATg [BKb,Bk],N Awb 11217887 [Bk,Bib],N 2400011 24900113 [Bib,Bn],N 12564186 130353429 Zq,N 55406625 626787445 [],N Ax ABj [],N AJb 18541956 [],N An AJi [],N Awb 5377169 [Bk,Bib],N An 7362748 [Bib],N AJb 10198075 [],N AJb 6860523 [],N An 5077757 [],N Al 5176706 [Bh,Bs,Bk,Bj,BN],N Ae 7471082 [Bs,Bk,Bj,BN],N Ap 12369910 [Bk,Bj,Bu],N An 21072693 [Bj,Bu,Bn],N 4073728 57541408 [Bu,Bn,Bhc,Bb,BKd],N AG 98959274 [Bn,Bhc,Bb,BKd],N Ax 168581538 [Bhc,Bb,BKd],N AEb 270692027 [Bb,BRb],N 48435961 638749235 [],N Axc 496517962 [],Urf,N AIe 178804882 [],N AEb 118147348 [Bb,BRb],N Ag ALi [BRb],N Axc 215357188 [],N Axc 146562530 [],UJb,N AIe 89402441 [],N Ax 80228563 [Bhc,Bb,BKd],N AEb 86741091 [Bb,BRb],N Ag AHi [BRb],N Axc 128616098 [],N Axc 101696449 [],Uec,N AIe 68771108 [],N AEb 59821442 [Bb,BRb],N Ag 66977790 [BRb],N Axc 74776801 [],N Axc 62812513 [],Uvb,N AIe AIe [],N AG 24248298 [Bn,Bhc],N Ax AHj [Bhc],Uyf,Uyf,UVh,N Ao 19789427 [Bu,BC],N AG 22282220 ZK,Utf,Uzf,Ukf,N An AJi Zj,N Ao 14022971 [BL],N AN 12354558 [],N Ao 9436018 [BN],N AU 9203438 [],N AU 6347198 [],N Ap 6471674 ZS,N An 9139963 Zj,N Ao 12188190 Zt,Ugf,N Ao 8387572 [],N An AJh Zj,N Ao 7208069 [],N Ao 6028567 [BN],UW,UW,R,R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d55 : ¬Viable cfg r55 :=
  close_chunk cfg r55 l55 [r51,r52,r53,r54] (by decide +kernel)
    (closed_cons d51 (closed_cons d52 (closed_cons d53 (closed_cons d54 (closed_nil _)))))
def r56 : St := ⟨AL,[73,127,Aj,Am,AL],1,⟨30103752088438441977961670246400,15076046373220637449215794929797⟩⟩
def l56 : List Step := [
N 172637 2114803 [Bz,Bf,BGb,Bm,Bs,Bk],R,R,N Axb 1854197 [Bm,BKb],N Al 2424533 [BKb,Bk,Bj],N Awb 2874004 ZS,N An 3300542 [Bj,Bib],N Ao 4455897 [Bib],N AJb 5191747 [],N AJb 3522971 [],N Ao 3276394 [Bib],N AJb 3522971 [],N An 2411934 Zj,Utc,Ufe,N Awb 1946905 [],N Al 2621117 [Bs,Bk,Bj],N Ap 3031037 ZS,N An 3300542 Zj,UQe,N Ao 3276394 [],N An 2665822 Zj,Uuc,Utc,N Ap 2375678 Zu,UAf,Udd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d56 : ¬Viable cfg r56 :=
  close_chunk cfg r56 l56 [r50,r55] (by decide +kernel)
    (closed_cons d50 (closed_cons d55 (closed_nil _)))
def r57 : St := ⟨Ak,[73,Am,AP,Aa,Ak],1,⟨15903271143000331270986023436464724482457600,7964362696799031171410868078260408016157989⟩⟩
def l57 : List Step := [
N Ak 21311608 [Ba,BR],N Ac AMf [BR,Bo,Bg,Bb],N Akb 46715020 [Bo,Bg,Bb,BCb],N Az Azi [Bg,Bb,BCb],N Af AAi [Bb,BCb],N Ag ADh [BCb],N AVb 62906878 [],N AVb 52422398 [],N Ag AEh [BCb],N AVb 49801278 [],N AVb 47180158 [],N Af AAe [Bb,BCb],N Ag Ahk [BCb],Uvc,Uvc,N Ag Aof [BCb],Uvc,Uvc,N Az 41875440 [Bg,Bb,Byd],N Af Aog [Bb,Byd,BCb],N Ag Aof [Byd,BCb],UBf,Uvc,UBf,Uvc,N Ag Ayg [Byd,BCb],UBf,Uvc,UBf,Uk,UCf,Ued
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d57 : ¬Viable cfg r57 :=
  close_chunk cfg r57 l57 [] (by decide +kernel)
    (closed_nil _)
def r58 : St := ⟨Aa,[23,73,127,Am,AP,Aa],1,⟨5316856633203102022191813937751654400,2662684199373619421133564467108089563⟩⟩
def l58 : List Step := [
N 1110623 15687549 [Bs,BSb,Bi,Ba,BL,Bq],N 7275113 102760971 [Bu,Bq,BR,Br,Bb,Bc],N 23760086 357886295 [Br,Bb,Bc,Btb,Bdb],N 82986363 1094382661 [Btb,Bzd],N ARb 1738611320 [],N Ane 981015502 [],N 62659292 943805585 [Bc,Btb,Bzd],N 945135235 13350035194 [Be,BNe,Bx,⟨8254341631,9,0,[127,AP]⟩],N Ai 28319940594 [BNe,Bx,⟨8254341631,9,0,[127,AP]⟩,⟨23731232191,6,0,[23,127,AP]⟩],N Aeh 47056246772 Zp,N 8523651417 140640248380 [BNf,BOe,⟨98783492671,6,0,[23,Ad]⟩],N AJj 142773985613 [],N Afh 150323726334 [⟨98783492671,6,0,[23,Ad]⟩],N 98783492671 135827302422 [],N 98783492671 129653334130 [],N AJ 48207233012 [],N 8254341631 29921988412 [],N 23731232191 23731232191 [],N Aeh 18718507003 Zp,N AJ 24769462265 [],N AJ 17045651452 [],N 8254341631 12381512446 [],N ARb 1283647610 [],N Ane 840870430 [],N Ad 536866808 [Btb,Bdb,BE],N ARb 649948157 [Bdb,BE],N Avb 645558269 Zs,UWh,UWh,N Avb 512649214 [],N AS AS [],N ARb 373720190 [Bdb],Ufd,Ufd,N 18339853 224663199 Zh,N Ag 468844531 [Btb],N ARb 519958526 [],N Akb 199046611 Zfb,N AA 282982280 Zh,N 50642537 667848456 [],N Ag Axi Za,UOe,UVc,N AA 114441363 Zh,N Ag ALi [],N Ag ADg Za,UR,ULb,N Acc 24736810 [Bi,Ba,Bq,BR],N 5418482 56216750 [BR,Bo,Bb],N Akb 87336778 [Bo,Bb,Bc],N Az 128617423 ZM,N Ag ACh Za,UXh,UR,N Ag AHi Za,UCb,UA,N Az 73282019 ZM,UPd,UX,Ue,UIb,N Ac Auk [BR,Bg,Bb],N Akb 55854916 Zv,N Af AOi Zh,UYc,UIb,UDf,Ucb,Udb,N Av 23363403 [BR],N Akb 26404142 [],N Akb 25388598 [],R,N Ac Ayf [BL,BR],N AN Ank [BR],Ued,N Akb 22341966 [],N AN 14305278 Zw,Ub,Ucc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d58 : ¬Viable cfg r58 :=
  close_chunk cfg r58 l58 [r57] (by decide +kernel)
    (closed_cons d57 (closed_nil _))
def r59 : St := ⟨Au,[23,73,127,AP,Au],1,⟨5573745963964949396225704875988502760652800,2791339814193803789050027135531465465868943⟩⟩
def l59 : List Step := [
N Au 4455878 [Bf,BGb,Beb,Bgb,Bs,Bi],N 1111472 15699542 [Bs,Bi,BL],N 7311692 103277649 [Bu,BR,Bd,Bb,Bv],N 24154751 363830936 [Bb,Bv,Btb,Bdb],N 65480776 986304188 [Btb,Bzd],N ARb 1397388538 [],N Ane 887585454 [],N 48390949 638155639 [Btb,Bdb],N ARb 796186492 [Bdb],N Avb 816441340 [],N Avb 645558269 [],N ARb 373720190 [Bdb],N Avb 322779134 [],Ufd,N Akb 199046611 [Bd,Bb,Bv],N 64024182 964364241 [Bdb],N Avb 1101246460 [],N Ag 306184184 Zy,N AE 455154873 [],N AE 238127383 [],N Ah 189791882 [Bb,Bv],N Ag Axi [Bv,Btb],N AE 409940813 [Btb],N ARb 471212414 [],N ARb 292476670 [],N AE 217027489 [],N Ag ADg Zy,N AE 138656451 [],N AE 111528015 [],N Ak 21311608 [BR,Bd],N Akb AIj Zg,Uof,Uac,UWb,N AN 14305278 [],N Axb 5608947 [BKb],N Awb 10568918 [Bib],N AJb 18541956 [BR],UYh,N Asb 5887993 [],N Aab 4298236 ZQ,N Amb 5775751 [BQb],N Awc 6447349 [],UEh,N Ak 5982206 [],UKb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d59 : ¬Viable cfg r59 :=
  close_chunk cfg r59 l59 [] (by decide +kernel)
    (closed_nil _)
def r60 : St := ⟨Aq,[23,73,127,AP,Aq],1,⟨10632415205704738443303991202178662400,5324738639226211443360771765212506683⟩⟩
def l60 : List Step := [
N Aq 2719401 [BZb,BF,Bf,BGb,Beb,Bgb,Bs],N Abb 4459413 [BF,Bf,Bs,BG],N 2081073 21591132 [BG,Bad,BL,BR],N 5271379 54690556 [BL,BR,Byd],N 10685440 90826240 [BR,BV],N 31209124 265277554 ZI,UZh,N Ahb 88432630 [],N Akb 80227970 [],N ALd 43160618 [],N Acd 23102983 [BR],N Akb 25388598 [],N AN Ank [BR],Ued,Ued,N 2080034 25480416 [BG,Bad,BL,BR,Bd,BDb],N 5264715 64492758 [BL,BR,Bd,BDb,Byd],N 10658091 110577693 [BR,Bd,BV],N 30976968 321386043 ZI,N Ahb 520191943 [],N 29222112 303179412 [BV,Btb],N Ahb 483778507 [Btb],N ARb 601202045 [],UEf,N Ahb 119644146 [],N Akb 94445585 [Bd,BDb],N Ah 189791882 [BDb],N 47380052 535986838 [],N Ahc 131055493 [],N Ah Asi [BDb,Byd],N Ahc 131055493 [],N ALd 101554397 [],N Ahc 72080521 [],N ALd 58393778 [],N Acd 27938491 [BR,Bd],N Akb 34528493 Zg,N Ah Aoi [],N Ah Ayj [],N AN 27960316 [BR,Bd],N Akb 31481862 Zg,Uwc,Uxc,N Akb 28435230 [Bd,BDb],N Ah Ayj [BDb],N Ahc 28832208 [],N Ahc 23589988 [],N Ah ALg [BDb],N Ahc 23589988 [],N Ahc Ahc [],N Ap 6471674 [BG],N AY 7951722 [],N AY 4513139 [],R,N Ab Adi [BGb,Beb,Bh,Bgb,Bs,Bi],N Axb 6999595 [Bh,BKb],N 1978905 20531139 [BR],N Akb 21326422 [],N Awb 13999181 [Bib],N AJb 22435767 [BR,Bd],N Akb 25388598 Zg,UYb,UU,N Asb 7124472 Ze,N 1262403 15464436 [],N Ae 7929833 [Bgb,Bs,Bi],N 1083414 11240420 ZQ,N 2184837 22667683 [BQb,BR],N 4443533 46101654 [BR],N Akb 61948180 [],N Akb 24373054 [],N Ap 13598709 [Bi,Bu],N Ak AKj Zt,N AG 18350064 [BR],N Akb 18279790 [],UFf,N Ak 8038588 [],N Aab 5775754 ZQ,N Amb 7387589 [BQb],Uai,N Ap 7045114 Zi,UGf,UHf,N Axb 2410456 [BKb],N Awb 3152133 [Bib],UIf,N Asb 2885116 [],N Aab 2149118 ZQ,UJf,N Ap 3276797 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d60 : ¬Viable cfg r60 :=
  close_chunk cfg r60 l60 [r59] (by decide +kernel)
    (closed_cons d59 (closed_nil _))
def r61 : St := ⟨Abb,[127,Am,AP,Abb],1,⟨17435551342085953701679796096650444800,8731778277630957423456692021467757019⟩⟩
def l61 : List Step := [
N Abb 1638700 [Bf,Bm,Bs],N Ab 2818042 [Bm,Bh,Bs,BSb],N Al 3604036 [Bh,Bs,Bj,BG],N Ae Amg [Bs,Bj,BG],N Ap 7618553 [Bj,BG],N Ao 11270799 [BG,Bu],N AY 15473623 Zt,UXd,N AG AG [],N AY 9241191 [],N Ao 6421734 [BG],N AY 7951722 [],N AY 5587697 [],N Ap 4751356 [Bj,BG],N Ao 6028567 [BG],N AY 6662254 [],Ubi,N Ao 4193786 [BG],N AY 4513139 [],Uci,N Ae 3604469 [Bs,BSb,BG],N Ap 4751356 [BG],Ubi,N Acc 3112578 [],Uci,N Ap 3522556 [BG],N AY AY [],UKf,N Al 1900310 [Bs],N Ap 2211838 Zj,Unb,ULf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d61 : ¬Viable cfg r61 :=
  close_chunk cfg r61 l61 [] (by decide +kernel)
    (closed_nil _)
def r62 : St := ⟨Ab,[23,73,127,Am,AP,Ab],1,⟨Arl,10650797741964254529589711788013358811⟩⟩
def l62 : List Step := [
N Ab 2129915 [BGb,Beb,Bm,Bh,Bgb,Bs],N Axb 1993261 [Bm,Bh,BKb],N Al 2424533 [Bh,BKb,Bj],N Ae Aug [BKb,Bj],N Awb 3986521 [Bj,Bib],N Ao Auh [Bib],N AJb 5377166 [],N AJb 4079230 [],Udi,N Awb 2781294 Zj,N Ao 3014283 [Bib],UIf,Ufe,N Ae AAf [BKb],N Awb 2781294 [],N Awb 2039615 [],N Asb 2178557 Zo,Uei,N Ae AOg Zj,UQe,N Ao 2752171 [],Uyc,N Al 2621117 [Bh,Bgb,Bs,Bj],N Ae Aug [Bgb,Bs,Bj,Bi],N Aab 2686397 [Bj,Bmb],N Ao AMi ZQ,N Amb 3223675 [],N Amb 2820715 [],N Ap 3768316 [Bj,Bi],N Ao 4062730 Zi,Ufc,Uub,N Ao 3276394 Zi,Ua,Ua,N Aab 2149118 [Bj,Bmb],N Ao Apg ZQ,UJf,UJf,N Ap 3031037 [Bj,Bi],Ufi,Ua,Ua,Utc,N Ae Azf [Bgb,Bs,BSb],N Aab 2149118 ZQ,UJf,N Ap 3031037 Zi,Ua,UKf,N Aab 1746158 [],N Ap 2375678 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d62 : ¬Viable cfg r62 :=
  close_chunk cfg r62 l62 [] (by decide +kernel)
    (closed_nil _)
def r63 : St := ⟨Al,[23,73,127,AP,Al],1,⟨42529660822818953773215964808714649600,21299015501374622618498540980431027291⟩⟩
def l63 : List Step := [
N Al 1572670 [Bgb,Bs],UHb,Ugi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d63 : ¬Viable cfg r63 :=
  close_chunk cfg r63 l63 [] (by decide +kernel)
    (closed_nil _)
def r64 : St := ⟨Aab,[127,Am,AP,Aab],0,⟨43588878355214884254199490241626112000,21829476166312281981169457013459892827⟩⟩
def l64 : List Step := [
UHb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d64 : ¬Viable cfg r64 :=
  close_chunk cfg r64 l64 [] (by decide +kernel)
    (closed_nil _)
def r65 : St := ⟨Ap,[23,73,127,Am,AP,Ap],0,⟨Asl,26627024827145524746502006429823897307⟩⟩
def l65 : List Step := [
Umf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d65 : ¬Viable cfg r65 :=
  close_chunk cfg r65 l65 [] (by decide +kernel)
    (closed_nil _)
def r66 : St := ⟨AP,[23,73,127,Am,AP],1,⟨Atl,20314823258948351817973193666853⟩⟩
def l66 : List Step := [
N AP 1436042 [Bl,BI,Bbd,Bsc,Bz,BZb,Bf,BGb,Beb,Bm,Bgb,Bs],R,N 543179 6653942 [Beb,Bm,Bs,BSb,BNb,Bi],N 1282823 13309288 [],N 1127115 13807158 [Bs,Bj,BNb,Bi,BL,BTb],N 8046300 98567175 [Bu,BR],N 34586270 456106435 [BUb,Btb],N Adc 493658902 [Btb],N ARb 601202045 [],N ARb 503709822 [],N Akb 199046611 [BUb],N Adc 170881927 [],N 2437094 29854401 [BNb,Bi,BL,BTb,BR],N 13178179 136723606 [BR,Btc],N 69736753 788897018 [Bif,BXd],N ANh 842449119 [BXd],N AKe 665763526 [],N AKe 632475349 [],N 29344602 304450245 [Btb],UEf,N 13157938 136513606 [BR,Bo,Byd],N 69173645 782526858 [BLd,⟨324974059,2,1,[Akb]⟩],N Aoe 867419866 [],N 324974059 812435147 [],N 29231953 303281512 [Byd,Btb],N 104255809 983914197 [],UEf,N ALd 162487036 [],N AN 33812476 [BR],N Akb 40621757 [],N AYb 32143141 [BR],N Akb 40621757 [],N Akb 34528493 [BHc],Uge,N AIb 18687868 [Bi,BR],N 4577618 38909753 [BR,Btc,Bo],N Akb 52808284 [Btc,Bo],N ASc 73256441 Zl,N Az 118148563 [],N Az 73282019 [],N ASc 44850883 Zl,Uhi,N Az Avk [],UYh,N Ak 18694393 [BTb,BR],N AYb 15697813 [],UYh,N AN 11704318 [],UMf,N Ap 11141111 [Bi,Bu],N Ak 14768570 Zt,UXd,Ukf,N Acc 7044256 Zi,UGf,UDh,UXc,UXc,N 412279 4277394 [BZb,Bf,Bi],N 10100753 85856400 [BR],N 26695752 226913892 [],N 1929799 23640037 [Bi,BR,Bd],N 5438812 56427674 [BR,Bd,Bo,Bb],N Akb 87336778 [Bd,Bo,Bb],N Ah 174063273 [Bo,Bb],N 47789930 540623582 [BOf],N ALj 406598756 [],Uee,N Az 128617423 Zh,UNf,Upf,N Ah Amk [Bo,Bb],N Az 128617423 Zh,UNf,Upf,N Az 73282019 Zh,N Ag AVg [],UIb,N Akb 25388598 Zg,UYb,UU,Ufc,N AZb 2443509 [Bz,Bf,Bm],N 2133491 22134968 [BR],Ued,N Ab Adi Zo,N Al 8911799 [Bh,Bj],N 2131890 26115652 [BR],N Akb 29450774 [],N Ao 13105581 [],N Ae 8912870 [],N Al 3014284 Zj,Udi,R,R,R,N Axb 1066163 [Bm],UGd,N Asb 1295358 [Bm],N Al 1376086 [],R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d66 : ¬Viable cfg r66 :=
  close_chunk cfg r66 l66 [r58,r60,r61,r62,r63,r64,r65] (by decide +kernel)
    (closed_cons d58 (closed_cons d60 (closed_cons d61 (closed_cons d62 (closed_cons d63 (closed_cons d64 (closed_cons d65 (closed_nil _))))))))
def r67 : St := ⟨ALe,[127,Am,Aa,AC,Ab,ALe],0,⟨47926478593272370924598313279399753958306086912000,24001583197881435179249515051334185986018421698459⟩⟩
def l67 : List Step := [
N ALe 110401602 [Bd,Br,Bc],N 18638210 228318072 [Br,Bc,BUb],N 42344169 479018411 [],N Ad Ang [BUb],N Adc 322776974 [],N Adc 208855689 [],N AA 126925875 [],UCb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d67 : ¬Viable cfg r67 :=
  close_chunk cfg r67 l67 [] (by decide +kernel)
    (closed_nil _)
def r68 : St := ⟨AD,[23,Am,Aa,AC,Ab,AD],1,⟨52927502446483400934121615534641467414824982937600,26506096398784505878812109226835946322070046402587⟩⟩
def l68 : List Step := [
N AD 121921770 [Bd,BMd,BP,BCb,Byb,Bc,BKe],N Ah 236977709 [BMd,BP,BCb,Byb,Bc,BRc],N 37100084 384913371 [],N 34350201 517399902 [BCb,Byb,Bc,BRc,Bjf],N 189856289 2325739540 [Bcc,Be],N Azc 2530786780 Zc,Uab,Un,N 79832222 1052787427 [],N 70369827 1059945519 [BRc,Bjf,BE,⟨AMj,14,1,[Am]⟩,Bcc],N AXc 1740423669 [BE,Bcc],Uii,Uji,Ud,UD,N Azc 1595496014 [],N AEg 1401815033 [⟨482344957,1,0,[AEg]⟩,BE],N 482344957 1748500469 Zs,N AS AXk Zc,Ud,Uki,N AS 1241504490 [⟨AMj,14,1,[Am]⟩,Bcc],N AMj 1216199678 [Bcc],Uli,N Azc 1100342078 [],N AMj 1006510078 [Bcc],N Azc Azc [],Uli,N AXc 545192956 [],N AEg 512491517 [⟨482344957,1,0,[AEg]⟩],N 482344957 512491516 [],N AVb 356472311 Za,N Ad 633335062 Zs,N AS 603975157 [],N ATb 297697274 Za,N Ad 448787096 [],N Ad Ang [BRc,Bjf],N AXc 314534398 [],N AEg 286392318 [],N AXc 220174078 [],N Aye 120585316 [BP],N Aeb 187416930 [],N Aeb 173310279 [BCb,Byb,Bc,BKe,BRc,BBb],N AVb 188720635 Za,UXh,N ATb 173342716 Za,N Ad 218102140 [],N Ad Awf [BKe,BRc,BBb],N AEf 143195885 [],Unf,Uae,Umi,Unf,Uae,N AVb 128434876 Za,UR,N ATb 116817918 Za,Uzc,N Ad AQi [BKe],Umi,Umi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d68 : ¬Viable cfg r68 :=
  close_chunk cfg r68 l68 [] (by decide +kernel)
    (closed_nil _)
def r69 : St := ⟨Ah,[23,127,Aj,Am,Aa,AC,Ah],1,⟨55078812556265256923849751480840102154817293516800,27583472697584881515011647154865629713416680523483⟩⟩
def l69 : List Step := [
N Ah 134217464 [BHc,BMd,Br,BCb,Bkb,Byb,Bc],N APc 147685754 Za,UT,N Aye 148847499 [],N AA 164379412 [BCb,Byb],N AVb 188720635 [],N ATb 162037756 [],N AVb 144161596 [Bkb,Bc],N AFb 133257477 Za,UT,N Ad AZf [BUb],Ugc,N AFb 124566772 Za,Uzc,Uni,Uoi,Ugc,N Ad ATe [BUb],Ugc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d69 : ¬Viable cfg r69 :=
  close_chunk cfg r69 l69 [] (by decide +kernel)
    (closed_nil _)
def r70 : St := ⟨AA,[23,Aj,Am,AC,Ab,AA],1,⟨109296393262588635049096519248503147459171372236800,54735642050432119367050937720840420885010831123333⟩⟩
def l70 : List Step := [
N AA 95714594 [BCb,Byb],N AVb 96981437 [],N ATb 86671358 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d70 : ¬Viable cfg r70 :=
  close_chunk cfg r70 l70 [] (by decide +kernel)
    (closed_nil _)
def r71 : St := ⟨AVb,[23,127,Aj,Aa,AC,Ab,AVb],0,⟨137680485275696317311168368280597848659259817984000,68950397914240206869124318572273738374628324733819⟩⟩
def l71 : List Step := [
N AVb 96981437 [Bkb,Bc],N AFb 69525640 Za,Ueb,UX
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d71 : ¬Viable cfg r71 :=
  close_chunk cfg r71 l71 [] (by decide +kernel)
    (closed_nil _)
def r72 : St := ⟨ATb,[127,Aj,Am,Aa,AC,Ab,ATb],0,⟨197939860164399930735724417637934350605718913024000,99128298343573904736301530971815998032623701809019⟩⟩
def l72 : List Step := [
N ATb 82903038 Za,UA
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d72 : ¬Viable cfg r72 :=
  close_chunk cfg r72 l72 [] (by decide +kernel)
    (closed_nil _)
def r73 : St := ⟨Ad,[23,127,Aj,Am,AC,Ab,Ad],1,⟨220313989568682602933611881319817368106676151910400,110333264385829437576189839876984952518190688259451⟩⟩
def l73 : List Step := [
UX
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d73 : ¬Viable cfg r73 :=
  close_chunk cfg r73 l73 [] (by decide +kernel)
    (closed_nil _)
def r74 : St := ⟨Ab,[23,127,Aj,Am,Aa,AC,Ab],1,⟨3282959318814483820636988393334668210995200,1644106325691558679130557683901142981716101⟩⟩
def l74 : List Step := [
N 5501824 90780096 [Bmc,BL,BTb,Bq,Bse,BC,Bd,BHc,BMd,Br,BCb,Bkb,Byb,Bc],N 12119166 148459783 [Bd,Bc],N 43650656 575643026 Za,N 124876875 1763885859 [BE,Bcc],Uii,Uji,Uz,Ud,N Azc 1705530222 [],UMb,N 11676850 175882553 [Bq,Bd,Bc,BV],N 368909914 4519146446 [BK,Be],N 1269883661 15556074847 [Be,Bsb,BPf],N 3107400230 43892028248 [Bsb,BPf],N 12283423496 173503356881 [],N Awk 56942926888 [],N AXb 22358392783 [BPf],N Awk 22654712847 [],N Awk 14082659337 [],UDe,N 38410177 578553291 [Bc,BV,BK],N 89819085 1437105360 [BK,BE,Bcc],N AV 1787371516 [BE,Bcc],Uii,Uji,UD,UD,N Azc 1705530222 [],N AS 1744817122 [Bcc],N Azc 1650513118 [],N Azc 1265393390 [],N Ahb 1097605000 [BK,Bcc,⟨Ael,1,0,[Aj,Aa]⟩],N AV 1299906557 [Bcc],N Azc 1155359182 [],Uli,N Ael Ael [],UTh,N Ad AZh ZI,N Ahb 254894051 [],UOf,N AYb 146512927 [Bq,BC,Bd,Br,Bkb,Bc],N 65708703 866533520 [BK],N AV 974929918 [],N 27685457 365101964 [BP,Bc],N 195836317 2398994883 [BId,Be],Uhh,Uz,US,N Ad 633335062 Zs,N AS 603975157 [],N 25945208 390799695 [Br,Bkb,Bc],N 117570356 1660681278 [BK],Uvf,Ucd,N 58934508 666696621 Za,N 483860294 5020050550 [BE,Be],N 4900690913 50844668222 [Bkf,⟨Axk,11,0,[AYb]⟩],N 24539059511 254592742426 [],N Axk 65829155452 [⟨48989138941,1,0,[Axk]⟩],N 48989138941 67360066043 [],N Ai AVk [Bkf],N ANj 8037280606 [],N Ad 633335062 [BK,BE],N AV 649953278 Zs,UWh,UIe,N AA 178944677 [],N AFb 133257477 Za,UT,UMb,N Av 147717004 [BC,Bd,BCb],N 27172750 358340640 [BP,BCb,BRc,BBb],N 172776223 2278486440 [⟨AMj,14,1,[Am]⟩,Be],N AMj 2432399356 [⟨1342013437,1,0,[AMj]⟩,Be],N 1342013437 2851778553 Zc,UNc,UZ,Uz,N 77179524 873093365 [],N AXc 335503358 [],N Aac 335543678 [],N 25494406 384009490 [BCb,BUb,BRc],N 65021532 857471453 [BUb,BK],N Adc 1291107899 [BK],N AV 1689878524 [],N AV 974929918 [],N Adc 379737617 [BRc],N AXc 419379197 [],N AXc 387925757 [],N AVb 167751676 [BUb],Ugc,R,R,R,N APc 85994236 Za,UA,N Aye 86670695 [],R,R,N AFb 75319443 Za,Ue,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d74 : ¬Viable cfg r74 :=
  close_chunk cfg r74 l74 [r67,r68,r69,r70,r71,r72,r73] (by decide +kernel)
    (closed_cons d67 (closed_cons d68 (closed_cons d69 (closed_cons d70 (closed_cons d71 (closed_cons d72 (closed_cons d73 (closed_nil _))))))))
def r75 : St := ⟨Ac,[23,127,AC,Al,An,Ac],1,⟨55928250171140103038250746775047700426529676228925849600,28008879016794995021202497002983410335709926845864646053⟩⟩
def l75 : List Step := [
N Ac 35651303 [BL,BTb,Bn,BHc,Bg],N AN 39664636 [Bn,Bg],N Ax 49762019 Zd,Upi,USd,N AYb 38870776 [Bn,Bg],N Ax 46715365 Zd,UQ,Uw,N Ax 43668711 [BHc,Bg],Uge,UBb,Uge,Uh
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d75 : ¬Viable cfg r75 :=
  close_chunk cfg r75 l75 [] (by decide +kernel)
    (closed_nil _)
def r76 : St := ⟨An,[23,127,Aa,AC,Al,An],1,⟨13334435671110529559897580980691691055451262156800,6677889677799788096954750182566508061999314504443⟩⟩
def l76 : List Step := [
N An Aok [Bj,BNb,Bi,Ba,BL,BTb,Bq,Bn],N 6021266 85050382 [BL,BTb,Bq,Bn,BHc,BMd,Br,Byb,Bc],N 14293956 175100961 [Bn,Bc,BV],N 118811169 1678207762 [Bcc],N Azc 1540478910 [],N Ad 230684956 ZI,N Ahb 286105568 [],N Ahb 223682535 [],N 12125969 148543120 [Bn,Br,Bc],N 47790382 630235662 [Bc,BXd],N 166018167 2189364576 [BXd,BE,Be],N AKe 2629765928 [BE,Be],N AS 4563367859 Zc,N Ai Afl [⟨5979566863,4,0,[23,Ax]⟩,Bkf],N 5979566863 5979566863 [],N ANj 6889097662 [],Uab,N AS 2885659087 Zc,URb,Ud,N AKe AKe [],N AA 208075206 [],UMb,N Av 147717004 Zq,N 46282924 610356060 [BUb,BXd],N Adc 749981794 [],N AKe AKe [],N Ax 138114995 [BHc,BMd,Br,Byb,Bc],N APc 147685754 Za,UAc,N Aye 148847499 [],N AA 164379412 [Byb],N ATb 184647676 [],Uni,Uoi,Ugc,Uoi,Ugc,N APc 80385916 Za,Uo,N Aye 81018258 [],N AA 89472338 [Byb],N ATb 79134718 [],N ATb 79134718 Za,Uo,UE,N 3241149 39704075 [Ba,Bq,Bn,Btc,Br],N 14262892 174720427 [Bn,Btc,Bg],N 116698536 1648366821 [Bif,⟨1530910207,9,0,[AIb]⟩],N ANh 2200683416 Zc,Uz,N 1530910207 1626592094 [],N 35327188 465877291 [],N Af 316667450 [Bif],N ANh ANh [],N Av 45973149 [Bn,Btc],N Ax AAj [Btc],N ASc 86711707 [],N ASc 55316088 [],N Ax 49762019 [Btc,Br],N ASc 59801177 [Br],N AA 56180305 [],N AA 43695793 [],N ASc 44850883 [Br],UZe,Uu,N 3239924 39689069 [Ba,BTb,Bn,Bo],N 14239184 174430004 [Bn,Bo,Bg],N 115130183 1626213834 [BLd,⟨1299905839,4,1,[Ax]⟩,Bff],N Aoe 2258282755 Zc,Un,N 1299905839 1299905839 [],N AGh AGh [],N 35164052 463725935 [],N Af 316667450 [BLd],N Aoe 269199268 [],N AYb 45598411 [Bn,Bo],N Ax AAj Zl,N Az 86741983 Za,UA,N Az Azi [],N Ax 49762019 Zl,Uhi,N Az Avk [],R,N AN Ank [Bq,Bn],Uqi,Usc,N Ax AHj [],N AYb 21677933 [Bq,Bn],N Av 19595112 Zq,UPf,Usc,Uqi,Usc,Usc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d76 : ¬Viable cfg r76 :=
  close_chunk cfg r76 l76 [r75] (by decide +kernel)
    (closed_cons d75 (closed_nil _))
def r77 : St := ⟨Ao,[23,127,Aj,Aa,AC,Ao],1,⟨13766354727349088363260511609906003249478814924800,6894194986739043299127487367490685006939543976433⟩⟩
def l77 : List Step := [
N Ao 21755264 [BNb,Bi,Ba,BN,Bmc,BL,BTb,Bq,Bse,BC],N 3086612 37810997 [Ba,Bq,BC,Btc,Br],N 11687804 143175599 [BC,Btc,Bg,Bkb],N 42495707 480732684 [Bif],N ANh 395435300 [],N ASc 293025769 [Bg,Bkb],N 71676820 945238063 [BK,BXd,BQf],N AV 1104920573 [BXd,BO],N AKe 1131797994 [BO],Uri,Uri,N AKe 865492583 [],N ARi ARi [],N AFb 393978629 [],N Af 224393491 [Bkb],N AFb 249133544 [],N AFb 133257477 [],N Av 43712174 [BC,Btc],N AD 46350424 [Btc,BP],N ASc 59801177 [BP],N Aeb 80609432 [],N Aeb 52396130 [],N ASc 50831000 [],N AD 40304717 [Btc,BP],N ASc 46345912 [BP],N Aeb 52396130 [],N Aeb 40304716 [],N ASc 41860824 [Br],Usi,Uu,N 3085500 37797375 [Ba,BN,BTb,Bo],N 11671880 142980530 [BTb,Bo,Bg],N 484113568 5022678268 [BK,Be],N 7021690475 72850038677 [⟨Axk,11,0,[AYb]⟩],N Axk 99509188475 [⟨48989138941,1,0,[Axk]⟩],N 48989138941 131658310903 [],N Ai AVk [Bkf,Byc],N ANj 8037280606 [Byc],N AJc 8805807230 [],N AJc 8040084862 [],N Az 293128081 Zd,N 71008429 936423657 [BK,Bpe],N AV 1104920573 [Bpe,BO],N ADf 964682299 [],Uti,N ADf 796911464 [],N Af 224393491 [],N 7864158 81590639 [BVb,Bo,Bc],N 34854704 361617554 Za,N 72520225 820385045 Zs,N AS 905962736 [],N Az 128617423 Za,UR,Um,N AYb 43355866 Zl,N Az 50848748 [],N Az 41875440 [],N Ac 33554168 [BN,Bmc,BL,BTb,Bse,BC,BHc,Bg],N AU 57442148 [BVb,Bg],N Ayc 105363488 Zd,UBh,URd,N ABc 32747581 [],N AN 37713916 Zd,Uw,N AYb 36628231 [BC,Bg],N AD 37281863 [BP,Bg],N Aeb 38289480 Zd,Uw,Uk,Uk,N ALe 29197118 [],N AD 34259009 [BP,Bg],N Aeb 34259008 Zd,Uh,Uh,Uge,UP,N AU 27292954 [BVb,Bq],N Ayc 34909589 [Bq,Br],N Av 36929250 [],Uu,N Av 27885352 [],N ABc 17633313 Zw,Ucc,N AN Ank Zw,N Av 20348770 [],N AYb 20930418 [Bq,BC],N Av 18841454 ZK,UC,Uzf,N Av 20348770 ZK,Uzf,N ALe 15510968 [],Utf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d77 : ¬Viable cfg r77 :=
  close_chunk cfg r77 l77 [] (by decide +kernel)
    (closed_nil _)
def r78 : St := ⟨Ac,[23,127,Aj,AC,Al,Ac],1,⟨27535886971390979013507307737588868136013555302400,13789984563458866941362647292128173871886323266651⟩⟩
def l78 : List Step := [
N Ac AAh [BN,Bmc,BL,BTb,Bse],Uui,Uvi,N ABc 11965462 [],N AN 14305278 [],N AYb 14202783 [],N ALe ALe []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d78 : ¬Viable cfg r78 :=
  close_chunk cfg r78 l78 [] (by decide +kernel)
    (closed_nil _)
def r79 : St := ⟨ABc,[23,Aa,AC,Al,ABc],0,⟨66151301962149892738554405646400186095402745856000,33128606346287209967680328245206084889662508904799⟩⟩
def l79 : List Step := [
N ABc ABc []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d79 : ¬Viable cfg r79 :=
  close_chunk cfg r79 l79 [] (by decide +kernel)
    (closed_nil _)
def r80 : St := ⟨AN,[23,Aj,Aa,AC,Al,AN],0,⟨68302428242239969916087432701702838983304675328000,34205891610416049602030823244632377909560906667259⟩⟩
def l80 : List Step := [
Uwi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d80 : ¬Viable cfg r80 :=
  close_chunk cfg r80 l80 [] (by decide +kernel)
    (closed_nil _)
def r81 : St := ⟨AYb,[23,127,Aj,Aa,Al,AYb],0,⟨78520376549424844844709795238701706573888094208000,39323045932243938288178386014293253378552746615659⟩⟩
def l81 : List Step := [
UMf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d81 : ¬Viable cfg r81 :=
  close_chunk cfg r81 l81 [] (by decide +kernel)
    (closed_nil _)
def r82 : St := ⟨Av,[127,Aj,AC,Al,Av],1,⟨79165675042749064663833509745567995891038971494400,39646211784596230009290449905166747834732485713711⟩⟩
def l82 : List Step := [
Ub
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d82 : ¬Viable cfg r82 :=
  close_chunk cfg r82 l82 [] (by decide +kernel)
    (closed_nil _)
def r83 : St := ⟨Al,[23,127,Aj,Aa,AC,Al],1,⟨6565117133889022698934954084424869950259200,3287814393361532180768159065574964963371781⟩⟩
def l83 : List Step := [
N Al 12843475 [Bs,Bk,Bj,BNb,Bi,Ba,BN,Bmc,BL,BTb,Bq],N 2685447 37931938 [Bi,Ba,Bu,Bq,BC,Br],N 26279398 346559560 Za,N Ad 570420983 [BK,BE],N AV 552460286 Zs,UDd,UDd,N 7465083 105444297 [Bu,BC,Bg,Bkb],N 25913812 390326793 [Bg,Bkb,BUb],N 113805760 1820892160 [BUb,BK,BQf,Bcc,BO],N 453842351 5559568799 [BK,BO,Be,BAd],N 3568966914 43719844696 [Bsb,BZ],N 25131164732 307856767967 [BNf,BOe,BHd],N AJj 439898225944 [BHd],N AZd 618399203323 [],N Afh 461708588026 [BHd],N AZd 618399203323 [],N AZd 369321746428 [],N Arb 81057534454 [BNf],N AJj AJj [],N Aib 10133358424 [Be,BZ],N Ai 18253610999 ZJ,N Arb 21472194557 [],UIh,N Ai Aoj [BAd],N Ace 8875077168 ZJ,UHh,N Ace 5209284424 [],N AV ALh [Bcc,BO,Be],N Azc 2200684157 [BO,Be],N Aib 2684333357 Zc,Uab,Uz,N Aib 2483008355 Zc,Un,Ud,N ARi 1575914549 [BO],N Aib 1744816682 [],N Azc 1870581533 [BO],Uxi,N Aib 2013250018 [],N 58772760 664866847 [],N Adc 408217938 [],N AD 182378846 [BP,Bg],N Aeb 304300607 Zd,N 89983131 1186652539 [Bcc,BO],N Azc 1045324974 [],N Aib 1207950010 [],N Af 316667450 [],N Af 136313803 [Bkb],N AFb 124566772 [],N AFb 89803952 [],N AG 51773395 [Bq,BC,Br,Bkb],N Av 64814603 ZK,N AD 79601816 [BP],N Aeb 104792262 [],N AD 58441840 [BP],N Aeb 68518017 Za,Ueb,N AA 47857297 [],Ugd,N Av 43712174 ZK,N AD 46350424 [BP],N Aeb 50380894 [],N AD 40304717 [BP],N Aeb 42319951 [],Uu,R,R,N AIb 16071566 [Bi,Ba,Bq],N Ak 22620216 Zb,N 4383456 45478356 [Btc,Bo,Bg],N ASc 55316088 [Bo,Bg],N Az 73282019 Zd,UUd,Uhd,N Az Azi Zd,Uhd,Uic,N Ac Ayf ZK,Utf,Ubc,N Ak AKj [Ba,BN,BTb],N Ac Ayf [BN,BTb],N AU 29514473 [BVb,Bo],N Ayc 38717908 [Bo,Bg],N Az Avk Zd,UQ,Uw,UOd,N AYb 20930418 [],Uui,Uvi,N AYb 12707753 [],R,N AU 13646476 [BVb,Bq],N Ayc 13963835 Zw,Ub,Ub,R,R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d83 : ¬Viable cfg r83 :=
  close_chunk cfg r83 l83 [r76,r77,r78,r79,r80,r81,r82] (by decide +kernel)
    (closed_cons d76 (closed_cons d77 (closed_cons d78 (closed_cons d79 (closed_cons d80 (closed_cons d81 (closed_cons d82 (closed_nil _))))))))
def r84 : St := ⟨Ac,[23,127,Aj,Am,AC,Ac],1,⟨26263474174580884329511151471116229070028800,13152772208284125894167895269983293263165733⟩⟩
def l84 : List Step := [
N Ac ATf [BN],N AU 6664558 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d84 : ¬Viable cfg r84 :=
  close_chunk cfg r84 l84 [] (by decide +kernel)
    (closed_nil _)
def r85 : St := ⟨AC,[23,127,Aj,Am,Aa,AC],1,⟨6261747968319862023614861284894310400,3135889933741555062648049034023622523⟩⟩
def l85 : List Step := [
N 478672 6761242 [Bf,Bac,Beb,Bm,Bs,Bk,BSb,BNb,Bi,Ba,BN],R,N 1006938 10446981 [Bm,Ba],N 25433624 263873849 [⟨ASi,5,0,[Amc]⟩,Br,Bc,BUb],N 197315063 2232126649 [⟨Ayk,5,0,[ASi]⟩,Be],N Ayk 2510949478 Zc,UAd,Uz,N 107749188 1016882961 [],N Ad 448787096 [BUb],N Adc 493658902 [],N Adc 246829451 [],Umb,N 973115 11920658 [Bm,Bk,Ba],N 13543602 165909124 [BC,Br,Bc,BUb],N 84687485 958027173 [],N AA 237205735 [],N Ad 218102140 [BUb],N Adc 180375367 [],Ugc,N An Aok [Ba,Bn],N Ac Auk [Bn,Bg],N Ax 52808674 Zd,UQf,UBb,N Ax AHj [],UWd,R,N Ap 11141111 [Bk,Bi,Ba,Bu],N An 17264375 [Bi,Ba,Bu,Bq,Bn],N Ak 25424375 [Ba,Bu,Bn,Bo],N Ac AVj [Bu,Bn,Bo,Bg],N AG 74710975 [Bn,Bo,Bg],N Ax 122881723 [Bo,Bg],N Az 203394995 Zd,N Af 379581513 [],N Af AOj [],N Az 107679703 Zd,Uid,UUd,N Ax AAj [Bo,Bg],N Az 77768674 Zd,URf,Ujd,N Az Azi Zd,Uhd,UQ,N AG 30146533 [Bn,Bo],N Ax 37575402 Zl,Uyi,N Az 31406579 [],N Ax ABj Zl,Urc,Uac,N Ac Aij [Bu,Bn],N AG 28180455 Zq,N Ax 32497646 [],N Ax AGi [],N AG 19005423 [Bq,Bn],N Av 17334137 Zq,Ubd,Uzi,Uff,Ubd,N Ak 12151355 [Ba,Bu],N Ac AAh Zt,N AG 18350064 [],Ujf,N Ac Ahf Zt,UFf,Udc,N An 9139963 [BSb,BNb,Bi,Ba],N Acc 9993016 ZO,N Ak Ask Zb,UWd,UPe,N AIb 9717691 ZO,N Ak 10842748 Zb,Uhe,Ulc,N Ak 9721084 Zb,N Ac AOd [BTb],UMf,N Ac Axe [BL],UGb,N Acc 7044256 ZO,USf,UM,USb,N AIb 6914511 ZO,USf,UM,UYd,N Ak AFh [Ba,BN],N Ac Alg [BN],N AU 6981918 [],UTf,R,UTf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d85 : ¬Viable cfg r85 :=
  close_chunk cfg r85 l85 [r74,r83,r84] (by decide +kernel)
    (closed_cons d74 (closed_cons d83 (closed_cons d84 (closed_nil _))))
def r86 : St := ⟨Ak,[73,Aj,Aa,ARc,Ab,Ak],0,⟨10759971572407666493630212000953186963123339264000,5388596091120977616834695668604928138060056586519⟩⟩
def l86 : List Step := [
N Ak 28228534 [Ba,Bd,Bo],N 5166892 63294427 [Bd,Bo,Bg,BQ,Bb],N Ah Asi [Bo,Bg,BQ,Bb],N Az 139086283 [Bg,BQ,Bb],N Af Aik ZY,N AQ 296541176 ZA,N Aqb 495779771 [],N Ag 361201654 [],N AQ 166804411 ZA,N Aqb 199238599 [],UNf,N Af 121633855 ZY,N AQ 134370220 ZA,N Aqb 171437864 [],Usf,N AQ 99619300 ZA,N Aqb 101936027 [],UJb,N Az 82255328 [Bg,BQ,Bb],N Af ATi ZY,N AQ 106569484 ZA,N Aqb 120469850 [],UBc,N AQ 85718933 ZA,UUf,Utb,N Af Aig ZY,N AQ 74135294 ZA,N Aqb Aqb [],N Ag AVg [],N AQ 57918198 [],UQd,N Ah Aah Zl,ULh,UOd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d86 : ¬Viable cfg r86 :=
  close_chunk cfg r86 l86 [] (by decide +kernel)
    (closed_nil _)
def r87 : St := ⟨Ac,[23,73,127,Aj,ARc,Ab,Ac],0,⟨15088157244597796719730031637034996238911537152000,7556153136719823392888468179348976129056502433783⟩⟩
def l87 : List Step := [
N Ac Ahi [BC,Bd],N AD 25190448 Zg,Ukd,Uxc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d87 : ¬Viable cfg r87 :=
  close_chunk cfg r87 l87 [] (by decide +kernel)
    (closed_nil _)
def r88 : St := ⟨AD,[23,73,Aa,ARc,Ab,AD],0,⟨57995661994213604592705232347528930275421585408000,29044247981327993207902991387671403855007544541751⟩⟩
def l88 : List Step := [
UC
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d88 : ¬Viable cfg r88 :=
  close_chunk cfg r88 l88 [] (by decide +kernel)
    (closed_nil _)
def r89 : St := ⟨Ah,[23,73,127,Aj,Aa,ARc,Ah],0,⟨60352974321539051726141549975861686209079148544000,30224790899484677263383965708132496297881695930359⟩⟩
def l89 : List Step := [
UG
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d89 : ¬Viable cfg r89 :=
  close_chunk cfg r89 l89 [] (by decide +kernel)
    (closed_nil _)
def r90 : St := ⟨Ab,[23,73,127,Aj,Aa,ARc,Ab],0,⟨3597324456925491889827372101054723260416000,1801541468522139697908997339310925815012073⟩⟩
def l90 : List Step := [
N 1304996 18433068 [Bk,Bi,Ba,Bq,BC,Bd],N 3650408 51562013 [Ba,Bq,Bn,Bd,Br,Bb],N 28151987 424039304 [Bg,Bb,BRf,Bdb,BOf],N 174858391 2469874772 [BRf,Bdb,BOf,BO,Bbc,Blf,Be],N 636143732 7792760717 [BO,Bbc,Be,Bx,Bcd,Bhb],N 1560934542 19121448139 [Be,Bx,Bhb],N 5714920330 80723249661 [],N AJ 30362566648 ZZ,N 4954124473 51399041407 [],N AGb 24188505026 [],N 1323682375 13733204640 [Be,Bx,Bdd],N 3450572795 42269516738 [Bx,Bdd],N 18134667842 222149681064 [],N Axd 60724653721 [],N AJ 21040726010 [],N Axd 11718792823 [],N Ai Alk [Bx,Bcd,Bhb,Bdd],N AJ 16246636540 [Bcd,Bhb],N Awd 18677088202 [],N AGb 18677200084 [],N Awd 14084361595 [],N AGb 14084445964 [Bdd],N Axd 12251465224 [],N Axd 11718792823 [],N AJ 9055502333 [Bcd,Bhb],N Awd 8879271440 [],N AGb 8879324630 [],N Awd 7042180797 [],UAi,N 411999254 5046990861 [BO,Be,BAd],N Aib 8120108406 Zc,N Ai 14361296888 [],N Ai Abl [BAd],N Ace 7717458407 [],N Ace 4630475044 [],N ALj 3970317273 [BO,Be,BAd],N Aib 5771316718 [Be,Bx],N Ai Agj Zp,Uce,UBi,N Ai Anh [BAd,Bx],N Ace 5209284424 Zp,UCi,Uwh,N Ace 3279919823 [],N Aib 3086983360 [Bbc,Blf,Be],N Asc 3061836077 Zc,UKd,N AUi 2750873598 Zc,URb,URb,N Asc 2449468862 Zc,N Ai Ase [BAd],N Ace Ace [],N AUi 2200698878 Zc,Un,US,N 106457646 1703322336 [BRf],N 241141567 2501843757 Zc,Un,N 241141567 391855046 [Bdb],N Avb 322779134 [],N Avb 360753150 [],N ALj ALj [],N Av 64814603 [Bn,Bd,Bb],N Ax 94446283 [Bd,Bb],N Ah 189791882 Zh,Uee,UJb,N Ah Asi Zh,UJb,UYc,N Ax 73119703 [Bd,Br,Bb,Bc],N Ah Asi Zfb,N AA 101956850 Zh,UBc,N Ag AYe Za,Ukc,Uld,N AA 66584066 Zh,Uad,N Ag AIh Za,Uo,Ueb,N Ah Ani Zfb,N AA 66584066 Zh,Ube,N Ag AIh Za,Uo,Ueb,N AA 47857297 Zh,UFb,Ujb,R,R,N Av 17334137 [BC,Bd],UC,UI,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d90 : ¬Viable cfg r90 :=
  close_chunk cfg r90 l90 [r86,r87,r88,r89] (by decide +kernel)
    (closed_cons d86 (closed_cons d87 (closed_cons d88 (closed_cons d89 (closed_nil _)))))
def r91 : St := ⟨ARc,[23,73,127,Aj,Aa,ARc],0,⟨6861351884699806003241295053586432000,3436174210922909967077187378880128279⟩⟩
def l91 : List Step := [
N 374022 4581769 [BZb,Bf,Bk,Bi,Ba],N 2881020 29890582 [BG,Ba,BC],N 17767742 184340323 ZP,N 38103145 323876732 [],UXh,N 9201428 95464815 [BC,Bg],N 21435633 182202880 [BP,Bg],N 63948634 603515233 [],N 59351643 504488965 [],Uid,N AD 27205684 [],R,N An AJh ZO,N Ak 5421374 Zb,Uhb,Uhb,USh,Uc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d91 : ¬Viable cfg r91 :=
  close_chunk cfg r91 l91 [r90] (by decide +kernel)
    (closed_cons d90 (closed_nil _))
def r92 : St := ⟨Ae,[73,127,Aj,Am,Aa,AZb,Ae],0,⟨5422999523947349782742056010527921016955469824000,2715842699639943638790233253688709810076877436529⟩⟩
def l92 : List Step := [
N Ae 8388584 [Bk,Ba],N An 12694393 Zb,Uhe,UNb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d92 : ¬Viable cfg r92 :=
  close_chunk cfg r92 l92 [] (by decide +kernel)
    (closed_nil _)
def r93 : St := ⟨Ac,[73,127,Aj,Am,AZb,Ab,Ac],0,⟨21691873972943920665552539684742292236530614272000,10863316407786130336955415044238406466522554750683⟩⟩
def l93 : List Step := [
Ur
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d93 : ¬Viable cfg r93 :=
  close_chunk cfg r93 l93 [] (by decide +kernel)
    (closed_nil _)
def r94 : St := ⟨Ab,[73,127,Aj,Am,Aa,AZb,Ab],0,⟨5171785228269392320181557057992970469376000,2590036840200866929427167449179704045475973⟩⟩
def l94 : List Step := [
N Ab Adi [Bm,Bh,Bk,Ba],N Al 8387576 [Bh,Bk,Bj,Ba],N 1394381 19695631 [Bk,Bj,Ba,BC],N 4447990 62827858 [Bn,Br,Bb],N Ax 87337423 Zfb,N AA 95714594 Zh,UJb,UVf,ULb,UE,N AA 62422561 Zh,UQd,N Ag ADh Za,Ul,N 4162021 58788546 [Ba,BC,Br,BQ,Bb],N 541296036 7645806508 [Bwc,BT,Be,Bx,BNd],N 4663977200 57133720700 [Bzc,Bte],N 11787807701 144400644337 [Bte,⟨61739892727,3,0,[AQc]⟩,Bkc],N 40444044214 419606958720 [⟨61739892727,3,0,[AQc]⟩,Bkc],N 117253414428 1216504174690 [Bkc],N 798389534135 8283291416650 [⟨4225734261493,1,0,[127,AHf]⟩],N 4225734261493 7923251740299 [],Ubh,N 61739892727 177502191589 [Bkc],N AMc 188977074174 [],N AMc 146027739134 [],N AHf 66546996244 [],N Alb 10603170170 [Be,Bx,BNd,Bzc],N Ai 18253610999 [Bx,BNd,Bzc,Bte],N AJ 24769462265 [BNd,Bzc,Bte],N ANe 30614637793 [Bzc],N AQc 41481490426 [],N AQc 29422917628 [Bte],N AHf 28074514039 [],N AHf 21835733142 [],N ANe 19899514565 [Bzc],N AQc 25081831420 [],N AQc 20740745212 [Bte],N AHf 18716342693 [],N AHf AHf [],N AJ 12251561980 [BNd,Bzc],N ANe 13164294250 [Bzc],N AQc 14952630270 [],N AQc 13987944446 [],N ANe 10408976849 [Bzc],N AQc 11093886974 [],N AQc 11093886974 [],N Ai 12482248697 [Bx,BNd,Bzc],N AJ 14648606716 [BNd,Bzc],N ANe 15001172518 [Bzc],N AQc 17846687741 [],N AQc 16399659005 [],N ANe 12245855117 [Bzc],N AQc 13505601534 [],N AQc 12540915710 [],N AJ 9055502333 [BNd,Bzc],N ANe 8265952204 [Bzc],N AQc 8682172414 [],N AQc 9164515326 [],N ANe 7041366692 [],N AD 72548491 [BP,Bb,Bc],N Aeb 86655139 ZM,UVf,ULb,UA,N Ag AFf Za,Um,Ul,N AA 56180305 ZY,N AQ 48651286 [],Uvb,UOh,Uvb,N Ac Alh ZK,N AD 29220920 [],Uzf,N An 12694393 [Bj,Ba],N Ao 21755264 [Ba,Bn,Bd],N Ac 31719174 ZX,N Ax 37575402 ZN,N Ah Aoi Zv,N Af Aog Zh,Udb,Uqb,Uh,ULc,Uh,N Ax 21326579 Zg,Ubf,UH,Uhe,N Ao 12188190 Zb,Uhe,UNb,R,N An 6601084 Zb,ULd,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d94 : ¬Viable cfg r94 :=
  close_chunk cfg r94 l94 [r92,r93] (by decide +kernel)
    (closed_cons d92 (closed_cons d93 (closed_nil _)))
def r95 : St := ⟨AZb,[73,127,Aj,Am,Aa,AZb],0,⟨9864397484339508667338480106340352000,4940112648608237338379871042348377979⟩⟩
def l95 : List Step := [
N AZb 2664308 [Bz,Bf,Bm,Bk],N 1395065 17089546 [Bk,Ba,BC],N 4454966 54573333 [Bn,Br,Bb],N Ax 80228563 Zfb,N AA 76987825 Zh,Uec,UPd,UX,Uo,N AA 49938049 Zh,Ujb,Udf,N Ac Ack ZK,N AD 23175212 [],UC,R,N Al 3407452 ZS,N An 3935262 Zj,UWf,Uc,N Ao 3931674 [],N An 2919710 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d95 : ¬Viable cfg r95 :=
  close_chunk cfg r95 l95 [r94] (by decide +kernel)
    (closed_cons d94 (closed_nil _))
def r96 : St := ⟨AY,[127,Aj,Aa,Aq,Ab,AY],1,⟨8506871888256745115623008724174015058738673457142169600,4260243307797506658517867890457818390084810365178662733⟩⟩
def l96 : List Step := [
N AY 32451626 [Ba,BN,Bmc,BL,BC,Bd,BDb],N 5009516 70759413 [BN,Bmc,BL,BC,Bd,BDb,Bg],N 372747432 4566156042 [Be,Bx],N Ai AJg Zp,UDi,Umd,N ABc 104540356 ZN,N 24527051 254468153 Zd,N 91168079 1031338893 [],N Af Aai [],N AN 117693428 [Bd,Bg,BV],N 22780645 300419755 [Bg,BV],N 70950391 935658280 [BV,BK],N 480871174 5890671881 [BK,BO,Be,BIc],N 6396156808 78352920898 [],N Aib 11139983433 [Be,BIc],N Ai 22280142837 [BIc],N 3256210462 45993972775 [],N Aqd 16646142193 [],N Ai 8724152315 [BIc],N Aqd 11985222379 [],N Aqd 7157841142 [],N AV 1104920573 [BO],Uti,N Ahb 410951635 [],N Af AOj ZI,UOf,N Ahb 130047985 [],N AD 93708467 [Bd,BDb,BP,Bg],N Ah ABk [BDb,BP,Bg],N 33005395 342430972 Zd,N 2018087197 20937654668 [Be,⟨AFj,9,0,[AD]⟩],N 33492489763 410282999596 [⟨132070498303,13,0,[AD]⟩],N 132070498303 594317242363 [],N AFj 26826819964 [],N Aeb 274072070 Zd,N 58236032 767987672 [Bpe],N ADf ADf [],N Af 268433336 [],N Ahc 112707724 [BP,Bg],N Aeb 173310279 Zd,N 34380163 356694190 [],N Af 180353647 [],N Aeb 116883677 Zd,N Af AOj [],UXf,N Ah 104857393 [BDb,Bg],N Ahc 140229377 Zd,Uie,Uid,N Ahc 79943851 Zd,UYf,N Af Ath [],N AU 52681749 [BVb,Bd,Br],N Ayc 86321894 [Bd,Br,Bc],N Ah ABk ZP,N AA 193509941 [],UMb,N AA 95714594 [],UE,N Ah Ani ZP,N AA 66584066 [],Ueb,N AA 45776545 [],N ABc 30858297 Zg,Uwc,N AN 35763196 Zg,N Ah Arj [],N AD 32243774 [Bd,BDb,BP],N Ah AHe [BDb,BP],N Ahc 36695538 [BP],N Aeb 38289480 [],N Aeb 40304716 [],N Ahc 28832208 [],N Aeb Aeb [],N Ah AHe [BDb,Br],N Ahc 36695538 [Br],Uu,Uu,N Ahc 30142763 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d96 : ¬Viable cfg r96 :=
  close_chunk cfg r96 l96 [] (by decide +kernel)
    (closed_nil _)
def r97 : St := ⟨AD,[Aa,Aq,Abb,Ab,AD],1,⟨39884683873601389408727894061670839882724492042253107200,19974263003341091731789709194423786295537793656235471237⟩⟩
def l97 : List Step := [
N AD Atk Zg,UI
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d97 : ¬Viable cfg r97 :=
  close_chunk cfg r97 l97 [] (by decide +kernel)
    (closed_nil _)
def r98 : St := ⟨Ah,[127,Aj,Aa,Aq,Abb,Ah],1,⟨41505850935649922190619304922919637461009977510042009600,20786144059760691003728215479467784523804790815547931333⟩⟩
def l98 : List Step := [
Uxb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d98 : ¬Viable cfg r98 :=
  close_chunk cfg r98 l98 [] (by decide +kernel)
    (closed_nil _)
def r99 : St := ⟨Ab,[127,Aj,Aa,Aq,Abb,Ab],1,⟨2473946219797668201685056617541992593096074854400,1238953169895130249442246381854914768695363865051⟩⟩
def l99 : List Step := [
N 1372009 19379627 [Bk,BG,Ba,BN,Bad,Bmc,BL,BC,Bd],N 4228066 59721432 [Bad,BL,Bn,Bd,BDb,Br],N Acd 105306622 [Bn,Bd,Br,Bc],N 17051807 208884635 ZP,N 34955757 362665978 [Bmf],N AVi 395437112 [],N Ad ACk [Bmf],N AVi 292279604 [],N Ah 205520491 ZP,N AA 345404842 [Bmf],N AVi 361051276 [],N Ad 268433404 [],N AA 114441363 [],ULb,N AN 88432631 [Bn,Bd,Bc,BV],N Ax 168581538 [Bd,Bc,BV],N 51951708 685113149 [Bc,BV],N 230024126 2817795543 [BE,Be],N AS 5066680490 Zc,UZf,UAb,N 138238986 1952625677 [],N Ad Awf ZI,UEi,UFi,N Ah ABk [Bc,BV],N Ad Awf ZI,UEi,UFi,N Ad AMe ZI,N Ahb 93634549 [],N Ahb 88432630 [],N Ax 87337423 [Bd,BDb,Br,Bc],N Ah 126877446 [BDb,Br,Bc],N Ahc 197893795 ZP,N AA 282982280 [],UVc,N AA 149814148 [],Uzc,N Ahc 103533839 ZP,N AA 108199107 [],UCc,N AA 89472338 [],Um,N Ah Amk [BDb,Br,Bc],N Ahc 94359955 ZP,N AA 101956850 [],UCc,N AA ADk [],Um,N Ahc 64217191 [Br],N AA 64503313 [],N AA 58261057 [],R,N Ac Alh [BN,Bad,Bmc,BL,BC,Bd,BDb],N AU 43160951 [BVb,Bd,Bg],N Ayc 63471981 ZN,N Ah AEk Zd,UXf,Upc,N Ah AKg Zd,UQf,UBb,N Acd 32773999 [BC,Bd],N AD 32243774 [Bd,BP],N Ah Aoi [BP,Bg],N Aeb 42319951 Zd,Uic,USd,N Aeb Aeb [],N Ah AHe Zd,Uw,N ABc 27079730 Zg,Uxc,N AN 31861756 Zg,N Ah AHe Zd,Uk,N AD 28213302 [Bd,BDb],N Ah Aah [BDb,BP],N Ahc 27521653 [],N Aeb 34259008 Zd,UP,N Ahc 22279433 [],N Ah Aah [BDb],N Ahc 30142763 [],N Ahc 26211098 [],N AU 22849915 [BVb,Bd],N Ayc 29197111 Zg,Uag,UU,N Acd 19879311 [BC,Bd],N AD Atk Zg,UI,UH,N ABc 15114268 [],N AN 18856958 Zg,Uxb,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d99 : ¬Viable cfg r99 :=
  close_chunk cfg r99 l99 [r96,r97,r98] (by decide +kernel)
    (closed_cons d96 (closed_cons d97 (closed_cons d98 (closed_nil _))))
def r100 : St := ⟨Abb,[127,Aj,Aa,Aq,Abb],1,⟨4718677939982735064859498248180375276748800,2363120142012161753852844685935212524238373⟩⟩
def l100 : List Step := [
N Abb 4862372 [BF,Bf,Bs,Bk,BG,Ba],N 1372461 16812647 [Bk,BG,Ba,BN,Bad,Bmc,BL,BC],N 4232363 51846446 [Bad,BL,Bn,Br],N Acd 89188261 [Bn,Br,Bc],N 17121918 177639899 ZP,N 35251666 299639161 [Bmf],N AVi 309472522 [],UVc,N AA 95714594 [],UE,N AN 74127352 [Bn,Bc],N Ax 129990584 [Bc,BV],N Ad AGd ZI,UOf,N Ahb 150855663 [],Ue,N Ax 73119703 ZP,N AA 70745569 [],Ul,N AA 45776545 [],N AY 27508664 [Ba,BN,Bmc,BL,BC],N 5015550 61440487 [BN,Bmc,BL,BC,Bg],N 409392372 4247445859 [BJc,Be],N Ard 3994564018 Zc,UZf,N Ai AWj Zp,Ubg,N ABc 85647521 Zd,UXf,N AN 98186230 [Bg,BV],N Af Aai ZI,N Ahb 166461422 [],UGi,N AD 79601816 [BP,Bg],N Aeb 98746554 Zd,Uid,URf,Ujd,N AU 43160951 [BVb,Br],N Ayc 72358058 ZP,N AA 76987825 [],Ue,Usi,N ABc 25190447 [],N AN 29911036 [],N AD 26198066 [],N Ac Ack [BN,Bad,Bmc,BL,BC],N AU 36179032 [BVb,Bg],N Ayc 54585903 Zd,UKc,Uh,N Acd 27938491 ZK,N AD 24182830 [],N ABc 21411880 [],N AN 26009597 [],N AD 22167594 [],N AU 19358956 [BVb],N Ayc 23484632 [],N Acd 16655639 ZK,UC,N ABc 11965462 [],N AN 14955518 [],UC,R,N Ap 6471674 [Bk,BG,Ba],N An 9139963 ZR,N AY 11175394 [Ba,Bu],N Ac Atj Zt,UTd,Udc,N Ac Akg Zt,Udc,N AY 7951722 Zb,Ufb,ULd,N An AJh ZR,N AY 6447343 Zb,ULd,Uhb,Ucg,N Ac APd [BN],UW,Uc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d100 : ¬Viable cfg r100 :=
  close_chunk cfg r100 l100 [r99] (by decide +kernel)
    (closed_cons d99 (closed_nil _))
def r101 : St := ⟨Asb,[73,127,Aj,Aa,Au,Ab,Asb],0,⟨2842514049829639934298616438709256857288790251667456000,1423531159036894098694492091010278500381039555526724783⟩⟩
def l101 : List Step := [
N 11584516 174491772 [BC,Bd,Br,BQ,Bb,Bc,Bub],N 41161350 542815302 Za,N 106458177 1503721750 [BE,Bbc],N AS 1845479648 [Bbc],N Asc 1684009842 [],Udg,N 37428859 563772188 [Bb,Bc,Bub,Bdb,BK],N 1696964093 23969617813 [BJc,Be,Bx,BJe],N 8340299990 102168674877 [Bed],N AMd 111668297726 [],N 8088888967 133466667955 [BJe,Bed],N 158894113980 2244379359967 [Bhf,⟨Agl,5,0,[Aj,Ah]⟩],N 376639952732 5320039332339 [⟨Agl,5,0,[Aj,Ah]⟩],N Agl 5723737306642 [],N Agl Agl [],N AMd 158912577533 [],N AJ 40217083894 [],N AUg 26100954652 [],N 84630460 1354087360 [Bdb,BK,BE],N Avb 1632882682 [BK,BE],N AV ALh [BE,Be],N AS 2650779859 Zc,Uab,Ucd,N AS 2147467228 [],N AV 1592385532 Zs,N AS 2046804701 [],N AS 1644154595 [],N 76206219 862082851 [],N Avb 531636222 [BK],Uxf,Uxf,N AA 222640470 ZY,N AQ 384576837 ZA,N Aqb 699651827 [],N Ag 432963572 [],N AQ 215455697 [Bc,BX],N Ad ACk ZA,N Aqb 430911390 [],N Aqb 268740437 [],N Ag Azj Za,UCd,N Ad AZh [Bub],N AMb 183890282 [],N AMb 137917711 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d101 : ¬Viable cfg r101 :=
  close_chunk cfg r101 l101 [] (by decide +kernel)
    (closed_nil _)
def r102 : St := ⟨Av,[73,127,Aj,Au,Ae,Av],1,⟨38151213916378106235408718521464314533679835509522418997657600,19106130053889798028831744827949842544676087308469917792718151⟩⟩
def l102 : List Step := [
N Av 136412131 [BC,BQ,Bb,Bub,BW],N 20337293 249131839 [BP,Bb,BW],N 55075149 726303527 [BW,Bkd,Bwc],N 160358018 1964385720 ZW,N 3628914488 37649987813 [Bnc,⟨24494664841,1,0,[73,Add]⟩],N 30057422391 311845757306 [Bhf],N AGj 309198127102 [],N 24494664841 32149247603 [],N AKd 669777918 [],Uxh,N 43397719 572307418 ZG,N 89914132 1017153618 ZW,N 193751871 2191818040 Zc,Ud,N Adb 288357571 ZW,N Add 335543354 [],N AQ 148270588 [BX,BW],N Aqb 185338232 ZG,N Adb 178257407 ZW,N Add 178257406 [],N Adb 136314488 [],N Ag Ark ZG,N Adb 167771678 ZW,N Add Add [],N AMb 96542398 ZG,Ug,N Adb 120585893 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d102 : ¬Viable cfg r102 :=
  close_chunk cfg r102 l102 [] (by decide +kernel)
    (closed_nil _)
def r103 : St := ⟨AD,[23,73,Aa,Au,Ae,AD],1,⟨51007004652298405343151305169366658802975232469669058602598400,25544311304263780909436492067652502877262606132478836564212627⟩⟩
def l103 : List Step := [
N AD 107815118 [BMd,BP,Bb,Bv,Byb,Bc,BW],N Aye 103628005 [BP,Bb],N Aeb 159203628 Zh,N Ag Axj [],Ueg,N Aeb 145096978 [Bb,Bv,Byb,Bc,BW],N Ag ACg [Bv,Byb,Bc,BW],N AE 238127383 [Bc,BW],N Ad Ang ZG,N Adb 414186329 ZW,N Add 513800760 [],N Adb 256900381 ZW,N Add 272628974 [],N ATb 218562556 Za,N Ad ACk [],N Ad Abi [BW,Bjf],N Adb 256900381 ZW,N Add 293600434 [],N AEg AEg [],N Adb 193986002 ZW,N Add 209714596 [],N AE 156742075 [Bc,BW],N Ad Awf ZG,N Adb 193986002 ZW,N Add 199228866 [],N Adb 146800218 [],N ATb 150732797 Za,UMb,N Ad AGd ZG,N Adb 167771678 ZW,N Add Add [],N Adb 131071623 [],N Ag Ayi [Bv,Byb,Bc,BW],N AE 147699263 [Bc,BW],N Ad AZf ZG,N Adb 178257407 ZW,N Add 178257406 [],N Adb 136314488 [],Uni,UT,N Ad AGd ZG,N Adb 152043083 [],N Adb 125828758 [],N AE 111528015 [Bc,BW],N Ad Aph ZG,N Adb 110100163 [],N Adb 94371568 [],N ATb 105512958 Za,UOc,N Ad ARf ZG,N Adb 104857298 [],N Adb 94371568 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d103 : ¬Viable cfg r103 :=
  close_chunk cfg r103 l103 [] (by decide +kernel)
    (closed_nil _)
def r104 : St := ⟨Aye,[73,127,Aj,Au,Ae,Aye],0,⟨95378034790945265588521796303660786334199588773806047494144000,47765327511398327136258410350931166395807459999386212829923909⟩⟩
def l104 : List Step := [
N Aye 75365822 [BQ,Bb,Bub],N AQ 78768749 ZA,Ufg,Uec,UOb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d104 : ¬Viable cfg r104 :=
  close_chunk cfg r104 l104 [] (by decide +kernel)
    (closed_nil _)
def r105 : St := ⟨AA,[23,73,Aj,Au,Ae,AA],1,⟨105330525377826510693411027222303650995159545863246678537011200,52749535764878071328854352181014874891656394380415133705959693⟩⟩
def l105 : List Step := [
N AA 89472338 [BQ,Bb,Bv,Byb,BW],N AQ 92669117 [Bv,Byb,BX,BW],N AE 87413849 [BX,BW],Ugg,Ug,Ug,N ATb 79134718 ZA,UUf,Ugg,Ug,Ug,N Ag AJd [Bv,Byb,BW],N AE 111528015 ZG,Ug,N ATb 97976318 [],N Adb 89128703 [],N AE 84399579 ZG,Ug,N ATb 79134718 [],Ug
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d105 : ¬Viable cfg r105 :=
  close_chunk cfg r105 l105 [] (by decide +kernel)
    (closed_nil _)
def r106 : St := ⟨AQ,[23,127,Aa,Au,Ae,AQ],1,⟨117275947704497120946458118972087121027313132922388701668966400,58731804427394846870985440902919310581996673864465167677513587⟩⟩
def l106 : List Step := [
N AQ 85718933 [Bv,Byb,Bc,BX,BW],N AE 81385308 [Bc,BX],N Ad Aae [BX,BW],Ugg,Ug,Ug,UUf,N ATb 75366398 [Bc,BX],N Ad ARd ZA,Ufg,Ufg,N Ad Aae [BX,BW],Ugg,Ug,Ug,N Aqb 88035660 ZG,Ug,Ug
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d106 : ¬Viable cfg r106 :=
  close_chunk cfg r106 l106 [] (by decide +kernel)
    (closed_nil _)
def r107 : St := ⟨Ag,[23,127,Aj,Aa,Au,Ae,Ag],1,⟨121089559313743435189486376432989374269693620481498392245043200,60641661492060308127319325457657766651573596908867030195370483⟩⟩
def l107 : List Step := [
N Ag AJd [Bkb,Bv,Byb,Bc,BW],N AFb 81113247 Za,N Ad Aae ZG,Ug,N AE 96456662 [Bc,BW],N Ad Agh ZG,Ug,Ug,N ATb 90439678 Za,UX,N Ad Agh ZG,N Adb 89128703 [],Ug
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d107 : ¬Viable cfg r107 :=
  close_chunk cfg r107 l107 [] (by decide +kernel)
    (closed_nil _)
def r108 : St := ⟨AE,[73,127,Aj,Aa,Ae,AE],1,⟨152586518073850411066003874480552863937561909580588780198297600,76415341501219760255842517871364518417916794881382010698483951⟩⟩
def l108 : List Step := [
N AE 81385308 [Bc,Bub],N Ad AHd [Bub],UOb,UOb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d108 : ¬Viable cfg r108 :=
  close_chunk cfg r108 l108 [] (by decide +kernel)
    (closed_nil _)
def r109 : St := ⟨ATb,[73,127,Aj,Aa,Au,Ae,ATb],0,⟨190757524946308151325903195750599699191983100758524864495616000,95531385453887708663544325746578449943647211135748331318016499⟩⟩
def l109 : List Step := [
N ATb 75366398 [Bc,Bub],N Ad ARd [Bub],UOb,UOb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d109 : ¬Viable cfg r109 :=
  close_chunk cfg r109 l109 [] (by decide +kernel)
    (closed_nil _)
def r110 : St := ⟨Ad,[23,73,127,Aj,Au,Ae,Ad],1,⟨212319799186799895570970259597714446100479084574733462247833600,106329774489785321399260726854414741222032438976476033123344371⟩⟩
def l110 : List Step := [
N Ad Aae [Bub,BW],UOb,Ug
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d110 : ¬Viable cfg r110 :=
  close_chunk cfg r110 l110 [] (by decide +kernel)
    (closed_nil _)
def r111 : St := ⟨Ae,[23,73,127,Aj,Aa,Au,Ae],1,⟨3163835690478584477398137561144616486789588940803276800,1584449221376119365520704373356078161152140945565419021⟩⟩
def l111 : List Step := [
N 5151264 84995856 [Bmc,BL,Bq,Bse,BC,BHc,BMd,Br,BQ,Bb,Bkb,Bv,Byb,Bc,Bub,BW],N 10539284 129106229 [Bq,Bb,Bv,Bc],N 83652178 946315263 [Bwc],N AOc 803731202 [],N Ag ACh [Bv,Bc],N AE 217027489 Za,UCd,N Ad 230684956 [],N AE 138656451 Za,UMb,UR,N AN 146954225 [Bq,BQ,Bb,Bv,Bc,BV,Bld],N 66313591 874510480 [BV,BK,Bwc],N 326256934 3996647441 [BK,Bwc,BT,Be,BIc],N 875768872 10728168682 [BT,Be,BIc,Bsb],N Alb 18253558775 [Be,BIc,Bsb],N 4749919695 67092615691 [],N 3325255262 40734376959 [Bsb],N 16576353921 203060335532 [],N AXb 27818000323 [],N Ai 22280142837 [BIc,Bsb],N 3325240531 46969022500 [Bsb],N 16575987854 234135828437 [],N AXb 33277607864 [],N Aqd 16646142193 [Bsb],N AXb 24178261963 [],N AXb 13519028194 [],N 698294616 7244806641 [Be,BIc],N Ai 12482248697 [BIc],N Aqd 21307062008 [],N Aqd 9654762472 [],N Alb 4966041725 [Be,BIc],N Ai AJg [BIc],N Aqd 8156609674 [],N Aqd 5659688345 [],N Ai Adf [BIc],N Aqd 6658456877 [],N Aqd 4327996970 [],N AV 974929918 [Bwc],N AOc 880277031 [],N AOc 765458288 [],N AQ 183021506 [Bv,Bc,BX,BV],N AE 217027489 [Bc,BX,BV],N Ad ACk [BX,BV],N Aqb 495779771 ZI,N 101098169 1143673036 Zs,N AS 1442829543 [],UZh,N Aqb 282640804 ZI,UZh,N Ahb 270499810 [],N Ad 218102140 [BX,BV],N Aqb 296541172 ZI,N Ahb 410951635 [],N Ahb 286105568 [],N Aqb 213138967 ZI,N Ahb 270499810 [],UOf,N Ag ACg [Bv,Bc,BV],N AE 259227278 [Bc,BV],N Ad 360707386 ZI,N Ahb 520191943 [BK],N AV AV [],N Ahb 317317085 [],N Ad 255850588 ZI,N Ahb 332922844 [],UEi,N AE 165784887 [Bc,BV],N Ad AZh ZI,N Ahb 254894051 [],UFi,N Ad AZf [BV,Bld],N Ahb 208076777 [Bld],N Akd 153193637 [],N Akd 126551265 [],N Ahb 166461422 [Bld],N Akd 113230079 [],UHi,R,N ALe 97627862 Zfb,N AA 108199107 Zh,N Ag ALi [],N Ag 124387324 Za,UR,UNd,R,N APc 80385916 [BQ,Bb,Bc],N AQ 78768749 [Bc,BX],N Ad ARd ZA,UUf,Ufg,N Ag AYf Za,UX,Uo,R,R,R,R,N AFb 69525640 Za,Ueb,R,R,R,UOb,Ug
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d111 : ¬Viable cfg r111 :=
  close_chunk cfg r111 l111 [r102,r103,r104,r105,r106,r107,r108,r109,r110] (by decide +kernel)
    (closed_cons d102 (closed_cons d103 (closed_cons d104 (closed_cons d105 (closed_cons d106 (closed_cons d107 (closed_cons d108 (closed_cons d109 (closed_cons d110 (closed_nil _))))))))))
def r112 : St := ⟨AD,[23,73,Au,Ab,Ap,Ac,AD],0,⟨267422074338384044668835478461441463363256811708467586677440774144000,133924986134074688578444216101436351630686571267196382909913111064751⟩⟩
def l112 : List Step := [
N AD 182378846 [Bd,BP,Bg,Bb,Bv],N 40304303 607083563 Zy,N 245305738 3004995290 [Be,Bfd],N Ai Agi [Bfd],N Ayd 4194300798 [],N Ayd 3019896574 [],N Aeb 274072070 [Bg,Bb,Bv],N 42373403 638249382 Zy,N 349039085 4275728791 [BO,Bbc,Be,Bfd,Bnc],N Aib 6241075055 [Bbc,Be,Bfd,Bnc,Bhb],N Asc 9262054134 [Be,Bfd,Bnc],N Ai 20266876918 [Bfd,Bnc],N 3584427541 43909237377 [Bnc],N 27255582791 333880889189 [⟨85899280351,5,0,[Ayd]⟩,BBd],N 85899280351 499289567039 [BBd,⟨Apl,1,0,[85899280351]⟩],N Ape 839558786039 [⟨Apl,1,0,[85899280351]⟩],N Apl 1374388485608 [],N Apl 654982012672 [],N Ape 487684883066 [],N AKc 29406320968 [],N Ayd 14428394746 [Bnc],N AKc 20378064530 [],N AKc 11865708460 [],N Ai AYg [Bfd,Bnc,Bhb],N Ayd 13253990522 [Bnc,Bhb],N AKc 16508811772 ZZ,N AGb 18677200084 [],N AGb 14084445964 [],N AKc 11865708460 ZZ,N AGb 12247344317 [],N AGb 9491691846 [],N Ayd 7717513468 [Bnc,Bhb],N AKc 9544156805 ZZ,N AGb 8879324630 [],UAi,N AKc 6964654966 ZZ,N AGb 5817488550 [],N AGb 5511304942 [],N Asc 4898937724 [Be,Bfd,Bnc],N Ai AVk [Bfd,Bnc],N Ayd 10234093948 [Bnc],N AKc 12639559012 [],N AKc 9544156805 [],N Ayd 6207565181 [Bnc],N AKc 6964654966 [],N AKc 5159003678 [],N Ai AWj [Bfd,Bnc,Bcd,Bhb],N Ayd 7214197372 [Bnc,Bcd,Bhb],N AKc 7996455702 [Bcd,Bhb],N Awd 7348362571 [],N AGb 7348406590 [],N Awd 6429817249 [],N AGb 6429855766 [],N AKc 6448754598 [Bcd,Bhb],N Awd 5511271928 [],N AGb 5511304942 [],N Awd 5205090154 [],N AGb 5205121334 [],N Ayd 4865388926 [Bnc],N AKc 4901053494 [Bcd,Bhb],N Awd Awd [],N AGb AGb [],N AKc 4385153126 [],N Ag 540606449 Zy,N 152916838 2159950336 Zc,Ucd,N AE 385826648 [],N Af 268433336 [Bb,Bv],N Ag 540606449 Zy,N 129020860 1822419647 [BO],Uxi,N AE 364726753 [],N Ag Axj Zy,N AE 343626858 [],N AE 192913324 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d112 : ¬Viable cfg r112 :=
  close_chunk cfg r112 l112 [] (by decide +kernel)
    (closed_nil _)
def r113 : St := ⟨Af,[23,73,127,Aj,Au,Ab,Ap,Af],0,⟨556580296877054789323533943955918089981555763643209060001496694784000,278735445187987391986689264553937407109154129225500033212934099101191⟩⟩
def l113 : List Step := [
N Af Aai [BQ,Bb,Bkb,Bv,Bub,Bld],N AQ 166804411 [Bv,BX],N AE 183870511 ZA,N Aqb 227039334 [],N Aqb 199238599 [],N Ag ACh [Bkb,Bv],N AFb 176711002 [],N AE 217027489 [],N AFb 133257477 [],N AE 147699263 [Bub],N AMb 119528683 [],N AMb 114931426 [],UHi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d113 : ¬Viable cfg r113 :=
  close_chunk cfg r113 l113 [] (by decide +kernel)
    (closed_nil _)
def r114 : St := ⟨Ag,[23,127,Aj,Au,Ab,Ap,Ac,Ag],0,⟨634854396041130955805387825495762791671611207861117813752816730112000,317935119789893183079662621817610048935174564112783218777548275073679⟩⟩
def l114 : List Step := [
N Ag Ayi [Bkb,Bv],N AFb 124566772 [],N AE 147699263 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d114 : ¬Viable cfg r114 :=
  close_chunk cfg r114 l114 [] (by decide +kernel)
    (closed_nil _)
def r115 : St := ⟨AFb,[73,Au,Ab,Ap,Ac,AFb],0,⟨768838463722854128422902000576644207169363333661844311697642225664000,385034350711144487335937313788506904396766264482593349074458543888171⟩⟩
def l115 : List Step := [
N AFb 98494657 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d115 : ¬Viable cfg r115 :=
  close_chunk cfg r115 l115 [] (by decide +kernel)
    (closed_nil _)
def r116 : St := ⟨AE,[73,127,Aj,Ab,Ap,Ac,AE],0,⟨799988226274755540405157727718816065069363223236475900435382665216000,400634154081626081331740330345672435359281560299327032684327380639163⟩⟩
def l116 : List Step := [
N AE 120570827 [Bub],N AMb 78153370 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d116 : ¬Viable cfg r116 :=
  close_chunk cfg r116 l116 [] (by decide +kernel)
    (closed_nil _)
def r117 : St := ⟨AMb,[23,Au,Ab,Ap,Ac,AMb],0,⟨1220113214168877203801561870480326676594859203419883364215823532032000,611032778830507306217681101706870401886237988376450618622549433429249⟩⟩
def l117 : List Step := [
N AMb 87347884 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d117 : ¬Viable cfg r117 :=
  close_chunk cfg r117 l117 [] (by decide +kernel)
    (closed_nil _)
def r118 : St := ⟨Akd,[127,Au,Ab,Ap,Ac,Akd],0,⟨1767723081945459885822735308412441799161055853773689283588279762944000,885275840774126054939447185558812808726043133643974706866820705339551⟩⟩
def l118 : List Step := [
UHi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d118 : ¬Viable cfg r118 :=
  close_chunk cfg r118 l118 [] (by decide +kernel)
    (closed_nil _)
def r119 : St := ⟨Ac,[23,73,127,Aj,Au,Ab,Ap,Ac],0,⟨16587515949644610151666819572338020420639121901136367321088000,8307029204092218769331667943177889265114348665711177786441073⟩⟩
def l119 : List Step := [
N 6828572 112671438 [Bu,BC,Bd,Bg,BQ,Bb,Bkb,Bv,Bub,Bld],N 19578676 323048154 [Bg,BQ,Bb,Bkb,Bv,Bub,Bld,Bdb],N 47007023 866691986 [Bv,Bub,Bld,Bdb,BK,BQf],N 1856265374 26219748407 [Be,Bx,Bcd,Bhb,Bdd],N 13688356521 225857882596 [BOe,⟨97978857343,7,0,[73,AG]⟩,BBd],N Afh 263066521084 [BBd],N Ape 321007771132 [⟨313532612461,1,0,[73,Ai]⟩],N 313532612461 313532612461 [],N 97978857343 226576107605 [BBd],N Ape 283968412924 [],N Ape 265448733820 [],N AJ 48207233012 [Bcd,Bhb],N 10007504344 122591928214 [BOe,BBd],N Afh 134217612798 [BBd],N Ape 141984206462 [],N Ape 129637753726 [],N 10007381884 122590428079 [BOe,BBd],N Afh 134217612798 [BBd],N Ape 141984206462 [],N Ape 129637753726 [],N Awd 37047994631 [],N AGb 37048216560 [Bdd],N Axd 49538533298 [],N Axd 29296982058 [],N 130236256 1839587116 [BO],Uxi,N Akd 1105658427 [BO],Uri,N Avb 873402364 [BK],N AV 909934590 [],N AV 877436926 [],N ARi ARi [],N 41496753 625044842 [Bv,BX],N 297303163 3641963746 Zc,N Ai Are Zp,Uwf,N 94255873 1508093968 [],N 40083517 739039844 [Bkb,Bv,BK],N 296460042 3631635514 Zc,Usb,N 237348742 3352550980 [BK,Be],N AV 6369542131 [Be,Bsb,Bx],N Ai AYg [Bsb,Bx],N AXb 10399252457 Zp,N AJ 12251561980 [],Uvh,N AXb 6759514097 Zp,N AJ 7723810814 [],Ubg,N Ai 4294967294 Zp,Umd,UNh,N AFb 437432154 [],N AE 500368933 [Bub,Bdb],N AMb 694185816 [],N Avb 455688190 [],N AMb 331002508 [],N Akd 306387274 [],Ufd,R,N Ah 189791882 [Bg,BQ,Bb,Bkb,Bv,Bub,Bld],N Af 285210419 [BQ,Bb,Bkb,Bv,Bub,Bld],N AQ 488829594 [Bv,BX],N 107252851 1514946520 [BO],N Aib 1543491680 [],N Aqb 908157339 [],N Ag 540606449 [Bkb,Bv,BK],N 107142926 1513393829 [BO],N Aib 1543491680 [],N 98295545 1572728720 [BK,BO],N AV 1982357500 [BO],N Aib 2281683353 Zc,UD,N Aib 1677708348 [],Uxf,N AFb 350525104 [],N AE 409940813 [Bub,Bdb],N AMb 459725706 [],N Avb 360753150 [],N AMb 294224452 [],N Akd 266423717 [],N AQ 247889888 [Bv,BX],N AE 322526963 ZA,N Aqb 495779771 [],N Aqb 333608818 [],N Ag 272695288 [Bkb,Bv],N AFb 330246792 [],N AE 364726753 [],N AFb 188298609 [],N AE 217027489 [Bub],N AMb 197682053 [],N AMb 170098510 [],N Akd 153193637 [],R,N AQ 120469852 [Bv,BX],N AE 129613639 ZA,N Aqb 143637130 [],N Aqb 134370218 [],R,R,R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d119 : ¬Viable cfg r119 :=
  close_chunk cfg r119 l119 [r112,r113,r114,r115,r116,r117,r118] (by decide +kernel)
    (closed_cons d112 (closed_cons d113 (closed_cons d114 (closed_cons d115 (closed_cons d116 (closed_cons d117 (closed_cons d118 (closed_nil _))))))))
def r120 : St := ⟨AG,[23,73,127,Aj,Aa,Au,Ab,AG],0,⟨41469074619866777878750032583552650448458639247307867947008000,20767718581808182411851381674394786493186073726716668566564313⟩⟩
def l120 : List Step := [
N AG 56360911 [Bq,BC,Bd,Br,BQ,Bb,Bkb,Bv],N Av 70090210 [BC,Bd,BQ,Bb],N AD 86655142 [Bd,BP,Bb],N Ah ABk [BP,Bb],N Aeb 229736882 Zh,N Ag 468844531 [],UZd,N Aeb 110837969 Zh,Ueg,Utb,N Ah Asi [BQ,Bb,Bub],N AQ 106569484 ZA,N Aqb 111202939 [],UJb,UOb,N AQ 67185110 [],Uad,N AD 64487548 [Bd,BP,Bb,Bv],N Ah AEk [BP,Bb,Bv,Bc],N Aeb 104792262 [Bb,Bv,Bc],N Ag ADg [Bv,Bc],N AE 138656451 Za,UT,UR,N AE 111528015 Za,UOc,ULb,N Ag AJd [Bv,Bc],N AE 102485203 Za,ULb,UNd,N AE 81385308 Za,Um,UA,N Aeb 74563724 [Bb,Bv,Bc],N Ag AVg [Bv,Bc],N AE 78371037 Za,Um,UA,UIi,Ue,N Ag Aqk [Bv,Bc],N AE 60285413 [],Ul,UJi,N Ah AUf [Br,BQ,Bb,Bkb,Bv,Bc,Bub],N AA 70745569 [BQ,Bb,Bv],N AQ 69501838 Zy,Und,N Ag AFf Zy,N AE 78371037 [],N AE 63299683 [],N AQ 69501838 [Bv,Bc],N AE 60285413 [],Ul,N Ag AFf [Bkb,Bv,Bc],N AFb 60834934 [],N AE 75356766 Za,Uo,Um,N AFb 55041131 [],UIi,Ul,UOb,N AA 54099553 [BQ,Bb,Bv],N AQ 46334558 [],N Ag 57409534 Zy,Uf,Uf,N AQ 53284742 Zy,Uf,N Ag AEh [Bkb,Bv],Ugd,UJi,Ugd,UDc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d120 : ¬Viable cfg r120 :=
  close_chunk cfg r120 l120 [] (by decide +kernel)
    (closed_nil _)
def r121 : St := ⟨Ap,[23,73,127,Aj,Aa,Au,Ab,Ap],0,⟨3954802156284716430328509827769400844923534263189504000,1980565682115490098119951701541910206830781479239462063⟩⟩
def l121 : List Step := [
N 2598320 42872280 [Bi,Ba,Bu,Bq,BC,Bd,Br,BQ,Bb],N 19786645 298036340 [Bo,BQ,Bb,Bc],N 114304901 1828878416 [BK,⟨Ael,1,0,[Aj,Aa]⟩,Bbc],N AV ALh [Bbc,Be],N Asc 2219831156 Zc,Ud,Ud,N Ael 1754860465 [Bbc],N Asc 1454372136 [],N Asc 1684009842 [],N 42442240 559707040 [Bc,BX],N 115471342 1631032705 Zs,N AS 2046804701 [],N 99279425 1402321878 [],N 40965017 617035568 [Bc,BK],N 105154716 1682475456 [BK,BE],N AV 2112348155 Zs,N AS 2650779859 Zc,N Ai AUe [Bfd],N Ayd 3019896574 [],N AS 2147467228 [],N AV 617455614 [],UOe,R,R,N Av 48234124 [BC,Bd,BQ,Bb],N AD 52396132 [Bd,BP,Bb],N Ah Ani [BP,Bb],N Aeb 86655139 Zh,Utb,Uad,N Aeb 58441838 Zh,Uvb,Ujb,N Ah 60817288 ZY,UOh,Uvb,N AQ 41701102 [],UFb,N AD 46350424 [Bd,BP,Bb],N Ah AKg [BP,Bb,Bv],N Aeb 60457074 [Bb,Bv],N Ag Aqk [Bv,Bc],Und,Ueb,UDc,N Ag 57409534 Zy,Uf,Uf,N Aeb 46350423 Zh,Uhg,Uf,Udb,N Ah 51380122 [Br,BQ,Bb,Bkb,Bv],N AA 45776545 ZY,N AQ 39384374 [],Ucb,N AQ 46334558 [],N Ag Ahk [Bkb,Bv],Ugd,Uf,Ugd,Uf,N AA 37453537 [BQ],N AQ AQ [],N AQ AQ [],Uqb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d121 : ¬Viable cfg r121 :=
  close_chunk cfg r121 l121 [r119,r120] (by decide +kernel)
    (closed_cons d119 (closed_cons d120 (closed_nil _)))
def r122 : St := ⟨Ac,[23,73,127,Au,Ab,An,Ac],1,⟨25704170223531315809243075485728487112763826789768737954201600,12872653816355235423493409918062102113451890846147778689081201⟩⟩
def l122 : List Step := [
N Ac AMf [BL,Bn,Bd,BHc,Bg,Bb],N AN 46817275 [Bn,Bd,Bg,Bb],N Ax 55855328 [Bd,Bg,Bb,Bv],N Ah AUf [Bg,Bb,Bv],N Af Ath [Bb,Bv,BV],N Ag AJd [Bv,BV],N AE 102485203 ZI,UGi,UGi,N AE 81385308 [],N Ahb Ahb [],N Ag AFf Zy,N AE 78371037 [],UIi,N Af Akh [Bb,Bv],N Ag Aqk Zy,Und,UDc,N Ag AEh Zy,UDc,Uf,N Ah AKg [Bg,Bb,Bv],N Af Akh [Bb,Bv],N Ag Aqk Zy,Und,UDc,N Ag AEh Zy,Uf,Uf,UDf,Uhg,Uf,Udb,N Ax 46715365 [Bd,BHc,Bg,Bb],N Ah AKg [BHc,Bg,Bb,Bv],N APc 44866558 Zv,N Af AKf Zh,Uef,Ucb,N Af Akh [Bb,Bv,Byb],N Ag 66977790 [Bv,Byb],Und,N ATb ATb [],UJi,N ATb ATb [],N Ag AEh Zy,UDc,Uf,N APc 35519358 Zd,Uh,N Af AKf [Bb,Bv],Uhg,Uf,Uf,Ucb,N Ah Arj [BHc,Bg,Bb],N APc 35519358 Zd,Uh,N Af AKf [Bb,Bv],Uhg,Uf,Uf,Ucb,Uge,N Af Age Zh,UB,UB
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d122 : ¬Viable cfg r122 :=
  close_chunk cfg r122 l122 [] (by decide +kernel)
    (closed_nil _)
def r123 : St := ⟨An,[23,73,127,Aa,Au,Ab,An],1,⟨6128398497649011749653593158891098887426429852372172800,3069103979298246446997204023789140499851318821828102831⟩⟩
def l123 : List Step := [
N An 24881011 [Bi,Ba,BL,Bq,Bn,Bd],N 3113948 43984515 [Ba,Bn,Bd,Bo,Bb],N 12089668 182100624 [Bn,Bd,Bo,Bg,Bb,BBb],N 47231446 711423655 [BBb,BLd,Bkd,BCd],N Aac 901773634 [BCd],N Ald 846108259 [],N Aoe 777686776 [],N AKd 669777918 [],N Ald 655051555 [],N 43270390 651760249 [BLd,Bkd,BCd],N Aoe 687953686 [],N AKd 598015998 [],N Ald 573170110 [],N 24435152 368054477 [Bg,Bb,BBb],N 89911159 1438578544 [BBb,Bkd,Bpe,BO,Bbc],N 193737848 2373288638 [BO,Be],N Aib 2885658358 Zc,URb,US,N AKd 1722286075 [BO],N Aib 1811925016 [],N ADf 1426052095 [Bbc],Udg,N Aib 1476383346 [Bbc],Udg,Udg,N 67583168 1017971468 [BBb,BLf],N Aac 1583346730 [],N 765460459 908984294 [],N Aac 356515157 [],N Af 285210419 [Bb,BBb,BLd],N Ag 576487408 [BBb,BLd],N Aac 608172916 [],N Aoe 598220597 [],UAh,N Aoe Aoe [],N Ag Axj [BBb,BLd],N Aac 230686278 [],N Aoe Aoe [],Uae,N Ax 55855328 [Bd,Bo,Bb],N Ah AUf [Bo,Bb,Bc],N Az 91228637 ZM,N Ag AHi Za,UCb,UX,N Ag AFf Za,Um,Ul,N Az 68795365 ZM,N Ag Abh Za,Ue,Ueb,Udf,N Ah AKg [Bo,Bb],N Az 64308711 Zh,N Ag Abh Za,Ue,Udf,N Az 50848748 Zh,Ujb,Udb,R,N AN 26009597 [Bq,Bn,Bd],N Av 25624378 ZX,N Ax 28435440 Zg,N Ah Afg [],Ukd,N Ax 28435440 Zg,Uag,Ukd,N Av 25624378 ZX,N Ax ABj Zg,Uxc,UVb,N Ax AGi Zg,UYb,UMc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d123 : ¬Viable cfg r123 :=
  close_chunk cfg r123 l123 [r122] (by decide +kernel)
    (closed_cons d122 (closed_nil _))
def r124 : St := ⟨Ak,[73,Aj,Aa,Au,Ab,Ak],1,⟨9024982108209106791398107192901890521891909049044172800,4519714716482090195501005092881931402064188414830022831⟩⟩
def l124 : List Step := [
N Ak 17385785 [Ba,BN,Bd],N Ac Ack [BN,Bd,Bo],N AU 33957512 [BVb,Bd,Bo,Bg],N Ayc 45699826 [Bd,Bo,Bg,Bb],N Ah AWh Zhb,N Az 68795365 Zv,N Af Ath Zh,Utb,Uad,N Af AAi Zh,UYc,UIb,N Az 50848748 Zv,N Af ADi Zh,Uvb,Ujb,UDf,UFb,Udb,N Ah AHe Zhb,N Az 43370991 Zv,UDf,UFb,Udb,N Af Age Zh,UB,UCf,N Az 34397682 Zd,Uh,UP,N Ah ARg Zl,Urc,Uac,N AU 20311036 [BVb,Bd],N Ayc 23484632 Zg,Uof,UZb,UH,Us
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d124 : ¬Viable cfg r124 :=
  close_chunk cfg r124 l124 [] (by decide +kernel)
    (closed_nil _)
def r125 : St := ⟨AU,[23,73,127,Aa,Au,Ab,AU],0,⟨15320996244122529374133982897227747218566074630930432000,7672762214824892967248867096662021707114081762178996143⟩⟩
def l125 : List Step := [
N AU 15550636 [BVb,Bq],N Ayc 16502714 Zw,Ucc,Ubc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d125 : ¬Viable cfg r125 :=
  close_chunk cfg r125 l125 [] (by decide +kernel)
    (closed_nil _)
def r126 : St := ⟨ABc,[23,73,Aa,Au,Ab,ABc],0,⟨30402601921930644226797122311686310886842054345752576000,15225639007485797414536751825594092437779552211192180483⟩⟩
def l126 : List Step := [
N ABc 10705940 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d126 : ¬Viable cfg r126 :=
  close_chunk cfg r126 l126 [] (by decide +kernel)
    (closed_nil _)
def r127 : St := ⟨AN,[23,73,Aj,Aa,Au,Ab,AN],0,⟨31391242115509936665732546757919619206580553214066688000,15720750584720858083947955427988825632591082264153648303⟩⟩
def l127 : List Step := [
N AN 13004798 Zw,Ub
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d127 : ¬Viable cfg r127 :=
  close_chunk cfg r127 l127 [] (by decide +kernel)
    (closed_nil _)
def r128 : St := ⟨Av,[73,127,Aj,Au,Ab,Av],1,⟨36383902248556712483247456566216895072431545612920422400,18221077649233575563009675843217251011304017277261495187⟩⟩
def l128 : List Step := [
Ubc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d128 : ¬Viable cfg r128 :=
  close_chunk cfg r128 l128 [] (by decide +kernel)
    (closed_nil _)
def r129 : St := ⟨Ab,[23,73,127,Aj,Aa,Au,Ab],1,⟨3017274594333432335150535452094574619234874163200,1511052851233170571358126113638323856471739159377⟩⟩
def l129 : List Step := [
N 871228 14375262 [Bac,Beb,Bh,Bgb,Bs,Bk,Bi,Ba,BN,Bmc,BL,Bq],N 19303325 236465731 [⟨ASi,5,0,[Amc]⟩,Br,Bb,Bc,BSf],N 56965282 751229656 [Bc,Bdb],N 376892459 4616932622 [BE,⟨Ayk,5,0,[ASi]⟩,Bbc,BJc,Be,Bx],N 1264834356 15494220861 [BJc,Be,Bx,Bhb],N 3113039470 32297784501 ZZ,N 8539448677 72585313754 [],N 3077339015 43467413586 [Bx,Bhb,⟨29664240391,3,0,[127,ASi]⟩],N 11075164021 156436691796 [],N 8276077555 101381950048 [⟨29664240391,3,0,[127,ASi]⟩],N 29664240391 118656961564 [],N 29664240391 38934315512 [],N AJ 22905094138 ZZ,N AGb 28475075537 [],N AGb 17758649260 [],N Ayk 7941607655 [Bbc,BJc,Be,Bx,Bhb],N 1304697903 13536240743 [BJc,Be,Bx],N 3366175333 28612490330 [],N 3324471771 40724779194 Zp,N 15120424215 185225196633 [],Uig,N Ard 9586953643 [Be,Bhb],N Ai 20266876918 ZZ,N AGb 24188505026 [],N AGb 8573141022 [],N Ai Alk [Bx,Bhb],N AJ 16246636540 ZZ,N AGb 17758649260 [],N AGb 13165895140 [],N AJ 9055502333 ZZ,N AGb 8573141022 [],UAi,N Asc 5511304939 [BJc,Be,Bx],N Ard 6124998160 Zc,N Ai 11542724602 [],N Ai AYg Zp,Uvh,UKi,N Ard 4926628955 [Be,Bhb],N Ai Abl ZZ,N AGb 6123672158 [],N AGb AGb [],N Ai AJg [Bx,Bhb],N AJ 7191134206 ZZ,N AGb 6123672158 [],N AGb 5817488550 [],Ude,ULi,N 45940412 519700910 [BSf],N AHk 657732832 [],N 38946148 513602326 Za,N 92805662 1223874667 Zs,Ucf,N Ad 360707386 [BSf,Bdb],N AHk 358006478 [],Ufd,N AHk 224794765 [],R,R,N 4604268 56402283 [BC,Bd,Br,Bvd],N AD 65495165 [Bd,BP,Bvd],N Ah 112197410 [BP,Bvd,Bc],N Aeb 159203628 [Bvd,Bc,Bbf],N Ave 292280039 Za,N Ad 536866808 Zs,N AS AS [],N Ad AZh [Bbf],N Awi 240701214 [],N Awi 163332966 [],N Ave 154736491 Za,UKe,Ukc,N Aeb 86655139 [Bvd,Bc],N Ave 111754132 Za,Ukc,UA,N Ave 85964717 Za,UA,N Ah Amk [Br,Bvd,Bc],N AA ADk [Bvd],N Ave 105306778 [],N Ave 98859424 Za,UCc,Uo,N AA 52018801 [Bvd],N Ave 62324420 [],N Ave 64473538 [],R,R,R,N Ac Ajj [BN,Bmc,BL,Bse,BC,Bd],N AU 20311036 [BVb,Bd],N Ayc 23484632 Zg,UU,UH,N ABc 14484506 [],N AN 16906238 Zg,UI,N ALe ALe [],UC,Us,R,R,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d129 : ¬Viable cfg r129 :=
  close_chunk cfg r129 l129 [r101,r111,r121,r123,r124,r125,r126,r127,r128] (by decide +kernel)
    (closed_cons d101 (closed_cons d111 (closed_cons d121 (closed_cons d123 (closed_cons d124 (closed_cons d125 (closed_cons d126 (closed_cons d127 (closed_cons d128 (closed_nil _))))))))))
def r130 : St := ⟨Au,[23,73,127,Aj,Aa,Au],1,⟨5754994572321762724209853080929898489446400,2882110087095752081127562029267030951505071⟩⟩
def l130 : List Step := [
N Au 4947335 [Bf,BGb,Bac,Beb,Bgb,Bs,Bk,Bi,Ba],R,N Axb 5933432 [BKb,Bk,Ba],N Awb 9919949 [Bk,Bib,Ba],N An 19168534 [Bib,Ba,Bq,Bn],N 4918839 51032954 [Bq,Bn,Bv],N Av 70090210 Zq,N 16998643 144488465 [],N Ax 73119703 [Bv,Bc],N AE 63299683 [],Ue,Uf,N Ac 33554168 [Bn,Bg],N Ax 43668711 Zd,UY,UP,N Av 16580479 Zq,N Ax Ax [],Uzi,N AJb 14648145 [Ba,Bq],N Ac Ayf [],Ub,UPe,N An 8251355 Zb,UNb,UJ,N Amc 5303377 Zb,Uyb,N Asb 6300152 [Bk,Ba],N An 8124412 Zb,Ufb,Ux,N Aab 4835515 [Bk,Bmb,Ba],N An 6220252 [Bmb,Ba],N Amb 8596468 [Ba,BQb],N Ac Akg [BQb],N Awc 14775175 [],N Awc 10745582 [],UEc,N Amb 6178711 [Ba,BQb],N Ac Aie [BQb],Uai,N Awc 6715988 [],Up,N Ap 6471674 [Bk,Bi,Ba],N An 8124412 ZO,N Ak 8599420 Zb,UNb,Ufb,Ujg,Ux,Ux,N An AJh ZO,N Ak 5421374 Zb,Ur,Ur,N Ak 4299710 Zb,UN,Uc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d130 : ¬Viable cfg r130 :=
  close_chunk cfg r130 l130 [r129] (by decide +kernel)
    (closed_cons d129 (closed_nil _))
def r131 : St := ⟨An,[23,73,127,Aa,Aq,Ae,An],1,⟨12258316755637525411717300672217257430600549492431257600,6138974911124697735625240528015189054522037329600987503⟩⟩
def l131 : List Step := [
N An AJi ZO,N Ak Ask Zb,Umb,N Ac AOd [BL],UGb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d131 : ¬Viable cfg r131 :=
  close_chunk cfg r131 l131 [] (by decide +kernel)
    (closed_nil _)
def r132 : St := ⟨Ac,[23,73,127,Aj,Aq,Ae,Ac],1,⟨25313679031355024156150717110035734633952681852193996800,12677114080112085451254128035199984939660470213703029071⟩⟩
def l132 : List Step := [
N Ac Avd [BN],N AU 8251358 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d132 : ¬Viable cfg r132 :=
  close_chunk cfg r132 l132 [] (by decide +kernel)
    (closed_nil _)
def r133 : St := ⟨AU,[23,73,127,Aa,Aq,Ae,AU],0,⟨30645791889093813529293251680543143576501373731078144000,15347441811536703972841695235689119832081763331902606959⟩⟩
def l133 : List Step := [
N AU 7299278 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d133 : ¬Viable cfg r133 :=
  close_chunk cfg r133 l133 [] (by decide +kernel)
    (closed_nil _)
def r134 : St := ⟨Ae,[23,73,127,Aj,Aa,Aq,Ae],1,⟨6035297432153905172614154997586168620907914854400,3022483306422519062610434098130517780005266758801⟩⟩
def l134 : List Step := [
N Ae 7929833 [Bgb,Bs,Bk,Bi,Ba,BN],N Aab 11148549 [Bk,Bmb,Ba],N An 19168534 [Bmb,Ba,Bn],N 4684865 57389596 [Bn,Br],N Ax 80228563 [Br,Bc,Bne],N AA ADk [Bne],N AWf 90262912 [],N Ad AHd [Bne],N AWf 90262912 [],N AWf 85964678 [],UMi,N Ac Ahi Zq,N Ax 32497646 [],UNi,N Amb 17192936 [Ba,BQb,BC],N Ac Ack [BQb,BC],N Awc 52653354 [BC,Bg],N AD 58441840 [BP,Bg],N Aeb 74563724 Zd,UUd,Ujd,UQf,N AD 24182830 [],N Awc 26863956 ZK,N AD 23175212 [],UC,Umb,N Ap 12369910 [Bk,Bi,Ba,Bu,Bq],N An 19168534 [Bi,Ba,Bu,Bq,Bn],N Ak 28228534 [Ba,Bu,Bn,Bo],N Ac 51379819 [Bu,Bn,Bo,Bg,Bb],N AG 79298491 [Bn,Bo,Bg,Bb],N Ax 122881723 Zhb,N Az 191430584 Zv,N Af 316667450 Zh,N 52471802 790356517 [],N Ag 306184184 [],N Af AOj Zh,Urf,Usf,N Az 107679703 Zv,N Af Aqh Zh,UNf,UBc,N Af APj Zh,UJb,Uec,N Ax 73119703 Zhb,N Az 86741983 Zv,N Af ATi Zh,N Ag 124387324 [],Utb,N Af Aig Zh,Uec,Ube,N Az 64308711 Zv,N Af ALf Zh,Uad,N Ag Aqk [],N Af ADi Zh,UIb,Ujb,N AG 34078690 [Bn,Bo],N Ax 40622057 [Bo,Bb],N Az Avk Zh,Ucb,UB,N Az 37388785 [],N Ax 31482094 Zl,Uaf,Urc,N Ac Ahi [Bu,Bn],N AG 32112611 Zq,N Ax 37575402 Zd,Uk,N Ax 29450991 [],N AG 22282220 [Bq,Bn],Uqi,UPf,UPf,N Av 18087796 Zq,UNi,UVh,N Ak 14768570 [Ba,Bu],N Ac Ajj Zt,N AG 20971502 [],UXd,N Ac Ahg Zt,UTd,N AG Ajk Zw,Ub,Ub,R,N Ak 8038588 [Ba,BN],N Ac AXd [BN],N AU 8886078 [],N AU 7299278 [],R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d134 : ¬Viable cfg r134 :=
  close_chunk cfg r134 l134 [r131,r132,r133] (by decide +kernel)
    (closed_cons d131 (closed_cons d132 (closed_cons d133 (closed_nil _))))
def r135 : St := ⟨An,[23,73,127,Aa,Aq,Ab,An],1,⟨11690464150014710847033495654305044212998366822400,5854599451945355960553285777924082590837297288411⟩⟩
def l135 : List Step := [
N An 6601084 ZO,Ujg,UEc,Ux
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d135 : ¬Viable cfg r135 :=
  close_chunk cfg r135 l135 [] (by decide +kernel)
    (closed_nil _)
def r136 : St := ⟨Ak,[73,Aj,Aa,Aq,Ab,Ak],1,⟨17215954515852266389808339201525099140997342822400,8621773481951486482802110355903199990202964808411⟩⟩
def l136 : List Step := [
N Ak 5047486 Zb,N Ac APd [BN],UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d136 : ¬Viable cfg r136 :=
  close_chunk cfg r136 l136 [] (by decide +kernel)
    (closed_nil _)
def r137 : St := ⟨Ac,[23,73,127,Aj,Aq,Ab,Ac],1,⟨24141051591356474751568050619255993982258459443200,12089872693758169866336562199484427826827955911227⟩⟩
def l137 : List Step := [
N Ac Ajg [BN],UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d137 : ¬Viable cfg r137 :=
  close_chunk cfg r137 l137 [] (by decide +kernel)
    (closed_nil _)
def r138 : St := ⟨Ab,[23,73,127,Aj,Aa,Aq,Ab],1,⟨5755719131080787023723795361687557216665600,2882472947923052627342525602061580624339237⟩⟩
def l138 : List Step := [
N Ab Adi [BGb,Bac,Beb,Bh,Bgb,Bs,Bk,Bi,Ba,BN],N Axb 7694919 [Bh,BKb,Bk,Ba],N 1327269 16259045 [BKb,Bk,Ba,Bq],N 12613512 154515522 Za,UAc,N 3830196 46919901 [Ba,Bq,Bn],N 44125276 581902077 [⟨272937871,4,0,[23,Axb]⟩],N 272937871 579992975 [⟨545875741,1,0,[272937871]⟩],N 545875741 579992974 [],N Av 59538996 Zq,N Ax 87337423 [],N Ax AAj [],N Ac Aij [],Ucc,N Awb 11866856 [Bk,Bib,Ba],N An Aok [Bib,Ba,Bq,Bn,Bd],N 4913035 60184678 [Bq,Bn,Bd],N Av 85917033 ZX,N 16929537 175643946 [],N Ah 174063273 [],N Ax 87337423 [Bd,Bc],N Ah ABk Za,UMb,UE,N Ah AEk Za,UE,N Ac Auk [Bn,Bd,Bg],N Ax 52808674 ZN,N Ah Ani Zd,N Af Ath [],UVd,N Ah 51380122 Zd,UVd,USd,N Av 21856087 ZX,N Ax AHj Zg,Ukd,Ujc,N Ax AHj Zg,UVb,Ujc,Uqk,N Ac Ahi Zg,Uxc,N Av 15826821 [],Us,Uhe,N An AJi Zb,UPe,USb,N Amc 6500914 [Bh,Ba],N Ae AIk Zb,UWd,Ux,N Asb 7124472 [Bh,Bk,Ba],N Ae 13828056 [Bk,Ba],N An 26785170 [Ba,Bn],N Ac AVj [Bn,Bg,Bb],N Ax 58901983 Zv,N Af AOi Zh,UYc,UIb,N Af AKf Zh,Uef,Ucb,N Ax 28435440 [],N Ac Ajj ZK,UC,N An AJi Zb,Ukg,UBd,R,N Aab 5775754 [Bk,Bmb,Ba],N An 7362748 [Bmb,Ba],N Amb 10611264 [Ba,BQb],N Ac Ahf [BQb],N Awc 17461571 ZX,N Ax 18279925 Zg,Us,Us,N Awc 13163338 [],UM,N Amb 7387589 [Ba,BQb],N Ac Avd [BQb],N Awc 10745582 [],Uai,Ugb,N Ap 7045114 [Bk,Bi,Ba],N An 9139963 ZO,N Ak 9721084 Zb,N Ac AOd Zt,Ukf,UNb,USf,UBd,UYd,R,R,R,UW
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d138 : ¬Viable cfg r138 :=
  close_chunk cfg r138 l138 [r134,r135,r136,r137] (by decide +kernel)
    (closed_cons d134 (closed_cons d135 (closed_cons d136 (closed_cons d137 (closed_nil _)))))
def r139 : St := ⟨Aq,[23,73,127,Aj,Aa,Aq],1,⟨10978163015519689605186072085738291200,5497891322735548711569284765904133851⟩⟩
def l139 : List Step := [
N Aq 2965130 [BZb,BF,Bf,BGb,Bac,Beb,Bgb,Bs,Bk],R,R,R,N Axb 2827651 [BKb,Bk],N Awb 3430262 [Bk,Bib],N An 4316093 [Bib,Ba],N AJb 4635488 Zb,Uc,UN,Ulg,N An 3046654 [],N Amc 2623175 [],N Asb 3238396 Zu,N An 3554430 [],N Aab 2484917 [Bk,Bmb],N An 2665822 ZQ,N Amb 2955035 [],Umg,N Ap 3522556 [Bk,Bi],N An 3808318 Zi,Uub,Ua,N An 3046654 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d139 : ¬Viable cfg r139 :=
  close_chunk cfg r139 l139 [r100,r130,r138] (by decide +kernel)
    (closed_cons d100 (closed_cons d130 (closed_cons d138 (closed_nil _))))
def r140 : St := ⟨Ao,[127,Aj,Aa,Abb,Ab,Ao],1,⟨20750411938465646664416740443936396066030403142968934400,10391838652070617294290969066061767081516713119772810511⟩⟩
def l140 : List Step := [
N Ao Auh ZR,Ucg,Up,Uc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d140 : ¬Viable cfg r140 :=
  close_chunk cfg r140 l140 [] (by decide +kernel)
    (closed_nil _)
def r141 : St := ⟨AY,[127,Aj,Aa,Ab,Al,AY],1,⟨34027487553026980462492034896696060234954693828568678400,17041021991943766051798982248539085798113200792566788141⟩⟩
def l141 : List Step := [
N AY 4083316 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d141 : ¬Viable cfg r141 :=
  close_chunk cfg r141 l141 [] (by decide +kernel)
    (closed_nil _)
def r142 : St := ⟨Al,[127,Aj,Aa,Abb,Ab,Al],1,⟨9895784879190672806740226470167970372384299417600,4955826860059439033985505729697112385570800760827⟩⟩
def l142 : List Step := [
N Al 3997204 [Bh,Bs,Bk,Bj,BG],N Ae 5636079 [Bs,Bk,Bj,BG,Ba,BN],N Ap 7618553 [Bk,Bj,BG,Ba],N An 10917178 [Bj,BG,Ba,Bu],N Ao 15857753 [BG,Ba,Bu],N AY 22995523 [Ba,Bu,Bn],N Ac AMf [Bu,Bn,Bg],N AG 51773395 [Bn,Bg],N Ax 64995292 Zd,Upc,UVd,N Ax 46715365 Zd,Uic,Uw,N AG 28180455 Zq,N Ax 30466543 [],N Ax 25388785 [],N Ac Ayf [Bu,Bn],N AG 26214377 Zq,N Ax ABj [],UPf,N AG 17039345 Zq,Ubd,N AY 13109597 [Ba,Bu],N Ac AOh [Bu,Bn],N AG 18350064 Zq,Uzi,Ubd,UFf,N Ac Agf Zt,Ujf,N AG AG [],N Ao Aei ZR,N AY 13109597 [Ba,Bu],N Ac AOh [Bu,BC],N AG 18350064 ZK,UC,UC,UFf,N Ac Agf Zt,Ugf,N AY 9241191 Zb,UNb,UM,N An 6601084 [Bj,BG,Ba],N Ao 8518627 ZR,N AY 10530659 [Ba,BL],N Ac Agf [BL],Uwi,UGb,N Ac Axe [Bad,BL],N Acd Acd [],UGb,N AY 7951722 Zb,UM,ULd,N Ao 6814902 [BG,Ba,BN],N AY 7951722 [Ba,BN],N Ac Avd [BN],N AU 8251358 [],N AU 6981918 [],N Ac 7339974 [BN],N AU 6347198 [],N AU 5712478 [],N AY 6017520 [Ba,BN],N Ac Ake [BN],UW,UW,N Ac AFd [BN],UW,UW,N Ap 4997116 [Bk,Bj,BG,Ba],N An 6220252 [Bj,BG,Ba],N Ao 7601237 ZR,N AY 9241191 Zb,N Ac Akg Zt,Udc,UM,UOi,UYd,UJ,N Ao 6028567 ZR,UOi,Unc,UJ,N AY 5372785 Zb,Ur,Uq,N An 4696925 [Bj,BG,Ba],N Ao 5635399 ZR,N AY 6017520 Zb,UJ,Ur,Ucg,Up,Uc,R,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d142 : ¬Viable cfg r142 :=
  close_chunk cfg r142 l142 [r140,r141] (by decide +kernel)
    (closed_cons d140 (closed_cons d141 (closed_nil _)))
def r143 : St := ⟨Ab,[127,Aj,Am,Aa,Abb,Ab],1,⟨9438508041591640984331341630837171106611200,4726826306012072173400759151103596448433541⟩⟩
def l143 : List Step := [
N Ab 3276793 [Bm,Bh,Bs,Bk,BSb],R,N Ae 3997684 [Bs,Bk,BSb,BG],N Ap 4997116 [Bk,BG,Ba],N An 6220252 ZR,UOi,UYd,UJ,N AY 5372785 Zb,Ur,Uq,N An 4696925 [BSb,BG,Ba],N Acc 4423138 ZR,N AY 4728051 Zb,Uc,Ui,Ucg,Up,Uc,N Acc 3604038 [BG],Uci,N AY 4083316 [],N Ap 3768316 [Bk,BG],N An 4316093 ZR,N AY 4513139 Zb,Uc,Ui,N AY 3868405 [],N An 3427486 [BSb],N Acc 2948758 [],N Acc 2784938 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d143 : ¬Viable cfg r143 :=
  close_chunk cfg r143 l143 [r142] (by decide +kernel)
    (closed_cons d142 (closed_nil _))
def r144 : St := ⟨Abb,[127,Aj,Am,Aa,Abb],1,⟨18002525408919603317892726194071142400,9015722888441010693381218971867691643⟩⟩
def l144 : List Step := [
N Abb 1934203 [Bf,Bm,Bs],R,N Al Aii [Bs,Bk,Bj],N Ap 2539518 ZS,N An 2792766 Zj,Uuc,N Ao 2752171 [],N An 2284990 Zj,UFc,Unb,N Ap 2047998 Zu,Ung
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d144 : ¬Viable cfg r144 :=
  close_chunk cfg r144 l144 [r143] (by decide +kernel)
    (closed_cons d143 (closed_nil _))
def r145 : St := ⟨Al,[23,73,127,Aj,Aa,Ab,Al],1,⟨23022876524323148094895181446750228866662400,11529924783130356062810751704066819098956549⟩⟩
def l145 : List Step := [
N Al 2817700 [Bh,Bgb,Bs,Bk,Bj],N Ae AOg [Bgb,Bs,Bk,Bj,Bi],N Aab 3089356 [Bk,Bj,Bmb],N An 3300542 [Bj,Bmb],N Ao 3931674 ZQ,N Amb 4969832 [Ba,BQb],N Ac AWc [BQb],N Awc 4835512 [],N Awc 4835512 [],N Amb 3895274 [],N Ao 3276394 ZQ,N Amb 3760954 [],N Amb 3357994 [],N Ap 4014076 [Bk,Bj,Bi],N An 4696925 [Bj,Bi,Ba],N Ao 5242232 ZO,N Ak 4860542 Zb,Up,Uq,USh,Ui,N Ao 4455897 ZO,UKb,Ui,Ufc,N An 3554430 [Bj,Bi],N Ao 4062730 Zi,Ufc,Uub,N Ao 3538506 Zi,Uub,Ua,N Aab 2484917 [Bk,Bj,Bmb],N An 2538878 [Bj,Bmb],N Ao 2752171 ZQ,N Amb 2955035 [],Umg,N Ao 2490060 ZQ,Umg,N Amb 2552076 [],N Ap 3276797 [Bk,Bj,Bi],N An 3427486 [Bj,Bi],N Ao 3800618 Zi,Uub,Ua,N Ao 3407450 Zi,Ua,Ua,N An 2919710 Zj,Ufi,Ua,Uuc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d145 : ¬Viable cfg r145 :=
  close_chunk cfg r145 l145 [] (by decide +kernel)
    (closed_nil _)
def r146 : St := ⟨Ab,[23,73,127,Aj,Am,Aa,Ab],1,⟨21959006573834036685553486149766348800,10997146048517813549765273498867199867⟩⟩
def l146 : List Step := [
N Ab Ali [BGb,Bac,Beb,Bm,Bh,Bgb,Bs,Bk],N Axb 2271391 [Bm,Bh,BKb,Bk],N Al 2817700 [Bh,BKb,Bk,Bj],N Ae AOg [BKb,Bk,Bj],N Awb 4264651 [Bk,Bj,Bib,Ba],N An 5077757 [Bj,Bib,Ba],N Ao 6421734 [Bib,Ba],N AJb 7416782 Zb,UM,Ux,N AJb 5748006 Zb,Ugb,Uq,N Ao 5242232 [Bib,Ba],N AJb 5748006 Zb,Ugb,Uq,N AJb 4450069 Zb,Uc,UN,N An 3808318 Zj,UWf,Uc,UQe,N Awb 3152133 [Bk,Bj,Bib],N An 3554430 [Bj,Bib],N Ao 4193786 [Bib],N AJb 4450069 Zb,Uc,Ulg,N Ao 3407450 [Bib],Ulg,UIf,N An 2792766 Zj,N Ao 3145339 [],Uuc,N Ae 2818039 [BKb,Bk],N Awb 3152133 [Bk,Bib],N An 3554430 [Bib],Ulg,UIf,UPi,N Awb 2410454 Zu,UAf,Uog,N Amc 2109945 Zo,Uei,N Ae Aqi Zj,UQi,Utc,Uyc,N Asb 2531836 [Bm,Bh,Bk],N Al 3014284 [Bh,Bk,Bj],N Ae 3604469 ZS,N An 4316093 [Bj,Ba],UWf,Up,UN,N Ao 4193786 [],N An 3173598 Zj,UQi,N Ao 3145339 [],N Ae Aug Zu,N An 3173598 [],UAf,R,N Ae 2818039 [Bgb,Bs,Bk,BSb],N Aab 2484917 [Bk,Bmb],N An 2538878 ZQ,Umg,N Amb 2552076 [],N Ap 3276797 [Bk,Bi],N An 3427486 Zi,Ua,Ua,N An 2919710 [BSb],UKf,UKf,N Aab 2014798 [],N Ap 2621438 Zu,UPi,Upg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d146 : ¬Viable cfg r146 :=
  close_chunk cfg r146 l146 [r145] (by decide +kernel)
    (closed_cons d145 (closed_nil _))
def r147 : St := ⟨Aa,[23,73,127,Aj,Am,Aa],1,⟨41883481166523049708468410777600,20975431487940409641599493214341⟩⟩
def l147 : List Step := [
N Aa 1605619 [BI,Bbd,Bsc,Bz,BZb,Bf,BGb,Bac,Beb,Bm,Bgb,Bs],R,R,R,R,R,R,N Axb 1344293 [Bm],N Al 1441614 [],N Amc 1254562 [Bm],URi,N Asb 1530878 [Bm],N Al 1703726 [],N Al 1769254 [Bgb,Bs],Uqg,N Ap 1884158 [],Uqg,ULf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d147 : ¬Viable cfg r147 :=
  close_chunk cfg r147 l147 [r85,r91,r95,r139,r144,r146] (by decide +kernel)
    (closed_cons d85 (closed_cons d91 (closed_cons d95 (closed_cons d139 (closed_cons d144 (closed_cons d146 (closed_nil _)))))))
def r148 : St := ⟨Ap,[23,127,Aj,AC,Au,Ab,Ap],0,⟨4510946209512254678343456522299472838740906268950528000,2259084856095643705619299000050508515627578362038416559⟩⟩
def l148 : List Step := [
N Ap 11141111 [Bk,Bi,Bu],N An 17264375 [Bi,Bu,Bn,Bd],N Ak 25424375 [Bu,Bn,Bd,Bo],N AG 30146533 [Bn,Bd,Bo],N Ax 37575402 [Bd,Bo],N Ah Arj Zl,N Az 50848748 [],Uyi,N Ah Afg Zl,Uyi,N Az 31406579 [],N Ax ABj [Bd,Bo],N Ah 31457218 Zl,N Az 34397682 [],Urc,N Ah ARg Zl,Urc,Uac,N AG 19005423 ZX,N Ax 19295476 Zg,UH,Uxb,N Ax AHh Zg,Us,Us,N Ak 12151355 Zt,Ujf,Udc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d148 : ¬Viable cfg r148 :=
  close_chunk cfg r148 l148 [] (by decide +kernel)
    (closed_nil _)
def r149 : St := ⟨Ab,[23,127,Aj,AC,Au,Ab],1,⟨3441578834161571257281079500045374175064778342400,1723546279634035751079597533911165181574066113361⟩⟩
def l149 : List Step := [
N Ab 6914034 [Bac,Beb,Bh,Bs,Bk,BNb,Bi,BN],N 1007635 10454212 Ze,N 25809800 267776675 [⟨ASi,5,0,[Amc]⟩,BUb],N 222470388 2308130275 [⟨Ayk,5,0,[ASi]⟩,BJc,BT,Be],N Ayk 3036497044 [BJc,BT,Be],N Ard 2529890544 ZC,N Alb 2684346878 Zc,Usb,UNc,N Alb 3221216254 Zc,N Ai Are Zp,Uwf,UKd,N Ard Ahl ZC,Uy,Ud,Ud,Uy,UZ,Un,N Adc 246829451 [],N 973767 11928645 [Bh,Bk],N 13649539 167206852 [BC,BUb],N 89007061 1006892377 [],Ugc,N An Aok ZX,N Ax AHj Zg,Ukd,UU,N Ae AIk [Bs,Bk,BNb,Bi,BN,Bmc,BL,BTb],N 2689586 37990402 [Bi,Bu,BC],N 26681206 351858403 [],N AG 51773395 [BC,Bkb,Bv],N AD 58441840 [BP,Bv],N Aeb 68518017 Zy,Und,Uf,Ugd,Uf,N AD 40304717 [BP],N Aeb 42319951 [],N An Aok [BNb,Bi,BL,BTb,Bn],N 3247181 39777967 [Bn,Btc],N Ax 49762019 [Btc,Bv],N ASc 59801177 Zy,UDc,Uf,N ASc 44850883 [],N 3245950 39762887 [BTb,Bn,Bo],N AYb 45598411 [Bn,Bo],N Ax AAj Zl,N Az 86741983 [],N Az Azi [],N Ax 49762019 Zl,Uhi,N Az Avk [],N AN Ank Zq,N Ax AHj [],N AYb 21677933 Zq,Usc,Usc,N AIb 16071566 Zi,N Ak 22620216 [],N Ak AKj [BN,BTb],Uui,Uvi,N AYb 12707753 [],N AU 13646476 [BVb],N Ayc 13963835 [],N ABc ABc [],Uwi,UMf,R,N An 9139963 [BNb,Bi],N AIb 9717691 Zi,N Ak 10842748 [],N Ak 9721084 [],UDh,UGf,N Ak AFh [BN],UTf,UTf
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d149 : ¬Viable cfg r149 :=
  close_chunk cfg r149 l149 [r148] (by decide +kernel)
    (closed_cons d148 (closed_nil _))
def r150 : St := ⟨Au,[23,127,Aj,AC,Au],1,⟨6564290684054510607301863670435665464524800,3287409910285846780636555043156067538531503⟩⟩
def l150 : List Step := [
N Au 3047034 [Bf,Bac,Beb,Bs,Bk,BNb,Bi],R,N Amc 2794252 [],N Asb 3415036 Zu,N An 4316093 [],N Ap 3768316 [Bk,Bi],N An 4696925 Zi,UKb,Uub,N An 3427486 [BNb,Bi],UFh,Ua,UFh,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d150 : ¬Viable cfg r150 :=
  close_chunk cfg r150 l150 [r149] (by decide +kernel)
    (closed_cons d149 (closed_nil _))
def r151 : St := ⟨Aq,[23,127,Aj,AC,Aq],1,⟨12521967189577145955915363472795238400,6271038188637705816128226536434190043⟩⟩
def l151 : List Step := [
N Aq 2096888 [BF,Bf,Bac,Beb,Bs,Bk],R,N Ab AXi [Bac,Beb,Bh,Bs,Bk,BNb,Bi],N Amc 3478559 Ze,N Ae Amg [],N Asb 4239355 [Bh,Bk],N Ae 6094830 Zu,N An 8124412 [],N An 5077757 [],N Ae Avh [Bs,Bk,BNb,Bi],N Ap 6471674 [Bk,Bi],N An 8124412 Zi,N Ak 8599420 [],Uqf,N An AJh [BNb,Bi],N AIb 5419481 Zi,N Ak 5047486 [],N Ak 5421374 [],N AIb 4298209 Zi,Ufc,N Ak 4299710 [],N Ap 4505596 [Bk,Bi],N An 5458588 Zi,UHf,UKb,N An 4062206 [BNb,Bi],N AIb 3550694 Zi,Ua,Ufc,N AIb 3176937 Zi,Ua,Uub,N Amc 1653740 [],N Asb 2178557 Zu,Udd,N Ap 2293758 Zu,Upg,Udd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d151 : ¬Viable cfg r151 :=
  close_chunk cfg r151 l151 [r150] (by decide +kernel)
    (closed_cons d150 (closed_nil _))
def r152 : St := ⟨AC,[23,127,Aj,Am,AC],1,⟨47773345705565353573721781043200,23925124045300295737791342356613⟩⟩
def l152 : List Step := [
N AC 1270775 [Bbd,Bsc,Bz,Bf,Bac,Beb,Bm],N 276681 2870565 [Bf,Bk],N 585856 7176736 [Bh,Bk,Bi],N 1327623 16263381 [Bk,Bi,BC],N 3833145 46956026 Zq,N Ax AAj [],N Ak 23928824 Zl,Urb,UC,N An AJi Zi,N Ak Ask [],UGf,N An 3046654 Zi,Ua,N AZb 1884152 [Bz,Bf,Bm],N 603343 6259683 Zu,N An 9139963 [],N Ab AXi [Bm,Bh,Bk],N Al 4718011 [Bh,Bk,Bj],N Ae 7471082 ZS,N An 10917178 Zj,N Ao 17823590 Zq,UNi,N Ao Aei [],N An AJh Zj,N Ao 7601237 [],N Ao 5635399 [],N Ae Avh Zu,N An AJh [],N An 3935262 [],N Al Aii ZS,N An 2284990 Zj,UFc,UFc,R,N Ab Arg [Bac,Beb,Bm,Bh,Bs],N Amc 1425638 Zo,USi,N Ae Aji Zj,UPc,URc,N Asb 1766398 Zo,N Al 2096894 [Bh,Bk,Bj],N Ae Azf ZS,N An 2665822 Zj,Uuc,Utc,N An ANi Zj,UPc,UPc,N Ae Aji Zu,Udd,N Al 2096894 [Bh,Bs,Bk,Bj],N Ae AAf [Bs,Bk,Bj],N Ap 2785277 ZS,N An 2919710 Zj,Ufi,Ua,Uuc,N An 2538878 Zj,Utc,Ufe,N Ap 2293758 ZS,N An 2411934 Zj,UFc,UFc,N An ANi Zj,UPc,UPc,N Ae Aji [Bs,Bk],N Ap 2293758 Zu,Upg,Udd,UGh,Uje,N Asb 1059838 [Bm],Urg,URi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d152 : ¬Viable cfg r152 :=
  close_chunk cfg r152 l152 [r151] (by decide +kernel)
    (closed_cons d151 (closed_nil _))
def r153 : St := ⟨Am,[23,73,127,Aj,Am],1,⟨319545602161583326022860800,160031063224820209211797371⟩⟩
def l153 : List Step := [
N 60947 746600 [BSc,BHb,BJ,Boc,Bl,BI,Bbd,Bsc,Bz,BZb,Bf,BGb],R,R,R,R,R,R,N ARc 1023868 [BZb,Bf],N Abb 1074557 Zf,UHd,Usg,UUe,UTb,N AZb 853756 [Bz,Bf],N Aq 1294172 Zm,N Au 1605426 Zf,N Ab 2818042 [Bh,Bk],N Ae AOg Zu,N An 3935262 [],N An 2919710 [],UTi,N Ae AEe Zu,Uog,UYe,UQc,UK,UK,N Aq 999298 [BZb,BF,Bf,BGb,Bac,Beb],N Abb 993965 Zm,N Au 1212260 Zf,N Ab 1900540 [Bh,Bs],N Ae AEe [Bs,Bk],N Ap 2539518 Zu,UPi,Uog,N Ap 2047998 Zu,Ung,N Ab Ami [Bh,Bs],N Ae Axh [Bs],Ugi,Umf,N Au 1212260 [Bf,BGb,Bac,Beb,Bgb],N Ab AAg [BGb,Bac,Beb,Bh,Bgb,Bs],N Axb 1344293 Ze,UId,N Amc 1254562 Ze,UV,N Asb 1530878 Ze,Uoc,N Ae 1769466 [Bgb,Bs],Uqg,N Ap 1884158 [],Uqg,ULf,UWc,Uje,Uqc,UHb,N Ab Akf [BGb,Bac,Beb,Bh,Bgb],N Axb 1019808 [],Uje,N Asb 1177598 Ze,UK,N Ae ASf [Bgb,Bs],UHb,UUi,UHb,UWc,Uje,Uqc,N Abb 698462 Zf,Utg,N Ab 983038 [BGb,Bac,Beb],UWc,Uje,Uqc,UWc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d153 : ¬Viable cfg r153 :=
  close_chunk cfg r153 l153 [r42,r47,r56,r66,r147,r152] (by decide +kernel)
    (closed_cons d42 (closed_cons d47 (closed_cons d56 (closed_cons d66 (closed_cons d147 (closed_cons d152 (closed_nil _)))))))
def r154 : St := ⟨Ajb,[23,127,AO,AP,Aa,Ab,Ajb],0,⟨894944863732887532790937347521281762872481800276712357888000,448188441894498488751766727899507910143630673222251148848779⟩⟩
def l154 : List Step := [
N 8278770 116937626 [BWb,Bq,BR,Bd,Br,Bc,BTc],N 39335844 592496150 [Bc,BTc,Btb,Bob],N 95049528 1520792448 [BTc,Btb,Bob,BE,Bzd,BDd],N 735148754 7627168322 [Be,BNe],N Ai Alk [BNe],N Aeh 18718507003 [],N Aeh 9619232765 [],N ARb 2209823735 [Bob,BE,BDd,Be],N AKb 4324388849 [BE,Be,Bx],N 647101295 9140305791 [Be,Bx],N Ai AZk Zp,Uig,N AJ 11452547068 [],N Ai Adf Zp,UKi,N AJ AJ [],N AS 3120538315 [BDd,Be],N ASd 3355706620 Zc,N Ai AVh Zp,Umd,UAb,N ASd 2200463357 Zc,Ulb,Uz,N AKb 2181328888 [BE,Bzd,Be],N AS 2650779859 [Bzd,Be],N Ane 2989761532 Zc,UNc,Uab,N Ane 2148891100 Zc,Ud,UD,N AS 1845479648 [Bzd,BDd],N Ane 2008746028 [],N ASd 1870393853 [],N Ane 1448165742 [],N ASd 1375289598 [],N Aod 682272568 [Btb],N ARb 893678716 [],N ARb 698694268 [Bob],N AKb 822781948 [],N AKb 707975165 [],N 26411682 348304056 [Btb,Bob],N ARb 357471486 [Bob],N AKb 363554814 [],UVi,N 16878349 254230131 [Br,Bc,BTc],N 34234520 451467732 [Bob],N AKb 478361598 [],N Ad Ang [BTc,Bob],N Aod 293377204 [],UVi,N Aod 204681770 [],N Ah 236977709 [Br,Bc,BTc],N AA 407827404 [Btb,Bob],N ARb 454963710 [Bob],N AKb 516630526 [],N AKb 440092670 [],N Ad Ang [BTc,Btb,Bob],N Aod 293377204 [Btb],N ARb 292476670 [],N ARb 324974078 [Bob],UWi,UWi,N Aod 191036319 [],N AA 135248883 [],N Ad Alj [BTc],N Aod Aod [],N Aod Aod []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d154 : ¬Viable cfg r154 :=
  close_chunk cfg r154 l154 [] (by decide +kernel)
    (closed_nil _)
def r155 : St := ⟨Ah,[23,127,AO,AP,Aa,AX,Ah],0,⟨2863857430732077350332033790258290605255045712124810625024000,1434220162624500165467054569676367987306656165115921146095251⟩⟩
def l155 : List Step := [
N Ah AWh [Br],UMi
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d155 : ¬Viable cfg r155 :=
  close_chunk cfg r155 l155 [] (by decide +kernel)
    (closed_nil _)
def r156 : St := ⟨AX,[23,127,AO,AP,Aa,Ab,AX],0,⟨170699530429664319729224748936310801935238101467136000,85486351470595520443870378577641311256285168083099597⟩⟩
def l156 : List Step := [
N 3209980 45340967 [Bpb,Ba,Bcb,Bq,BR,Bd,Br],N 48354741 637678146 [Bc,Btb],N 173033725 2281882248 [Btb,BE,BUc,Be],N 517394929 6338087880 [BE,BUc,Be,Bx],N 14265299798 174749922525 [⟨Ail,7,0,[ARb]⟩,Bnf],N Ail 314054949694 [Bnf],N AYi 424122195962 [],N AYi 214745415677 [],N Ahd 10150076280 [Be,Bx,Bue],N Ai 20266876918 [Bx,Bue],N AJ 30362566648 [Bue],N Aag 40928606585 [⟨Ail,7,0,[ARb]⟩],N Ail 43676516182 [⟨42949083103,5,0,[Ahd]⟩],N 42949083103 42949083103 [],N Aag 24205089916 [],N AJ 13050576892 [Bue],N Aag 14963146493 [],N Aag 11442406142 [],N Ai AYg [Bx,Bue],N AJ 11452547068 [Bue],N Aag 12762683774 [],N Aag 10562221054 [],UDi,N AS 3120538315 [BUc,Be],N Ahd 3858706684 Zc,N Ai Anh [BNe,Bx],N Aeh 5459564542 Zp,UKi,Uwh,UKd,N Ahd 2348777982 Zc,US,Uz,N ARb 796186492 [],N 13678403 206030945 [BR,Bd,Bg,BTc],N 86470988 1383535808 [BTc,Bob,BDd,BUc],N 415971551 4315704841 [BUc,⟨ARj,7,0,[Akb]⟩,Be],N Ahd 6039714811 [⟨ARj,7,0,[Akb]⟩,Be],N ARj 9359252923 Zc,N Ai 17179869176 [],N Ai Asj [],N ARj 5589553828 Zc,UCe,UDe,N AKb 1913446393 [BUc],N Ahd 2097123198 [⟨ARj,7,0,[Akb]⟩],N ARj ARj [],N ASd 1210254846 [],N Ahd Ahd [],N 74056608 1115477658 [BTc,Btb,Bob,Bzd,BDd],N 230275622 2389109578 [Btb,BUc,Be],N 2015473024 20910532624 Zc,N 32786720395 401637324838 [⟨Ail,7,0,[ARb]⟩,⟨55891768831,9,0,[Aod]⟩,Bnf,Bkc],N 2223805214084 27241613872529 [],N 79312008465 971572103696 [Bnf,⟨111783537661,1,0,[55891768831]⟩,Bkc],N 1034405231708 12671464088423 [⟨10994965282687,7,0,[AYi]⟩],N 10994965282687 13056521273190 [],N 273032318006 3344645895573 [],N 187532244531 2297269995504 [],N AYi 649604882424 [Bkc],N AMc 1039373907960 [],N AMc 523981887484 [],N Ahd 2852087549 Zc,URb,US,N ARb 1624870393 [Bob,BDd,BUc],N AKb 2315270136 [BUc,Be],N Ahd 2516547838 Zc,UZ,Ulb,N ASd 1595335934 [BUc],N Ahd 1677698558 [],N Ahd 1677698558 [],N AKb 1511622650 [Bzd,BUc],N Ane 1588310813 [BUc],N Ahd 1593813630 [],N Ahd 1593813630 [],N Ane 1027730526 [],N ASd 990208510 [],N Af 348124482 [BTc,Btb,Bob],N Aod 313845381 [Btb],UEf,N ARb 357471486 [Bob],N AKb 363554814 [],UVi,N Aod 150099964 [],R,N Av 54263389 [BR,Bd],N Akb 73119163 Zg,N Ah 119537428 [],N Ah AUf [],N Akb 58901548 [Bd,Br],N Ah AUf ZP,N AA 76987825 [],Ue,UMi,R,N AA 41615041 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d156 : ¬Viable cfg r156 :=
  close_chunk cfg r156 l156 [r154,r155] (by decide +kernel)
    (closed_cons d154 (closed_cons d155 (closed_nil _)))
def r157 : St := ⟨Ab,[23,127,AO,AT,AP,Aa,Ab],0,⟨260469992354741146329338659127172575860359168000,130443611851657387329645302406864888061947213147⟩⟩
def l157 : List Step := [
N 544238 7687361 [Bfb,Bh,Bi,Bpb,Ba],R,N 1131540 15983002 [Bi,Bpb,Ba,Bq],N Ak 22620216 [Ba,BR],N Ac AMf [BR,Bo,Bg],N Akb 49761652 [Bo,Bg],N Az 59822057 Zd,Ujd,Upi,N Az Avk Zd,Uic,USd,N Akb 24373054 Zl,Urb,N ACb 21488893 [Ba,BR],N Ac 35651303 [BR,Bg],N Akb 43668388 Zd,UBb,Uh,N Akb 22341966 [],N Ac Ayf [BR],Ued,Ucc,Uyh,Ufb,N ACb 7950890 Zb,Ufb,UM
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d157 : ¬Viable cfg r157 :=
  close_chunk cfg r157 l157 [r156] (by decide +kernel)
    (closed_cons d156 (closed_nil _))
def r158 : St := ⟨Aa,[23,127,AO,AT,AP,Aa],0,⟨496807083806497852953603094343514587136000,248801919276383712221827553242527257135781⟩⟩
def l158 : List Step := [
N 267038 3271215 [Bf,Bfb,Bi],R,N AX 5570483 [Bi,Bpb,Ba,Bcb],N Ak 5234430 Zb,N Ac AFd ZL,N Ajb 5898157 [],N ACb 4942445 Zb,N Ac APd ZL,N Ajb Ajb [],N Ac AFd ZL,N Ajb 5898157 [],URh,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d158 : ¬Viable cfg r158 :=
  close_chunk cfg r158 l158 [r157] (by decide +kernel)
    (closed_cons d157 (closed_nil _))
def r159 : St := ⟨AP,[23,127,AO,AT,AP],0,⟨3790337248279555152539086107967488000,1898222484579988801655801460601714011⟩⟩
def l159 : List Step := [
N AP 904468 [Bl,Bf,Bfb],R,N Ab Akf Zdb,N AX 1515498 Ze,Uoc,Uob,N AX 983026 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d159 : ¬Viable cfg r159 :=
  close_chunk cfg r159 l159 [r158] (by decide +kernel)
    (closed_cons d158 (closed_nil _))
def r160 : St := ⟨AT,[23,127,Aj,AO,AT],0,⟨29858341065978345983576113152000,14953345080705425282652855695877⟩⟩
def l160 : List Step := [
N AT 547832 [BJ,Boc,Bl,Bf],N 115782 1201238 [Boc,Bl,Bf,Bfb],N 1316941 13663262 [],N 992622 12159619 [Bk,Ba],N An 24881011 [Ba,Bn,Bhc],N Ac AVj [Bn,Bhc,Bg],N Ax 58901983 [Bhc,Bg],N AEb 59821442 [Bg,BRb],N Af ALf [BRb],N Axc 80758945 [],N Axc 62812513 [],Uhd,N AEb 41875009 Zd,UY,Uic,N Ax AGi [Bhc],Uyf,Uyf,UWd,N Ab Arg Zdb,N AX 2375647 [Bh,Bk],N Ae Aug Zu,N An 3173598 [],Upg,N Ae Aji Zu,Udd,N AX 1515498 [],R,N Aa 1048568 [Bf,Bfb],N Ab Ami Zdb,N AX 1761255 Ze,Usg,UTb,N AX 1187823 [],N Ab Awg [Bfb],N AX AX []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d160 : ¬Viable cfg r160 :=
  close_chunk cfg r160 l160 [r159] (by decide +kernel)
    (closed_cons d159 (closed_nil _))
def r161 : St := ⟨AO,[23,127,Aj,AO],1,⟨364481702465555981244825600,182538178941459554958591483⟩⟩
def l161 : List Step := [
N 31787 389390 [Bmd,BHb,BJ,Boc,Bl,Buc,Bsc],N 145937 1240464 Zf,N Ab APh [Bh,Bk],N Ae Azf Zu,N An 2665822 [],Ung,R,N AL 547577 [Boc,Bl,Buc,Bf],N AP 793393 [Bl,Buc,Bf],N 187370 2295282 [Bf,Bs],N Ab 4194296 [Bh,Bs,Bnd,Ba],N Ae 6094830 [Bs,Bnd,Ba],N Ap 8191993 Zb,Ufb,N Asd 5605798 Zb,Uhb,Uhb,N Ap 5324795 Zb,Uyb,N Asd 3737198 [],UN,N Ap 2785277 [],N Aic 1086117 [BAc,Bf],N AFc 1681726 Zf,N Ab AXi Ze,N Ae Amg [],Uug,Ubb,Uvg,UO,N Aa 933880 [Buc,Bf],N Aic 1331370 [BAc,Bf],N AFc 2008728 Zf,N Ab 3735544 [Bh,Bk],N Ae Amg [Bk,Ba],N An 6601084 Zb,Unc,Uyb,N An 4316093 Zb,Ui,N Ab APh [Bh,Bk],N Ae AAf Zu,UAf,Ung,Uwg,UV,N Aic 537219 [BAc,Bf],N AFc 607289 Zf,USc,UXb,Uj,N AP 507772 [Bl,Buc,Bsc],N Aa 761849 [Buc,Bsc,Bf],N Aic 1004366 [BAc,Bf],N AFc 1284652 Zf,N Ab 1998844 Ze,Umc,Uxg,UDb,N AZb 897916 Zf,Uwg,UV,N Ab 1015806 [Beb],Uqc,N Aic 537219 [BAc,Bf],UXi,UXb,UL,N AZb 544637 Zf,N Ab Ab [],N Aa 532475 [Buc,Bsc,Bf],N Aic 572255 [BAc,Bf],N AFc 630646 Zf,Uke,UXb,N AZb 544637 Zf,Upb,Uv,N Aic 362039 [],N AZb 323838 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d161 : ¬Viable cfg r161 :=
  close_chunk cfg r161 l161 [r160] (by decide +kernel)
    (closed_cons d160 (closed_nil _))
def r162 : St := ⟨Aj,[23,73,127,Aj],1,⟨39007031513865152102400,19537426837360543182981⟩⟩
def l162 : List Step := [
N 7220 88445 [⟨AAb,1,0,[Aj]⟩,BAb,Bgd,BPe,BEd,BBc,BXb,Bve,Bmd,BSc,BHb],R,R,R,N 24965 235606 [BXb,BJ,Boc,Bl,BI],N 353377 2208606 [Bf,Bk],N 1084034 9214289 Zu,N 2324843 19761165 ZX,N Ax 20311028 Zg,Ubf,Uxb,Uog,N AL 323836 [Boc,Bl,BI],N AP 460168 Zeb,N Aa 761849 [BI,Bf],N AC 1410934 Zf,UJd,UYi,N Ab 1015806 [],N AC 541948 Zf,UEb,N Aa 532475 [BI,Bf],N AC 672763 Zf,UTc,UL,N AC 429820 [],N AP 293555 Zeb,N Aa 499708 [BI,BZb],N AC 569980 Zf,UUc,N Abb Abb [],N AC 373757 [],UZi,N AC 457852 [],N AC 270974 [],N AI 123992 [BBc,BHb,BJ],N 27992 264174 [BJ,Boc,Bl],N AL 376828 [Boc,Bl],N AP 571243 [Bl,Bf],N Aa 1048568 Zf,Uyg,Ule,Uv,Uaj,UEb,N AP 341158 Zk,Ubj,Uv,N Aa 425980 [],N AT 133118 [BJ,Boc,Bl],Uzg,UGc,Ucj,N Aa 188414 [],UGc,Uqh,Uwb,Uzg,UGc,Uwb,Uod,N ATc 136952 [BXb,BSc,BJ,Boc,Bl],N Aoc 167893 [Boc,Bl],N AP 190414 Zk,N Aa 303101 [],N Aa 245758 [],N AAc 134427 [BJ,Boc,Bl],Uzg,UGc,N Aa 196606 [],UUb,UGc,Uwb,Uod,Uzg,UGc,N Aa 180222 ZE,N AC 196222 [],Udj,Uej,UGc,Uwb,Uwb,N Aoc 97378 [Bmd,BHb],N ATd 109216 [],N AT 107518 [],N APe 73022 [BTf],N 58417 80323 [],N ATd 86357 [],Ume,N AT 87038 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d162 : ¬Viable cfg r162 :=
  close_chunk cfg r162 l162 [r37,r153,r161] (by decide +kernel)
    (closed_cons d37 (closed_cons d153 (closed_cons d161 (closed_nil _))))
def r163 : St := ⟨Av,[73,127,As,AF,Ay,Av],0,⟨7105737478028843169563418939398357408722910598660096000,3558553498119146893870174520623211635569709800149844339⟩⟩
def l163 : List Step := [
N 21041301 257755937 [Bjb,Bw,Bb,BA,Bvb],N 59659580 786760711 [BA,Bvb,Bdb],N 574539807 5960850497 Zc,N Ai AYg [Bof],N AGg 8801072864 [],N Ayb 1090581448 [],N Avb 816441340 [],N 56440429 744308157 [Bdb],ULi,N 46734403 616309939 Zr,N 156831529 1921186230 [],N AK 328701140 [],N Ayb 239162598 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d163 : ¬Viable cfg r163 :=
  close_chunk cfg r163 l163 [] (by decide +kernel)
    (closed_nil _)
def r164 : St := ⟨ABb,[23,73,127,As,Aa,Ay,ABb],0,⟨19154667392366794915374970584655867693906004419805184000,9592658386395158946395864173648845559135891115832882063⟩⟩
def l164 : List Step := [
N ABb 146275771 [Br,Bw,Bb,BA,Bc],N AA 178944677 [Bw,Bb,Bvb],N AH 316611958 Zh,N 72899345 961360112 [],Uee,Upd,N AH 209676793 ZM,N Ag 361201654 Za,N Ad 507506904 [],N Ad 268433404 [],N Ag ACg [BA,Bc],N AK 216360244 Za,N Ad ACk [],UVc,N AK 153948635 Za,UMb,N Ad AGd [Bvb],Upd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d164 : ¬Viable cfg r164 :=
  close_chunk cfg r164 l164 [] (by decide +kernel)
    (closed_nil _)
def r165 : St := ⟨AH,[23,73,127,Aa,AF,Ay,AH],0,⟨19769017270535526460380617876503594390657993606692864000,9900324845518504715932243783090570718094271423454450703⟩⟩
def l165 : List Step := [
N AH 150967291 ZM,N Ag ACg Za,UVc,UT
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d165 : ¬Viable cfg r165 :=
  close_chunk cfg r165 l165 [] (by decide +kernel)
    (closed_nil _)
def r166 : St := ⟨Ag,[23,127,As,Aa,AF,Ay,Ag],0,⟨22553164932041262346107868071308172393176032264323072000,11294626176293328416991402057334027939392212972248476687⟩⟩
def l166 : List Step := [
N Ag Ayi [BA,Bc],N AK 141466313 Za,UT,UT
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d166 : ¬Viable cfg r166 :=
  close_chunk cfg r166 l166 [] (by decide +kernel)
    (closed_nil _)
def r167 : St := ⟨Ad,[23,73,127,As,AF,Ay,Ad],0,⟨39544973790769214161048592358390858622457937244717056000,19804125162845917929339769509340667216188785370008635919⟩⟩
def l167 : List Step := [
UCb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d167 : ¬Viable cfg r167 :=
  close_chunk cfg r167 l167 [] (by decide +kernel)
    (closed_nil _)
def r168 : St := ⟨Ay,[23,73,127,As,Aa,AF,Ay],0,⟨589270524640050975488842169129572107842224128000,295106717237708879619762516729708754372295414769⟩⟩
def l168 : List Step := [
N 7665512 108275357 [By,Bq,Bjb,Br,Bw,Bb,BA,Bc],N 135150268 2162404288 [Bvb,BCc,Bdb,BUf,Blf,⟨2064113473,1,0,[127,Ar]⟩,Be],N 1154788814 14146162971 [Bod,⟨2064113473,1,0,[127,Ar]⟩,Be,Bpd,Bx,BJe],N 20280816728 248440004918 [BVf,Bpf,Bed,Bag],N 117699056499 1000441980241 [⟨196023496183,3,0,[AJk]⟩,⟨AKk,15,0,[Ar]⟩],N 294566812678 2503817907763 [⟨1065147564031,17,0,[Ar]⟩],N 1065147564031 3262014414844 [],N AKk 1780793583608 [],N ARh 361853719560 [Bed],N 72169215668 748755612555 [],N AMd 369364369402 [Bag,⟨AKk,15,0,[Ar]⟩],N 94949219803 344190921785 [],N AKk 382787405822 [],N 94949219803 219570070794 [],N 2621302667 27196015169 [Bpd,BFd],N 17376510522 147700339437 [BFd],N 153651522177 1306037938504 [],N AQe 29388300094 [],N 2498139424 35286219364 [Bpd,Bx,BJe,BFd,BVf],N 13096349573 160430282269 [BFd],N 39500031804 483875389599 [⟨AKk,15,0,[Ar]⟩],N AKk 565859643389 [],N 6037409311 85278406517 [BFd,Bpf,Bed],N AQe 122451250393 [Bpf,Bed],N ARh 128592644140 [Bed],N AMd 158912577533 [],N AMd 146027773949 [],N ARh 83734745022 [Bed],N AMd 85898690558 [],N AMd 90193625086 [],N AUg 45809838778 [BFd],N AQe 52654037668 [Bpf],N ARh ARh [],N AQe 41633425133 [BVf],N AJk 29097237714 [],N AJk 26034370586 [],N Azd 19293651193 Zp,N AJ 34091302904 [BFd],N AQe 39184400126 [],Uig,N AUg 12784141054 [],N 281397266 3974736382 [Bdb,BUf,Blf,Be,Bpd],N 3817227445 46761036201 [Bwe,Bhd,BWf],N 34369951862 356588250568 [⟨133143444991,9,0,[Apc]⟩,⟨AMk,5,0,[AIf]⟩],N 133143444991 482644988092 [⟨AMk,5,0,[AIf]⟩],N AMk 738593473366 [⟨Aql,1,0,[AMk]⟩],N Aql 944712582209 [],N AMk 472356291106 [⟨Aql,1,0,[AMk]⟩],N Aql 584004141729 [⟨532573779967,11,0,[Apc]⟩],N 532573779967 565859641214 [],N AUc 86335202601 [Bqf,Brf,Bed],N AZi 157067657735 [Bed],N AMd 184682184700 [],N ASh 91536118419 [Bed],N AMd 98783494142 [],N AMd 90193625086 [],N ALk 44857898945 [],N AQh 4147407100 [Be,⟨ANk,1,0,[AQh]⟩],N Ai Adf [⟨ANk,1,0,[AQh]⟩,Bx],N ANk 7137398264 [Bx,Bof],N AJ 7457472510 [Bof],Ufj,Ufj,N AJ 6125780990 [Bof],Ufj,N ANk 4436761083 Zp,Umd,N AUi 4071292925 Zc,N Ai Adf [Bx,Bwe],N AJ 5859442686 [Bwe],N AIf 5099300869 [],N AIf 5099300869 [],N Ai Anh [Bpd,Bx,Bwe],N Azd 5016349310 Zp,UCi,N AJ 5593104382 [Bwe],N AIf 4830916613 [],N AIf 4830916613 [],N Azd 3472857214 [],N Avb 3151843317 [BUf,Be,Bpd],N AQh 2893539838 Zc,N Ai Aqj [⟨ANk,1,0,[AQh]⟩],N ANk 4436761083 [],N Ai Agi [Bpd],N Azd 3279920702 [],UAg,N AQh 2025477886 [],N AUi 1980628990 [],N 2064113473 2064113473 [],UD,R,R,N AA 120683619 Zcb,N AH 180322042 Zh,Uee,Usf,R,R,N AK 104019348 Za,UOc,R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d168 : ¬Viable cfg r168 :=
  close_chunk cfg r168 l168 [r163,r164,r165,r166,r167] (by decide +kernel)
    (closed_cons d163 (closed_cons d164 (closed_cons d165 (closed_cons d166 (closed_cons d167 (closed_nil _))))))
def r169 : St := ⟨ABb,[73,At,As,Aa,Ak,ABb],0,⟨21860044326275994509791087742832502259777081035456512000,10947511806899512695333181167347882218187702795324357007⟩⟩
def l169 : List Step := [
N ABb 87359140 [Bw,Bb,Bc],N AH 109031932 ZM,N Ag Ayi Za,UT,UOc,UVf,ULb,UA
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d169 : ¬Viable cfg r169 :=
  close_chunk cfg r169 l169 [] (by decide +kernel)
    (closed_nil _)
def r170 : St := ⟨Ag,[At,As,Aa,AF,Ak,Ag],0,⟨25738540639379772343419059439848084219756667413200896000,12889863105607101421767273055639467627904121861437321743⟩⟩
def l170 : List Step := [
N Ag AFf Za,Um
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d170 : ¬Viable cfg r170 :=
  close_chunk cfg r170 l170 [] (by decide +kernel)
    (closed_nil _)
def r171 : St := ⟨Ak,[73,At,As,Aa,AF,Ak],0,⟨672498223275479155851888250059574185195208704000,336787170054664911673354703537253057536221318641⟩⟩
def l171 : List Step := [
N 5628286 68946503 [By,Bo,Bjb,Bw,Bb,Bc],N 18308741 224282077 [Bo,Bw,Bb,BY,Bc,Bvb],N 77953786 1028015552 [Bvb,BCc],N 158858734 1946019491 [BCc,Bod,BOd],N 408259189 4235689085 [Bod,BOd,Be],N Aqe 6581754703 [BOd,Be],N Ade 9561072391 [Be,Bhd],N 2370217304 24591004529 [Bhd],N AUc 33285861244 [Bqf],N AZi 41607326552 [],N AUc 9361648474 [],N Ai Asj [Bhd],N AUc 10921923220 [],N Ade 4864405251 Zc,N Ai Aoj [],N Ai AWj [],N Aqe 2219428911 [BOd,Be],N Ade 1845119233 [],Ucd,N Ade 1593512065 [],N Apc 1511516159 [BOd],Ugj,N 40304805 531519615 [BY,Bc,BCc,BCd],N 106055442 1498033118 [BCd,BOd],N Ald 1664922703 [BQe,BOd],N ATh 2019742293 [BOd],N Ade 1677381121 [],Ugj,Ugj,N 100911616 1425376576 [BCc,BCd,BE],N Apc 2210389223 [BCd,BE,Be],N Ald 2729381481 [BE,BQe,Be],N AS 5569993122 [BQe,Be],N 1304322221 13532343042 [Be,Bhd],N 3322033668 40694912433 [Bhd],N AUc 66571722488 [Bqf,Brf],N AZi 104018316381 [],N ASh ASh [],N AUc 15602747458 [],N Ai Agj [Bhd],N AUc AUc [],N ATh 3930309328 Zc,UQb,UAb,N AS 2885659087 Zc,URb,Ud,N Ald 1501159814 [BE,BQe],N AS 2147467228 [BQe],N ATh 2183505182 Zc,Un,N ATh 1855979404 [],Uki,N Apc 601355891 [BCd],N Ald 518582481 [],N Ald Ald [],N Ag 468844531 [BY,Bc,BCc],N 76284938 1006007619 [],N 73586880 970426980 [BCc,BE],N Apc 1397746126 Zs,Uki,N AS 1140841964 [],N Apc 503838720 [],N Anb 320994019 [Bc,Bvb],N Ad 536866808 [Bvb,BCd,BE],N Ayb 612256252 Zs,UIe,N Ald Ald [],N AS AS [],N Ayb 325261133 [],N Ad Ang [Bvb,BCc],N Ayb 325261133 [BCc],N Apc 341310100 [],N Apc 325057238 [],N Ayb 200896582 [],N Az 91228637 [Bjb,Bw,Bb,Bc],N ABb 117833260 [Bw,Bb,Bc],N AH 165644666 ZM,N Ag Axj Za,N Ad 360707386 [],UKe,N Ag 155484155 Za,UAc,Uzc,N AH 115322236 ZM,N Ag ALi Za,UAc,UBg,N Ag AYe Za,Une,UX,R,N AH Aki ZM,UVf,ULb,UA,R,Ul
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d171 : ¬Viable cfg r171 :=
  close_chunk cfg r171 l171 [r169,r170] (by decide +kernel)
    (closed_cons d169 (closed_cons d170 (closed_nil _)))
def r172 : St := ⟨Ar,[23,73,127,At,As,Ac,Ar],0,⟨7663305240845710149544322528513348659735647542575104000,3837783842290473147791921229443958634947258397197815247⟩⟩
def l172 : List Step := [
N Ar 99548779 [BH,Bw,Bg,BOb,Bb,BY,BA],N AZ 168623432 [Bw,Bg,BOb,Bb,BA,Bvb],N AH 253708920 [Bg,BOb,Bb],N 34030852 512589708 [BOb,Bb,Bdb],N 3358553304 34844990529 [Bx,Bdd],N 15852058193 164465103752 [],N Axd 45809826491 [],N 307027651 4336765570 [BO,⟨Aaj,14,0,[23,At]⟩,Be,BAd,Bx],N Aib 6241075055 [⟨Aaj,14,0,[23,At]⟩,Be,Bx],N Aaj 6992635900 [Be,Bsf,Bx],N Ai Asj [Bsf,Bx],N Abj 13261895669 Zp,N AJ 17045651452 [],N AJ 13050576892 [],N Abj 8198262777 Zp,Uce,N AJ 7723810814 [],N Ai 8724152315 Zp,Uce,Ubg,N Aaj 4460819453 [Be,Bsf,Bx],N Ai AWj [Bsf,Bx],N Abj 6992635898 Zp,N AJ 7990149118 [],Ubg,N Abj 4581382140 Zp,Ude,Umd,N Ai Adf [BAd,Bx],N Ace 5788093805 Zp,UBi,UBi,N Ace 3858729203 [],Umd,N Avb 474675198 [],N Aec 356684230 [],N Ag 468844531 [],N Af 253753387 [BOb,Bb,BA,Bvb],N Aec 356684230 Zr,N AK 565865255 [],N Ag 468844531 Zr,N AK 753100082 [],N AK 299575723 [],N Ayb 229596094 [],N Aec 169747314 Zr,N AK 191395600 [],N Ag Azj Zr,N AK 266289532 [],Uhj,Upd,N AH 121612540 [Bg,BOb,Bb,BY],N Af AOj [BOb,Bb,BY],N Aec 169747314 [BY],N Anb 223476848 [],N Ag Auj [BY],N Anb 292551511 [],N Anb 199097555 [],N Aec 111732409 [BY],Uij,N Ag ALi [BY],N Anb 186907909 [],Uij,N Af 121633855 [BOb,Bb,BY,BA],N Aec 111732409 [BY,BA],N Anb 138149324 Zr,N AK 133144766 [],N AK 99858574 [],N Ag ALi [BY,BA],N Anb 186907909 Zr,N AK 191395600 [],UCg,N Anb 138149324 Zr,Ujj,N AK 112340896 [],N Aec 85948007 [BY,BA],N Anb 89390739 Zr,UF,UF,N Ag AYe [BY,BA],N Anb 130022894 Zr,N AK 128983992 [],N AK 108180122 [],N Anb 101580385 Zr,Ukj,Ulj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d172 : ¬Viable cfg r172 :=
  close_chunk cfg r172 l172 [] (by decide +kernel)
    (closed_nil _)
def r173 : St := ⟨ABb,[23,73,127,At,As,Ac,ABb],0,⟨30653220963382840598177290114053394638942590170300416000,15351136785940245458671198252936582023140077219356165999⟩⟩
def l173 : List Step := [
N ABb 56885022 [Bw,Bg,BOb,Bb],N AH 67096574 [Bg,BOb,Bb],N Af Aig [BOb,Bb],N Aec 60163605 [],Uec,Umj,Ube,N Af 67108334 [BOb,Bb,BA],Umj,N Ag AIh Zr,UF,UF,Unj,Uvb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d173 : ¬Viable cfg r173 :=
  close_chunk cfg r173 l173 [] (by decide +kernel)
    (closed_nil _)
def r174 : St := ⟨Af,[23,73,127,At,As,AF,Af],0,⟨31641910187228222722729399762149205354987865921028096000,15846272484700380586511570230967063545868087042359410279⟩⟩
def l174 : List Step := [
N Af ADi [BOb,Bb],Unj,Uvb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d174 : ¬Viable cfg r174 :=
  close_chunk cfg r174 l174 [] (by decide +kernel)
    (closed_nil _)
def r175 : St := ⟨Ag,[23,127,At,As,AF,Ac,Ag],0,⟨36091837771141584012584298397812481243235687205961728000,18074796828400025972819137999042495536648871370826272751⟩⟩
def l175 : List Step := [
Ujb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d175 : ¬Viable cfg r175 :=
  close_chunk cfg r175 l175 [] (by decide +kernel)
    (closed_nil _)
def r176 : St := ⟨Ac,[23,73,127,At,As,AF,Ac],0,⟨943009827787362294983126977314687264931971072000,472259450955834504445053582494450347876854968337⟩⟩
def l176 : List Step := [
N Ac 51379819 [BLb,BS,By,Bjb,Bw,Bg,BOb,Bb],N 12299513 150669034 [Bjb,Bw,Bg,Bb],N ABb 245824560 [Bw,Bg,Bb,Bvb],N 48233606 636080678 [],N 48221457 635920464 [Bvb],N Ayb 755753810 [],N 40963209 540202318 [],N Ayb 220029590 [],N AH 239031544 Zv,N 46096364 607895800 [],N 39419464 519844181 [],N Af 239073439 [Bb,Bvb],N 39411349 519737164 [],N Ayb 220029590 [],UZd,N AW 92305795 [By,Bzb,Bjb,Bw,Bg,Bb,BA],N 56141884 740371095 [BY,BA,Bvb,BCc,Bdb],N 411504525 5040930431 [⟨2080366303,5,0,[Anb]⟩,Be,Bx],N 2080366303 6371121802 [Be,Bx],N Ai AYg Zp,N AJ 11452547068 [],UDi,N Ai Abl Zp,N AJ 8256487422 [],UCi,N 358324101 3717612547 Zc,Uzd,N Ayb 1023615920 [BCc],N Apc 1625286193 [Bod],N Aqe 1683704691 [],N Apc 942665992 [Bdb],Uoj,ULi,N AWb 170483141 [Bjb,Bw,Bg,Bb,BA,Bvb],N ABb 306772798 [Bw,Bg,Bb,BA,Bvb,Bdb],N 71735322 946009558 [Bdb],Uoj,N 71708453 945655223 [Bvb,Bdb],N Ayb 1588039653 [BO,Bod],N Aib 1744816682 [Bod],N Aqe 2066364848 [],N Aqe 1683704691 [],Uoj,N 56754169 748445603 Zr,N 384821567 3992523757 Zc,UQb,N AK 386951975 [],N Ayb 277428614 [],Ufd,N AH 285160439 Zv,N 67107852 884984798 [Bdb],N Avb 987324412 [],N 53833252 709926010 [],N Af 285210419 [Bb,BA,Bvb],N 53818118 709726430 Zr,N 280910011 2914441363 [BO,Be],N Aib 3892283368 Zc,UQb,UNc,N AK 357826558 [],N Ayb 267862110 [],N Ag Axj Zr,N AK 328701140 [],N AK 178913278 [],Upd,N ABb 111738436 [Bw,Bg,Bb,BA],N AH 165644666 Zv,N Af 253753387 Zh,N 41042402 541246676 [],Urf,N Af AOj [Bb,BA,Bvb],N Ag Azj Zr,N AK 266289532 [],Uhj,Upd,N Ag AFk Zr,UCg,N AK 104019348 [],N AH 109031932 Zv,N Af Aai Zh,UZd,Ueg,N Af 109051042 [Bb,BA],N Ag AFk Zr,UCg,N AK 104019348 [],N Ag AHi Zr,N AK 95697800 [],N AK 74893930 [],R,R,N AH 56612734 [Bg,BOb,Bb],N Af 67108334 [BOb,Bb],Umj,Ube,Unj,Uvb,R,N Aec 38676603 [],R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d176 : ¬Viable cfg r176 :=
  close_chunk cfg r176 l176 [r172,r173,r174,r175] (by decide +kernel)
    (closed_cons d172 (closed_cons d173 (closed_cons d174 (closed_cons d175 (closed_nil _)))))
def r177 : St := ⟨AW,[73,127,As,Aa,AF,AW],0,⟨1694152758340146554530421236247519810046394368000,848432023176500186887237631532144666966010928049⟩⟩
def l177 : List Step := [
N AW 33908251 [By,Bzb,Bjb,Br,Bw],N Ar 47234879 [Bzb,BH,Br,Bw,Bb],N AWb 67816498 [BH,Br,Bw,Bb,BY,BA,Bc],N AZ 94469754 [Br,Bw,Bb,BA,Bc],N AA 108199107 Zcb,N AH 150967291 Zh,N Ag Axj [],Ueg,N AH 127902844 ZM,N Ag Ark Za,N Ad 218102140 [],UR,N Ag 124387324 [BA,Bc],N AK 112340896 Za,Uzc,Uzc,N AK 83215478 Za,UE,UCc,N AA 62422561 Zcb,N AH AUh [Bb,BY],N Ag AJd [BY],N Anb 113770032 [],N Anb 85327523 [],N Ag AIh [BY],N Anb 81264308 [],N AH AUh [Bb,BY,Bc],N Ag AYf [BY,Bc],N Anb 101580385 Za,ULb,Uld,N Anb 81264308 Za,Um,Uo,N Ag Abh [BY,BA,Bc],N Anb 77201092 [BA,Bc],UF,Uo,UF,Ue,N Anb Anb [],UF,Ueb,N AZ 61964032 [Br,Bw,Bb],N AA 60341809 Zcb,N AH AUh Zh,Uec,UQd,N AH AUh ZM,UPd,UX,Ue,N Ag ADh [BA,Bc],UF,Ue,N AA 41615041 Zcb,N AH 46128894 Zh,UFb,Uqb,N AH 52419198 Zh,N Ag 57409534 [],UFb,N AWb 40501519 [Bjb,Br,Bw,Bb],N ABb 40632158 [Br,Bw,Bb],Uu,UDg,Udb,UB,Uu,N AH 39838590 Zh,UB,UB,N ABb ABb [],Uu,Uoe
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d177 : ¬Viable cfg r177 :=
  close_chunk cfg r177 l177 [] (by decide +kernel)
    (closed_nil _)
def r178 : St := ⟨AF,[23,73,127,At,As,Aa,AF],0,⟨224832778557843243114210756315920203776000,112596313150922890877831590399011019525647⟩⟩
def l178 : List Step := [
N 1953129 27587947 [Bp,Bi,Ba,BLb,BS,By,Bq],R,R,R,N Abc 39331828 [By,Bq,Bjb,Bw,Bb],N Ar 61456134 [Bq,BH,Bw,Bb],N Av 91192640 [BH,Bw,Bb,BY],N 19152412 198706274 [Bw,Bb,Bvb],N 44632971 504910483 [],N 38336681 397743065 [],N Ayb 162630566 [],N AH 121612540 [Bb,BY],N Ag ACh [BY],N Anb 247856141 [],N Anb 150338970 [],N Ag AYe [BY],N Anb 150338970 [],N Anb 97517170 [],N AZ 94469754 [Bw,Bb,Bc],N AH 115322236 ZM,N Ag 155484155 Za,UAc,UBg,N Ag AYe Za,Une,UX,N AH AUh [Bb,BY,Bc],N Ag AVg [BY,Bc],N Anb 93453954 Za,UCc,UE,N Anb 77201092 Za,Uo,Ue,N Ag ADh [BY,Bc],N Anb 73137877 Za,Ue,Ul,N Av 43712174 [Bjb,Bw,Bb],N ABb 46726982 Zcb,N AH 52419198 Zh,Uvb,UFb,N AH 46128894 Zh,UFb,Udb,N ABb 40632158 Zcb,UDg,Uqb,UB,N AH 39838590 Zh,UB,UCf,R,N Ar 36568939 [Bq,BH,Br,Bw,BOb],N Av 41451199 [BH,Bw,Bb],N AZ 49774386 Zcb,N AH 54515966 Zh,UIb,Uef,UDg,Uqb,UB,N AZ 43679563 [Br,Bw,BOb,Bb],N AA 39534289 [Bw,BOb,Bb],N AH 39838590 [BOb,Bb],Uqd,UB,Uqd,UCf,N AH 46128894 [BOb,Bb],Uqd,Ucb,Uqd,Udb,Uu,N AH 37741822 [BOb],Uqd,Uqd,N Av 30146327 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d178 : ¬Viable cfg r178 :=
  close_chunk cfg r178 l178 [r168,r171,r176,r177] (by decide +kernel)
    (closed_cons d168 (closed_cons d171 (closed_cons d176 (closed_cons d177 (closed_nil _)))))
def r179 : St := ⟨AAd,[73,127,As,Ajc,Ac,AAd],0,⟨29803566281146464790727169803842772885976869032317646012416000,14925628230127920149912030569538549075086520247433020614862099⟩⟩
def l179 : List Step := [
N AAd 81264482 [Bw,Bg,Bb,BA],N AH 102741628 Zv,Upj,UZc,UBc,N Af ATi [Bb,BA],N Ag ADg Zr,N AK 128983992 [],Ukj,N Ag AJd Zr,Ulj,Uqj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d179 : ¬Viable cfg r179 :=
  close_chunk cfg r179 l179 [] (by decide +kernel)
    (closed_nil _)
def r180 : St := ⟨AH,[31,73,127,Ajc,Ab,Ac,AH],0,⟨30759397079394232639915666173366534332228376382206621253632000,15404308380344190092588475731069003667579718208757251018743341⟩⟩
def l180 : List Step := [
N AH 96451324 Zv,N Af 121633855 Zh,N Ag ALi [],UJb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d180 : ¬Viable cfg r180 :=
  close_chunk cfg r180 l180 [] (by decide +kernel)
    (closed_nil _)
def r181 : St := ⟨Af,[31,73,127,As,Ajc,Ab,Af],0,⟨30764788271184014523507541386703781085978478409860830461952000,15407008289680139908379202102203800676487069238127766796076181⟩⟩
def l181 : List Step := [
N Af APj [Bb,BA],N Ag AYe Zr,N AK 108180122 [],Ulj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d181 : ¬Viable cfg r181 :=
  close_chunk cfg r181 l181 [] (by decide +kernel)
    (closed_nil _)
def r182 : St := ⟨Ag,[31,127,As,Ajc,Ab,Ac,Ag],0,⟨35091362714102888686572490656728758537371582799015770587136000,17573757162027555544937685229357486775892995947521406075282989⟩⟩
def l182 : List Step := [
N Ag AYf Zr,N AK 83215478 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d182 : ¬Viable cfg r182 :=
  close_chunk cfg r182 l182 [] (by decide +kernel)
    (closed_nil _)
def r183 : St := ⟨Ac,[31,73,127,As,Ajc,Ab,Ac],0,⟨916869352003721699298505669599788052738440077246464000,459168254413233978014688968502892671318202273897241043⟩⟩
def l183 : List Step := [
N 5536831 78207737 [Bxe,Bd,BYd,BVc,Bqd,Bw,Bg,Bb,BA],N AJf 108671546 [Bd,Bg,Bb],N 16816533 206002529 Zv,N 33712339 444581470 [Bb,⟨275033047,3,0,[73,Ajc]⟩,Bdb],N 282912241 3465674952 [BO,⟨1913928607,5,0,[127,Ajc]⟩,Be],N Aib 4831800043 [⟨1913928607,5,0,[127,Ajc]⟩,Be,Bx],N 1913928607 5143683130 Zc,N Ai AVk [],N Ai AJg Zp,N AJ 7457472510 [],Ude,N 1913928607 3229754524 Zc,Usb,N Ai AVh Zp,Ude,N 275033047 378170439 [],N Avb 379740158 [],Urj,Upj,UZc,UBc,N Ah 119537428 [BYd,BVc,Bw,Bg,Bb,BA],N Aee 144168645 [Bw,Bg,Bb,BA],N AH 224354168 Zv,N 36838505 485807784 [Bb,Bdb],N 982853953 12039960924 [BO,Be,⟨3737435263,7,0,[Aee]⟩,Bx,Bdd],N 11612347551 142251257499 [⟨118663569631,5,0,[127,Aee]⟩],N 118663569631 118663569631 [],N Ai 26306674675 [⟨3737435263,7,0,[Aee]⟩,Bx,Bdd],N 3737435263 49287427530 [Bx,Bdd],N 20178883400 285026728025 [],N Axd 72443446544 [],N AJ 44212158453 [],N Axd 27698964855 [],N 3737435263 16818458683 [Bx,Bdd],N AJ 24769462265 [],N Axd 15980172031 [],N AJ 15447621628 [],N Axd 10653448021 [],N Avb 417714174 [],N Ag 432963572 [],N Af 224393491 [Bb,BA,Bvb],N Ag 432963572 Zr,N AK 690688473 [],N AK 253807210 [],N Ayb 191330078 [],N Ag ACg Zr,N AK 228842566 [],Ujj,N Atd 145133563 [Bw,Bg,Bb],N AH 209676793 Zv,N Af 411038545 [Bb,⟨275033047,3,0,[73,Ajc]⟩],N 234763411 2875851784 [BO,Be],N Aib 3690958366 Zc,Usb,UAb,N 275033047 360980873 [],Urj,N Af Aik [Bb,Bvb],Urj,N Ayb 181763574 [],UZc,N AH 165644666 Zv,N Af 239073439 Zh,N Ag 432963572 [BWc],N Apd 455081982 [],UZd,N Af AOj [Bb,BA,Bvb],N Ag Auj Zr,N AK 253807210 [],Uhj,Upd,N Ag ALi Zr,UCg,N AK 112340896 [],N Aee 83946299 [Bw,Bg,Bb,BA],N AH 109031932 Zv,N Af Aai Zh,UZc,N Ag Ayi [],N Af 109051042 [Bb,BA],N Ag Ayi Zr,Ujj,N AK 95697800 [],N Ag AJd Zr,Ukj,Uqj,N Atd 86676988 [Bw,Bg,Bb],N AH 102741628 Zv,Upj,UZc,UBc,N Af ATi Zh,UBc,Utb,R,R,R,R,Uqj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d183 : ¬Viable cfg r183 :=
  close_chunk cfg r183 l183 [r179,r180,r181,r182] (by decide +kernel)
    (closed_cons d179 (closed_cons d180 (closed_cons d181 (closed_cons d182 (closed_nil _)))))
def r184 : St := ⟨Ab,[31,73,127,As,Aa,Ajc,Ab],0,⟨218600355914857619939409191773873523876954112000,109475104115407415976385161689097502597758293133⟩⟩
def l184 : List Step := [
N 2386468 33708860 [Ba,Bwb,Bxe,Bd,BYd,BVc,Bqd,Br,Bw],R,N ADb 43679405 [BKc,Bd,Bw,Bb],N Aed 52821603 [Bd,Bw,Bb],N Ah AUf [Bw,Bb,BA],N AH Aki Zh,Utb,N Ag AFf Zr,UF,UF,N AH 58709502 Zh,N Ag 66977790 [],N Ag 57409534 [],N Ah 51380122 Zcb,N AH 58709502 Zh,N Ag 66977790 [],Ujb,N AH 44032126 Zh,Udb,Uqb,N AJf 34531145 [Bd,Br],N Ah Aoi [Br,Bb],Usi,Uqb,Uu,N Ah Aoi [BYd,BVc,Br,Bw,Bb],N Aee 34673471 [Br,Bw],Uu,N AH 35645054 [],N Atd 34267646 [Bw],N AH 35645054 [],N AA 35372785 [Bw],Uoe,UDg,UB,UB,N Aee Aee [],N Atd Atd [],N AAd AAd [],Uu,Uoe
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d184 : ¬Viable cfg r184 :=
  close_chunk cfg r184 l184 [r183] (by decide +kernel)
    (closed_cons d183 (closed_nil _))
def r185 : St := ⟨Ajc,[31,73,127,As,Aa,Ajc],0,⟨416947089986529579047029861018893287424000,208807588430396740671397844480403867724659⟩⟩
def l185 : List Step := [
N Ajc 5327587 [Bf,BZd,Ba],R,N 1704597 14489074 Zb,N Ac Aij [],Uyb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d185 : ¬Viable cfg r185 :=
  close_chunk cfg r185 l185 [r184] (by decide +kernel)
    (closed_cons d184 (closed_nil _))
def r186 : St := ⟨ANb,[73,127,At,As,Aa,Ab,ANb],0,⟨338896742438036739956857070896163368917270528000,169719687652335026841522606123382602966261394929⟩⟩
def l186 : List Step := [
N 852693 12044288 [Bh,Bp,Ba,BLb],N 4564591 64474847 [BLb,Bye,Br,Bw,Bb],N 37308750 492009140 [Bb,Bc,Bvb,Btf,⟨426384823,3,0,[73,ANb]⟩],N 1480825006 18140106323 [BT,Be,Bwe],N 4770158969 58434447370 [],N 4770128654 67378067237 [],N AIf 23081046042 [],N 84018870 1107998847 [Bvb,Btf,⟨426384823,3,0,[73,ANb]⟩,BE,Bwc],N 186258728 2281669418 [Btf,BE,Bod,BT,Be],N Acj 3878349621 [BE,Bod,BT,Be],N 1203210789 12483311935 [Bod,BT,Be],N 69165641465 717593530199 [],N 2736375292 28389893654 [BFd],N AQe 30612812598 [],N 2736365317 33520475133 [BFd],N AQe 39184400126 [],N Aqe 5510306263 ZC,N Alb 7381953916 Zc,N Ai Alk [],UCe,N Alb 4563389693 Zc,UZf,UQb,N AS 2885659087 [Bod,BT,Be],N Aqe 3750069539 ZC,N Alb 4563389693 Zc,UZf,UQb,N Alb 3221216254 Zc,Usb,UNc,N Aqe 2219428911 ZC,Uy,UZ,Un,Uy,UD,UD,N Acj 1495267324 [BE,Bwc],N AS 1946142175 [Bwc],N AOc 2105010293 [],N AOc 1530916577 [],N 426384823 1225856365 Zs,Ucf,N AS 1342167017 [Bwc],N AOc 1416097833 [],N AOc 1071641604 [],N Ayb 526157716 [Btf],N Acj 584088798 [],N Acj 490634590 [],N 426384823 426384823 [],N Abg 80312206 [Br,Bw,Bb,BA,Bc],N AA ADk Zcb,N AH 109031932 Zh,N Ag Ayi [],Utb,N AH 96451324 ZM,N Ag 124387324 Za,UBg,UCc,N Ag AYf [BA,Bc],N AK 87376252 Za,UE,Uld,N AK 70733156 Za,Ul,Um,N AA 64503313 Zcb,N AH AUh Zh,Uec,UYc,N AH AUh ZM,UPd,UE,Uo,N Ag Abh [BA,Bc],UF,Ue,N Ay 18674104 [Ba,Bd],N Ac Ack [Bd,Bye],N Ah ALg [Bye],N Abg 29204438 [],N Abg 26283994 [],UG,N Ac Ahg [BLb],N Abc 16902934 Zg,UI,Usj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d186 : ¬Viable cfg r186 :=
  close_chunk cfg r186 l186 [] (by decide +kernel)
    (closed_nil _)
def r187 : St := ⟨Ab,[23,31,73,127,At,As,Aa,Ab],0,⟨464170897667805405139015754974803001344000,232457376552791324663677997076311140314639⟩⟩
def l187 : List Step := [
N Ab 6422515 [BZd,BMb,Bh,Bp,Bi,Ba,BLb,Bpc],N 1245830 15261417 [Bp,Ba,BS,Bq],N Ay 29649236 [Ba,Bq,Bd],N 5473085 67045291 [Bd,Bw,Bg],N Ah 104857393 [Bw,Bg],N AH 134193148 Zd,Uie,Uid,N AH Aki Zd,UYf,N Af Ath [],N Av 30146327 Zg,N Ah AHe [Bw],N AH 37741822 [],N Ah Ayj [Bw],Uoe,N Ac Ayf [BS,Bd],N AW 24489292 [Bzb,Bd],N AWb 27314978 Zg,N Ah Ayj [Bw,Bg],Uoe,UP,UMc,UWb,N AW 15070334 [Bzb],Utj,Ubc,R,N Ae Adk [Bp,Bi,Ba,BLb,Bpc,BS,Bwb],N Ay 14087482 [Bi,Ba,Bpc,Bwb,Bq],Uuj,N Ac Ayf [Bxe],N AJf 20312438 [],Uvj,Uwj,N Ac AOh [Bpc,Bxe],Uxj,N AJf AJf [],N Atc 12314933 [],N ADb 12697501 [],Ub,N Ak Ask [Ba,Bwb],N Ac Atj [],N ADb 10158001 [],N Ac AOd [BLb,Bpc,BS],Usj,N Atc 10141710 [],N AW 11302750 [],N Abc 10076749 [Bwb],N ADb 8634301 [],N Atc 8330690 [],N AW 9418958 [Bwb],Uyj,N ADb 9142201 [],N Ay 7535164 [Bi,Ba,Bpc],Uyh,UM,N Ac Aif [Bpc],N Atc 6157466 [],Urd,Ujg,UEc,N Ac Aie [BLb,Bpc],Uzj,Urd,N Abc 5851015 [],Urd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d187 : ¬Viable cfg r187 :=
  close_chunk cfg r187 l187 [r186] (by decide +kernel)
    (closed_cons d186 (closed_nil _))
def r188 : St := ⟨AUd,[23,At,As,Aa,AUd],0,⟨508892746584415211648400371534398488576000,254854178150366128109235545412075294188097⟩⟩
def l188 : List Step := [
N AUd 3843981 [BRe,Bp],N Aih 5676154 [Bp,Ba],N Ay 7043740 Zb,USb,Uhb,N Ay 4259006 Zb,UN
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d188 : ¬Viable cfg r188 :=
  close_chunk cfg r188 l188 [] (by decide +kernel)
    (closed_nil _)
def r189 : St := ⟨ANb,[73,127,At,As,Aa,ANb],0,⟨646394238353799323953355924408270585856000,323715231642850245841538329432891914097167⟩⟩
def l189 : List Step := [
N ANb 3924346 Zz,N Ay 4422814 Zb,Ui
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d189 : ¬Viable cfg r189 :=
  close_chunk cfg r189 l189 [] (by decide +kernel)
    (closed_nil _)
def r190 : St := ⟨Ay,[23,31,73,127,As,Aa,Ay],0,⟨2320401196446773309479122704800797425664000,1162061646686600484423225412499689918024719⟩⟩
def l190 : List Step := [
N Ay 3276158 Zi,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d190 : ¬Viable cfg r190 :=
  close_chunk cfg r190 l190 [] (by decide +kernel)
    (closed_nil _)
def r191 : St := ⟨Aa,[23,31,73,127,At,As,Aa],0,⟨885335727058039484289199361753088000,443378105031769478670419058790912497⟩⟩
def l191 : List Step := [
N 224730 3174311 [BIb,Bae,BZb,BLc,Bf,BZd,BMb,Bp,Bi],R,N 592108 6143120 [Bp,Ba],N Ay 8026588 Zb,Ufb,Ux,N 470981 5769517 [Bf,Bp,BG,Ba,BLb],N 4632380 65432367 [BLb,Bwb,Bxe,Bd,Brd,BVc,Bqd,Br,Bw],N 42377533 558853716 [Bc,BWc],N 114993627 1624284981 [BWc,BE,⟨Ajl,3,0,[31,Abc]⟩],N Apd 2697986037 [BE,Be],N AS 4060055227 Zc,UQb,UZ,N AS 2046804701 [⟨Ajl,3,0,[31,Abc]⟩],N Ajl 1854121917 [],N Ajl Ajl [],N Apd 650117117 [],N 10774004 131981549 [BKc,Bd,Bw,BA],N 31960989 421485542 [Bw,BA],N 675510551 8275004249 [Be,Bx,⟨Akl,7,0,[127,Abb]⟩],N Ai 14361296888 [Bx,⟨Akl,7,0,[127,Abb]⟩],Uig,N Akl 13974405374 [],Uce,N Akl Akl [],N AK 690688473 [],N 30110290 397079449 [Bw,BA],N 293819016 3599282946 [BSe,Be],N Adg 3354172010 Zc,Usb,N Ai Are Zp,Uwf,N AK 628276864 [],N AH 194999417 [],N AK 133144766 [],N AJf 80234132 [Bd,Br,Bc],N Ah 134217464 ZP,N AA 164379412 [],UR,N AA ADk [],Um,N Ah AEk [Brd,BVc,Br,Bw,BA,Bc],N ABd 118064609 [Br,Bw,BA,Bc],N AA 133168132 [Bw],N AH 224354168 [],N AH 165644666 Za,UKe,N AK 108180122 Za,Une,UBg,N Atd 98771452 [Bw,Bc],N AH 127902844 Za,UR,UNd,N AA 101956850 [Bw],N AH 127902844 [],N AH 115322236 Za,Ukc,N AK 83215478 Za,Um,UX,N ABd 73631692 [Br,Bw,BA,Bc],N AA 76987825 [Bw],N AH 96451324 [],N AH 90161020 Za,UX,UF,Ue,N Atd 68535293 [Bw,Bc],N AH Aki Za,Um,Ueb,N AAd 69074809 [Br,Bw,BA,Bc],N AA 64503313 [Bw],N AH Aki [],N AH Aki Za,Um,UF,Ueb,N AA 66584066 [Bw],N AH AUh [],N AH AUh Za,Uo,N Ay 7043740 ZR,N AY 8596457 [Ba,Bwb],UNb,Uyj,UBd,N AY 6662254 [Ba,BLb],N Ac ATf [BLb],Uzj,Usd,N Ac APf [BLb],Usd,Usd,R,R,R,R,R,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d191 : ¬Viable cfg r191 :=
  close_chunk cfg r191 l191 [r178,r185,r187,r188,r189,r190] (by decide +kernel)
    (closed_cons d178 (closed_cons d185 (closed_cons d187 (closed_cons d188 (closed_cons d189 (closed_cons d190 (closed_nil _)))))))
def r192 : St := ⟨Ajc,[31,73,127,As,Ajc],0,⟨3181053848163830406547774208212992000,1593087627548403084369523727448511629⟩⟩
def l192 : List Step := [
N Ajc 1089064 [Bf,BZd],N Ab Ami [BZd,Bh],N AUd 1329226 [Bh,BRe],N Ae ASf [BRe],N Aih 1508851 [],N Aih 1365151 [],URc,N AUd AUd []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d192 : ¬Viable cfg r192 :=
  close_chunk cfg r192 l192 [] (by decide +kernel)
    (closed_nil _)
def r193 : St := ⟨Ab,[23,31,73,127,At,As,Ab],0,⟨3541342908232157937156797447012352000,1773522568323971928677419086421185009⟩⟩
def l193 : List Step := [
N Ab Asg [BZd,BMb,Bh],N AUd 1221451 [Bh,BRe],N Ae AFe [BRe],N Aih 1293301 [],N Aih 1221451 [],N ANb 1368958 Ze,UDb,UDb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d193 : ¬Viable cfg r193 :=
  close_chunk cfg r193 l193 [] (by decide +kernel)
    (closed_nil _)
def r194 : St := ⟨As,[23,31,73,127,At,As],0,⟨6754575554336849092782587904000,3382732298004665247617085845007⟩⟩
def l194 : List Step := [
N 82786 1014128 [BJ,Bl,BI,BIb,Bae,BZb,BLc,Bf,BZd,BMb],N 682912 8365672 [Bp,BLb],N Ay ASj [],N Abc 7476297 [],R,N 185515 2272558 [BIb,Bae,BLc,Bf,BMb],N 688412 8433047 [Bp,Bi,BLb,BS,By],N Ay ASj [Bi,By],N Ak 14768570 ZB,N Ar 17268665 Zx,UEg,N Ar 12189646 [],N Ak 9160252 ZB,N Ar 9650136 [],N Abc 7801354 [],Ukb,Upe,N 380300 3232550 [Bf,Bp],N 1384760 14366885 Zz,N 2935978 30460771 Zg,N Ah AHe [Bw],N AH 37741822 [],Uqe,N Ajc 3149457 Zf,N 735484 9009679 Ze,N 2463238 30174665 [Bxe,BYd],N AJf 28437414 [],N Aee Aee [],N Ab 4194296 [BMb,Bh,Bp,Bi],N ANb 5840888 [Bh,Bp,BLb],N Ae Adk [Bp,BLb],N Ay 16380793 [],N Abc 10401806 [],N Ay 7043740 [],Usd,N Ae 5636079 [Bp,Bi,BLb],N Ay 6552317 [Bi,Bpc],UXc,Urd,N Ak 5421374 [],Usd,N Ay 4422814 Zi,UKb,Ulf,N ANb 2509756 [],N AF 1476089 [BZb,BLc,Bdc,Bf],N Abb 1746155 [Bdc,Bf],N Auc 2729967 [Bf,Bp],N Ab 6422515 [Bh,Bp,BG,BLb],N Ae AIk [Bp,BG,BLb],N Ay 20967416 [BG],N AY 38898969 [Bw],N AH 39838590 [],N AY 18482383 [BLb],N Abc 20803612 [],Usj,N Ay 8026588 [BG],N AY 9885925 [],N AY 7306988 [BLb],Uzj,Usd,UHc,N Ab 3276793 [Bh,Bp],N Ae 4194292 [Bp,BG],N Ay 4586622 [BG],Ubi,N AY 4298228 [],Uqe,N Ajc 1707182 [Bdc,Bf],N Auc 2507760 Zf,N Ab 5930996 Ze,N Ae Adk [],N Ab 3047417 Ze,UAj,N Auc 2031604 Zf,N Ab AXi [Bh,Bp,Bi],N Ae 4259827 [Bp,Bi],N Ay 4750430 Zi,N Ak 4299710 [],UKb,N Ay 3439966 Zi,Ua,Ua,UJd,N Ae 2818039 Zz,Utd,N Acg 905507 Zf,Uxg,UDb,N Abb 1074557 Zf,Uyg,Uoc,R,R,N AUd 718501 [],N ANb 867006 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d194 : ¬Viable cfg r194 :=
  close_chunk cfg r194 l194 [r191,r192,r193] (by decide +kernel)
    (closed_cons d191 (closed_cons d192 (closed_cons d193 (closed_nil _))))
def r195 : St := ⟨Ae,[At,Am,AI,AL,AF,Ae],0,⟨100553257173031759671603202547208711496388321476608000,50357160673377119889886488298043234751571698750348189⟩⟩
def l195 : List Step := [
N Ae 7012331 Zab,N Aw 9048004 [Bp,Bt,By],N Ay 12940826 [Bt,By],N AB 16316069 ZB,N Ar AOk Zx,N AZ 20316076 [],UFg,N AB 10976264 ZB,UBj,UGg,N Ay 9009436 ZB,UGg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d195 : ¬Viable cfg r195 :=
  close_chunk cfg r195 l195 [] (by decide +kernel)
    (closed_nil _)
def r196 : St := ⟨Ab,[At,Am,AI,AL,AF,Ab],0,⟨95895241702571072400806430969305658443169792000,48024468180448209032548509543964258808467983393⟩⟩
def l196 : List Step := [
N Ab 4456439 [Bm,Bh,BB,Bp],N Al 7011488 [Bh,Bj,BB,Bp],N 1214859 14882022 [Bj,BB,Bp,By,BD],N 2888136 35379666 [By,BD,Bjb],N Ar 54345506 [BD,BH],N AR 107389460 [BH,BY],N 17755629 217506455 [],N Anb 117833247 [],N AZ 80248500 [],N AR 51024826 [Bjb],N ABb 56885022 [],N ABb 36568942 [],N 2488946 30489588 [Bp,Bt,By],N 49426712 651814764 [],N 5233013 64104409 [By,Bjb],N 14697407 180043235 [BH,BY],N 153572529 2169211972 [⟨APk,7,0,[AB]⟩,BT,Be],N APk 2468176355 ZC,UCj,UAd,UZ,Uy,UD,UD,N Anb 235666495 [],N ABb 81264317 [],N Ar 43679566 Zx,N AZ 55869209 [],N Ay 29649236 [By,BD],N Ar 40124252 [BD,BH],N AR 59331193 Zx,N AZ 80248500 [],N AZ 49774386 [],N AR 36192028 [Bjb],N ABb 36568942 [],N Ar 17268665 [BD,BH],N AR 21952541 Zx,N AZ 21331879 [],UDj,N AR 16612734 [],N Ao 9436018 [BB,Bp,By],N Aw 13794497 [Bp,Bt,By],N Ay 24734998 [Bt,By,Bd],N AB 44795027 [By,Bd,Bjb],N Ar 76693192 [BH,Bd,BY],N AZ 122912261 Zg,N 23728648 312921545 [],N Ah 119537428 [BY],Uij,N Anb 77201092 [],N Ah AKg [Bjb],N ABb 60948238 [],N ABb 44695374 [],N Ar 32505724 [BH,Bd],N AZ 40632152 Zg,N Ah AMg [],Uwc,UVb,N AB 18096004 [By,Bd],N Ar 23363488 [BH,Bd],N AZ 24379291 Zg,UVb,Ujc,UG,N Ar 16252862 Zx,N AZ AZ [],N Ay 14087482 [By,BD],N Ar 15237058 ZF,N AR 17206046 [BH,Bd],N AZ 18284468 Zg,Us,Us,N AR 14239486 [],N Ar 9650136 ZF,Uud,N Aw 9048004 [Bp,Bt,By],N Ay 12940826 [Bt,By],N AB 16316069 ZB,N Ar AOk [BH,Bd],N AZ 20316076 Zg,UH,Uxb,UFg,N AB 10976264 ZB,UBj,UGg,N Ay 9009436 ZB,UGg,R,N Aw 5488133 [Bp,Bt],N Ay 6552317 Zn,UEj,N AB 5339804 [],N Ay 5241854 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d196 : ¬Viable cfg r196 :=
  close_chunk cfg r196 l196 [r195] (by decide +kernel)
    (closed_cons d195 (closed_nil _))
def r197 : St := ⟨AF,[At,Am,AI,AL,AF],0,⟨182905658154623169709790098131762806784000,91599578437856000687693018411603298972639⟩⟩
def l197 : List Step := [
N AF 2158583 [Bz,Bdc,Bf,Bm],N 1215379 12609556 [BB,Bp,By,BD],N 2491129 25845463 [Bp,Bt,By],N 50301922 569040492 [],N 5242671 54392711 [By,Bjb],N 14773843 153278620 [BH,BY],N 162349193 1988777614 [⟨APk,7,0,[AB]⟩],N APk 2316288580 Zc,Un,N Anb 199097555 [],N ABb 62979846 [],N Ar 36568939 Zx,N AZ 46726975 [],N Ay 24734998 [By,BD],N Ar 32505724 [BD,BH],N AR 51024826 Zx,N AZ 73137874 [],N AZ 40632152 [],N AR ARk [],N Ar ATj ZF,N AR 16612734 Zx,UEg,Ure,N Auc 3841001 [Bf,Bm,BB,Bp],N 1312814 16081971 [BB,Bp,BD],N 2938079 35991467 [Bt,Bd],N 7711494 94465801 Zg,N Ah 174063273 [],N Ah Arj [],N 2630348 32221763 [BD,Bd],N AR 46871642 Zg,N Ah AWh [],Uwc,N AR 18392670 Zg,UG,N Al 6094097 Zib,N Ao 8387572 Zab,N Aw 12756202 [Bp,Bt],N Ay 24734998 Zn,N AB 44795027 [],N AB 17206037 [],N Ay ASj ZF,Use,N Aw 8158036 [Bp,Bt],N Ay ASj Zn,N AB 14536134 [],UHg,N Ay 7535164 [],N Aw 4449838 Zz,N Ay 5569469 Zn,Ute,N Ay 4259006 [],R,N Al 2817700 Zib,N Ao 3014283 Zab,N Aw 3263214 Zz,N Ay 3603774 [],Uue,UIg,Uve,Utd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d197 : ¬Viable cfg r197 :=
  close_chunk cfg r197 l197 [r196] (by decide +kernel)
    (closed_cons d196 (closed_nil _))
def r198 : St := ⟨AL,[31,At,Am,AI,AL],0,⟨720237124159774956329503599624192000,360697845008903295075400445013421089⟩⟩
def l198 : List Step := [
N 116607 1209797 [Bl,BIb,Bz,Bf,Bm],N 1056753 12945224 [BB,Bp,Ba,Bwb,BD],N Aw 24622437 [Bp,Ba,Bt,Bwb,Brd],N 6974164 85433509 [Bwb,Bc],N 49186808 556425765 [],UE,N Ac Auk [Bt,Brd,Bg],N 13187670 161548957 [Brd,Bg],N 37598388 390083275 [],N Af 268433336 [BWc],N Apd 276299774 [],N ABd 43163405 Zd,UY,UY,N AB 40345190 [Bwb,Brd],N ADb 54345306 [BKc],N Aed 80248204 [],N ABd 38085358 [],N ADb 26410803 [BKc],N Aed 29458201 [],UFj,N Ay 22277879 [Ba,Bwb,BD],N Ac AMf [BD,Bg],N AR 55178009 Zd,URd,Uk,N ADb 23363402 [BD,BKc],N AR ARk [BKc],N Aed 37584601 [],N Aed 25395001 [],N AR 27292348 [],N Ac 17039225 ZF,N AR 20172605 [],N ADb 11681701 ZF,Use,Ure,R,N Aq 2227943 Zm,N Au 3735074 [Bf,BB,Bp],N 1057521 12954632 [BB,Bp,BD],N Aw 24622437 [Bp,Bt,Bd,Brd],N 7007772 85845207 [Bd,Bqd],N Ah ABk [],N AAd 93454154 [],N AB 40345190 [Bd,Brd,Bqd],N Ah AMg [Brd],N ABd 50780477 [],N ABd 38085358 [],N AAd AAd [],N Ah AWd [Brd],UFj,UFj,N Ay 22277879 [BD,Bd],N AR 27292348 Zg,Uxc,UWb,Ure,N Aw 4004854 Zz,N Ay 4914238 Zn,Uhc,UGj,N Ab 4456439 [Bh,BB,Bp],N Ae ATg Zab,N Aw 8158036 [Bp,Bt],N Ay ASj Zn,UJg,N AB 9492986 [],N Ay 8026588 [],N Aw 5043149 [Bp,Bt],N Ay 6060893 Zn,UIc,Uhc,N Ay 4914238 [],N Ab Arg Zo,N Al Aii [Bh,Bj],N Ae Azf Zib,N Ao 2752171 Zab,UIg,Utd,Utd,UHj,UHc,UHc,Unb,Ubb,N Al 1245030 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d198 : ¬Viable cfg r198 :=
  close_chunk cfg r198 l198 [r197] (by decide +kernel)
    (closed_cons d197 (closed_nil _))
def r199 : St := ⟨AB,[23,At,Aa,AF,Aq,Ae,AB],0,⟨413067712284120693147752574349119249083096144492710126435417265799168000,206864375506814367719595247675645072188956280309124366707516504151781577⟩⟩
def l199 : List Step := [
N AB 44795027 [BS,By,Bq,Bjb],N AW 71113138 [By,Bzb,Bjb,Bc],N 16837402 206258174 [BY,Bc],N Anb 292551511 Za,N Ad 448787096 [],N Ad ACk [BCc],N Apc 292551514 [],N AWb 107376122 [Bjb,Bc],N ABb 146275771 Za,UMb,UOc,N ABb 81264317 Za,Um,Ueb,N Ar 76693192 [Bq,BH,BY,Bc],N Av 113802385 [BH,BY],N 20988046 257103563 [],N Anb 130022894 [],N AZ 108691007 Za,UCb,N Anb 77201092 Za,Uo,Ue,N Av 54263389 [Bjb],N ABb 58916630 [],N ABb 48758590 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d199 : ¬Viable cfg r199 :=
  close_chunk cfg r199 l199 [] (by decide +kernel)
    (closed_nil _)
def r200 : St := ⟨Aw,[23,At,Aa,AF,Aq,Ae,Aw],0,⟨87025857882496152559710930709934374526354851495168881796841472000,43582572544995719517461681219301297229123961693217364211327500989⟩⟩
def l200 : List Step := [
N Aw 26847356 [Bp,Ba,Bt,BS,By,Bq],N 6930227 97889456 [By,Bq,Bjb,Bc],N 47080633 709152034 [BY,Bc,BCc],N 170699452 2411129759 [⟨2080366303,5,0,[Anb]⟩,BT,Be],N 2080366303 2470434984 ZC,UCj,N Ai AZj [Bpd],UAg,N Ai Ase [Bpd],UAg,UCj,N Ai Ase [Bpd],UAg,US,N 157756549 2228311254 [BCc,BE,BT,Be],N 401058082 5664945408 [BE,BT,Be],N 1585426661 22394151586 [BT,Be,Bhd],N 6057580277 85563321412 [Bhd,BWf],N 22266123685 314508997050 [Brf],N ASh 474323522719 [],N ALk 107658957469 [],N 6057531391 99949267951 [Bhd,BWf],N 22265463191 367380142651 [Brf],N ASh 565859641139 [⟨AEj,21,0,[Aq]⟩],N AEj AEj [],N ALk 118125800556 [],N AUc 28605037006 [Bqf],N AZi 31205494914 [],N Alb 6979301884 Zc,N Ai Asj [Bhd],N AUc 10921923220 [],N Ai Aoj [],N AS 3355417543 ZC,N Alb 3489650942 Zc,Uxd,UKd,Uy,Ulb,Ulb,N Apc 893907406 [],N 16295519 199620107 [Bjb],N 32676799 430925286 [],N ABb 130022908 Za,UR,UNd,N Ac 51379819 [Bt,BS,By,Bjb,Bg],N 13031446 196286155 [Bjb,Bg],N ABb 337246917 Zd,N 61838780 931446623 [⟨APk,7,0,[AB]⟩],N APk 1025242486 [],N Af 316667450 [],N AW 78177357 [By,Bzb,Bjb,Bg],N 31592583 416627187 [Bg,BY,BCc],N 540411818 6620044770 [BO,BT,Be],N 1088008195 13328100388 ZC,N 2205324030 27015219367 [],N 2205317551 31150110407 [],N Alb 8724127355 Zc,N Ai AZk [],N Ai Asj [],N Anb 796390225 [],N Apc 438827272 [],N AWb 142226267 [Bjb,Bg],N ABb 217382048 Zd,N 35988903 474603657 [],N Af Aik [],N ABb 99548788 Zd,Uid,UYf,N Ar 91930250 [BH,Bg,BY],N AZ 138149318 Zd,Uie,N Af 109051042 [BY],N Anb 117833247 [],N Anb 93453954 [],N ABb 54853414 Zd,UKc,Upi,R,N AW 30611615 [By,Bzb],N Ar 47234879 [Bzb,BH],N AWb 60281332 Zx,N AZ 87359127 Za,UE,N AZ 58916621 [],N AWb 37675832 [Bjb],N ABb 38600550 [],N Ar 36568939 [Bq,BH],N Av 39190225 Zx,N AZ 46726975 [],N AZ 43679563 [],N Av 27885352 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d200 : ¬Viable cfg r200 :=
  close_chunk cfg r200 l200 [r199] (by decide +kernel)
    (closed_cons d199 (closed_nil _))
def r201 : St := ⟨Ae,[23,At,AI,Aa,AF,Aq,Ae],0,⟨36669517000539409517973229392770740574248814913219723264000,18364111508408403978794319014961905452371355233238413115587⟩⟩
def l201 : List Step := [
N 1055739 14912313 [BB,Bp,Ba,BS,By,BD,Bq],R,N Ay 27192117 [Ba,By,BD,Bq],N Ac Auk [By,BD,Bjb,Bg],N Ar 69074663 [BD,BH,Bg,BY],N 10117114 152389029 [BH,Bg,BY],N 26799028 403660359 Zd,N 133116318 2129861088 [BO],N Aib 2281683353 ZC,Uy,Uz,Uz,N Af Aik [BY],N Anb 292551511 [],N Anb 174718263 [],N AZ 101580381 Zd,UBh,N Af Ath [BY],N Anb 85327523 [],N Anb 73137877 [],N AR 63484376 [Bjb,Bg],N ABb 75169493 Zd,UUd,Upc,N ABb 46726982 Zd,UQ,UY,N Ar 32505724 [BD,Bq,BH],N AR 42718459 [Bq,BH],N Av 48234124 Zx,N AZ 65011444 [],N AZ 52821798 [],N Av 34668276 Zx,N AZ 40632152 [],N AZ 37584740 [],N AR ARk Zw,N Av 32407301 [],N Av 25624378 [],N Ac Aff [BS,By,BD],N AW 21663604 [By,BD,Bzb],N Ar 27934606 [BD,Bzb,BH],N AR 36192028 [Bzb,BH,Bg],N AWb 43327207 [BH,Bg],N AZ 55869209 Zd,URd,UY,N AZ 43679563 Zd,UY,Uh,N AWb 32024457 Zx,N AZ 37584740 Zd,Uw,N AZ 30474114 [],N AR 27292348 [Bzb],N AWb 30140666 [],N AWb 22605499 [],N Ar 24887194 [BD,BH],N AR ARk Zx,N AZ 34537329 Zd,UP,N AZ 26410898 [],UIj,N AW 15070334 [By,BD,Bzb],N Ar AOk [BD,Bzb,BH],N AR 21952541 [Bzb,BH],N AWb 22605499 Zx,N AZ 24379291 [],N AZ 22347683 [],N AWb 18837916 Zx,UJj,UDj,N AR 16612734 [Bzb],N AWb 17896020 [],Utj,N Ar 17268665 [BD,Bq,BH],N AR 20172605 [Bq,BH],N Av 18087796 Zx,UJj,N AZ 20316076 [],Uff,UEg,N AR 16612734 Zw,Ucc,UKj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d201 : ¬Viable cfg r201 :=
  close_chunk cfg r201 l201 [r200] (by decide +kernel)
    (closed_cons d200 (closed_nil _))
def r202 : St := ⟨Ab,[23,At,AI,Aa,AF,Aq,Ab],0,⟨34970843260026864597036765543271853559451993767936000,17513431595519247566735285969562353267127186407849919⟩⟩
def l202 : List Step := [
N 526071 7430752 [Bh,BB,Bp,Ba],R,N Aw 9492988 [Bp,Ba,Bt,BS,By],N Ay 12940826 [Ba,Bt,By,Bq],N Ac AOh [Bt,By],N AB 23435808 [By,Bd],N Ar 27934606 [BH,Bd],N AZ 30474114 Zg,ULc,Uh,Uxc,UWb,N Ar 20316077 [BH,Bd],N AZ 20316076 Zg,UH,Uxb,N AB 16316069 [By,Bq],N Ar AOk [Bq,BH,Bd],N Av 17334137 [BH,Bd],N AZ 17268664 Zg,Us,UI,N AZ 19300272 Zg,Uxb,UG,Ucc,N Ar ATj Zw,Ub,Ub,N Ac AOd [Bt,BS,By],N AB AUj [BS,By],N AW 13186542 ZB,N Ar 15744960 [Bzb],N AWb 16012228 [],N Ar 15744960 [],N AW 10360854 ZB,UBj,N Ar 12189646 [],N AB 11866232 [BS,By],N AW 10360854 ZB,N Ar 10665940 [],N Ar 12189646 Zw,Ub,N AW 8477062 ZB,Upe,Uwe,N Ay 9500860 [Ba,By,BD],N Ac Akg [By,BD],N Ar 11681744 ZF,Use,N AR 11272926 [],N Ar 9650136 ZF,N AR AR [],N AR AR [],N Ac Avd [BS,By],Ukb,Upe
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d202 : ¬Viable cfg r202 :=
  close_chunk cfg r202 l202 [r201] (by decide +kernel)
    (closed_cons d201 (closed_nil _))
def r203 : St := ⟨Aq,[23,At,AI,Aa,AF,Aq],0,⟨66701590080312470621179133497756678694633472000,33404283523183385372392002795343682500476239937⟩⟩
def l203 : List Step := [
N 262588 3216703 [BLc,Bdc,BF,Bf,BB,Bp],N 593523 6157800 [BB,Ba],N Aw 8158036 [Ba,Bt,By],N Ac Axe [Bt,By],N AB 12756199 ZB,UFg,N Ar 10665940 [],N AB 10086297 ZB,Uwe,N Ar Ar [],Ux,N 543671 6659969 Zgb,N Aw 8603020 [Bp,Ba,Bt,BS],N Ay ASj ZH,N Ac Ahg Zn,N AB 21359218 [],N AB 15426102 Zw,Ubc,N Ac Axe [Bt,BS],N AB 12756199 [BS],N AW 11773698 [],N AW 8948010 [],N AB 10086297 [BS],N AW 8477062 [],Ukb,N Ay 8518012 Zb,N Ac Axe ZF,Uud,N Ac ATf [BS],Ukb,N 526138 6445190 Zgb,N Aw 8158036 [Bp,Ba,Bt,BS,By],N Ay ASj [Ba,Bt,By],N Ac Atj [Bt,By],N AB 18985972 ZB,N Ar 23363488 Zx,N AZ 25395094 [],N Ar 17268665 Zx,UEg,N AB AUj [By,Bq],N Ar 15744960 Zw,Ubc,Ub,N Ar 12189646 Zw,Ub,N Ac AXd [Bt,BS,By],N AB 11866232 [BS,By],N AW 10831802 ZB,N Ar 11681744 [],N Ar 13205450 [],N AW 8477062 ZB,Upe,Uwe,N AB 9492986 [BS,By],N AW 8006114 [],Uwe,Ukb,N Ar Ar [],N Ay 8026588 Zb,N Ac AXd [By,BD],N Ar ASk ZF,Uud,N AR AR [],UEc,R,N Aw 3411542 Zz,ULj,N Ay 3439966 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d203 : ¬Viable cfg r203 :=
  close_chunk cfg r203 l203 [r202] (by decide +kernel)
    (closed_cons d202 (closed_nil _))
def r204 : St := ⟨Ab,[Am,AI,Aa,AF,Ajc,Ab],0,⟨62833631011259048911325199376880085193035029151744000,31467195461522038692810613524451402589337139827087363⟩⟩
def l204 : List Step := [
N Ab AXi [Bm,Bh,BB],N Al 4718011 [Bh,Bj,BB,Ba],N Ae 7471082 [Bj,BB,Ba],N Ao Aei [BB,Ba,By,BD],N Aw 15871088 [Ba,Bt,By],N Ac Ayf [Bt,By],N AB 35895353 [By,Bjb,Bg],N Ar 57900820 [BH,Bg],N AZ 80248500 Zd,UYf,Uhd,N ABb 36568942 Zd,Uk,Uk,N Ar 29458312 Zx,N AZ 34537329 Zd,UP,N AB 21359218 ZB,N Ar 27934606 Zx,N AZ 30474114 [],N Ar AOk Zx,UJj,N Ac Agf [By,BD],N Ar ATj ZF,N AR 16019422 [],Ure,N Ar 10665940 ZF,UMj,Uud,N Aw 9641315 [Ba,Bt,By],N Ac AOd [Bt,By],N AB 15426102 ZB,N Ar AOk Zx,UDj,N Ar 13205450 [],N AB 11866232 ZB,N Ar 12697548 [],Uwe,N Ac Aif ZB,Upe,N Ao 5635399 [BB,Ba],N Aw 7268068 ZH,N Ac Afi Zn,N AB 9492986 ZB,N Ar 9650136 [],Uxe,Uhb,UNj,N Ac AFd Zn,UIc,Ute,Uc,N Ae Avh [BB,Ba],UNj,N Ac AFd Zn,UIc,Ute,Uc,N Aw 3708198 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d204 : ¬Viable cfg r204 :=
  close_chunk cfg r204 l204 [] (by decide +kernel)
    (closed_nil _)
def r205 : St := ⟨Ajc,[Am,AI,Aa,AF,Ajc],0,⟨119845640203970048735285185579071207414693888000,60019026719186321028006823599386218978035197949⟩⟩
def l205 : List Step := [
N Ajc 1883788 [Bdc,Bf,Bm],N Auc 2952174 [Bf,Bm,BB],N 615844 7544089 [Bm,Bh,BB,Ba],N 1492549 18283725 [Bj,BB,Ba,BD,Bd],N 5178707 63439160 [BD,Bd],N 11395039 139589227 [Bd,Bc],N 35520549 468427239 Za,N 75463484 995174695 Zs,N AS 1241504490 [],UT,N Ah Asi Za,Uld,N 4022028 49269843 [Ba,Bt,Bd],N 97940214 1383405522 [],N 26351228 347506819 Za,N Ad 570420983 Zs,UDd,UKh,N Ac Ahi [BD,Bd],N AR 37971964 ZN,N Ah AMg Zd,UQ,Uk,Uag,N AR 21952541 Zg,UWb,UG,N 1492294 18280601 [BB,Ba,BD],N 4020175 49247143 ZH,N 96853039 1368049175 [],N 26271884 346460470 Za,N Ad 570420983 Zs,UDd,N Ac Ahi ZF,N AR 37971964 Zd,Uk,N AR 21952541 [],N Aw 10679611 ZH,N Ac Agf Zn,N AB 16316069 [],N AB 12756199 [],UM,N Al 3997204 [Bj,BB],N Ao Auh [BB,Ba],N Aw 6378100 ZH,N Ac Aie Zn,Uxe,UOj,Up,N Aw 4746494 ZH,UKg,Uhc,ULg,N Aw 3114886 [],R,UEd,Unb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d205 : ¬Viable cfg r205 :=
  close_chunk cfg r205 l205 [r204] (by decide +kernel)
    (closed_cons d204 (closed_nil _))
def r206 : St := ⟨Ae,[23,At,Am,AI,Aa,Auc,Ae],0,⟨71055583199578680766228326650618989894175473049895174144000,35584735471735779075405509200369945332950023823178055327017⟩⟩
def l206 : List Step := [
N Ae Amg Zgb,UPj,UQj,N Ac Afi Zn,UHg,Uxe,N Ac Ake Zn,UEj,UIc,N Ay 6060893 Zb,Ugb,Uq
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d206 : ¬Viable cfg r206 :=
  close_chunk cfg r206 l206 [] (by decide +kernel)
    (closed_nil _)
def r207 : St := ⟨Ab,[23,At,Am,AI,Aa,Auc,Ab],0,⟨67764013984305047394106974472587523526403928621056000,33936345368167766169265763280544077840026420500220829⟩⟩
def l207 : List Step := [
N Ab 3964920 [Bm,Bh,BB,Bp],N Al 5176706 [Bh,Bj,BB,Bp,Ba],N Ae 7929833 [Bj,BB,Bp,Ba,BS],N Ao Aei [BB,Bp,Ba,BS,BD],N Aw 15871088 [Bp,Ba,Bt,BS,Bq],N Ay 27192117 [Ba,Bt,Bq],N Ac AVj [Bt,Bg],N 9026040 127492815 Zd,N Af 180353647 [],UY,N AB 40345190 Zw,N Av 45973149 [],N Av 25624378 [],N Ac Aff [Bt,BS],N AB 29665581 [BS],N AW 33908251 [Bzb,Bg],N AWb 43327207 Zd,UBb,UP,N AW 21663604 [Bzb],N AWb 23547394 [],N AB 19282627 [BS,Bq],N AW 20250760 [Bzb],N AWb 21663603 [],N Av 18087796 [],N AW 15070334 [Bzb],Utj,UKj,N Ay 15234137 [Ba,BD,Bq],N Ac Ajj ZF,UIj,N AR 16019422 Zw,UKj,Ubc,N Ac Agf [BS,BD],N AW 11773698 ZF,Use,Ure,N AW 9418958 [],UMj,N Aw 10679611 [Bp,Ba,Bt,BS],N Ay 14087482 [Ba,Bt,Bq],N Ac Ajj Zn,N AB 25512399 [],N AB 17206037 Zw,N Av 15826821 [],Ub,N Ac AOd [Bt,BS],N AB 14536134 [BS],N AW 14599386 [],N AW 11302750 [],N AB 11866232 [BS],N AW 10831802 [],N AW 8948010 [],N Ay 9992284 [Ba,BD],N Ac AOd ZF,Use,Uud,N Ac Avd [BS],Ukb,Ukb,N Ao 6421734 Zgb,N Aw 7713052 [Bp,Ba,Bt,BS],N Ay 9500860 ZH,N Ac Akg Zn,UJg,N AB 10976264 [],N Ac Avd [Bt,BS],N AB 10086297 [BS],N AW 8477062 [],Ukb,N AB 8306362 [BS],Ukb,Ukb,N Ay 7535164 Zb,USb,UJ,UPj,UQj,N Ac Afi Zn,UHg,Uxe,N Ac Ake Zn,UEj,UIc,N Ay 6060893 Zb,Ugb,Uq,R,N Aw 4153182 Zz,N Ay 4750430 ZH,UKg,Uhc,ULg,N Ay 4095198 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d207 : ¬Viable cfg r207 :=
  close_chunk cfg r207 l207 [r206] (by decide +kernel)
    (closed_cons d206 (closed_nil _))
def r208 : St := ⟨Auc,[23,At,Am,AI,Aa,Auc],0,⟨129249599426851362980092953629660651257331712000,64728565400568326449570108128837979656231072867⟩⟩
def l208 : List Step := [
N Auc 2285554 [Bf,Bm],R,N Al 2621117 Zib,N Ao 2752171 Zab,UIg,Uve,Utd,UHj,UHc,UHc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d208 : ¬Viable cfg r208 :=
  close_chunk cfg r208 l208 [r207] (by decide +kernel)
    (closed_cons d207 (closed_nil _))
def r209 : St := ⟨AF,[23,At,Am,AI,Aa,AF],0,⟨254477437432519192639707962618104774656000,127443272213617075866300928977966138393567⟩⟩
def l209 : List Step := [
N AF 1587193 [Bz,BLc,Bdc,Bf,Bm],R,R,R,N Ab Aqg [Bm,Bh,BB],N Al 3014284 [Bh,Bj,BB,Bp],N Ae 3801077 Zib,N Ao 4455897 Zgb,N Aw 5043149 Zjb,N Ay 5569469 ZH,N Ac Ajf Zn,UIc,N AB 5933116 [],UKg,Uhc,Uhc,N Ay 4750430 Zb,Up,Ui,N Aw 4153182 Zz,N Ay 4586622 Zb,Uc,N Ay 4095198 [],N Ao 3276394 Zab,N Aw 3411542 Zz,ULj,N Ay 3439966 [],UMg,Uqe,Uue,N Ae Aug Zab,UMg,Uqe,Uue,N Aw 2521574 [],N Al 1769254 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d209 : ¬Viable cfg r209 :=
  close_chunk cfg r209 l209 [r203,r205,r208] (by decide +kernel)
    (closed_cons d203 (closed_cons d205 (closed_cons d208 (closed_nil _))))
def r210 : St := ⟨Ab,[23,31,At,AI,Aa,Aq,Ab],0,⟨137706508552903165153402082059884756014727168000,68963822137023471326103405655273471130758242369⟩⟩
def l210 : List Step := [
N Ab Aqg [BMb,Bh,BB],N ANb 2783548 [Bh,BB,Bp],N Ae 3604469 Zab,N Aw 3856526 Zz,N Ay 4259006 Zb,UN,ULj,UIg,Uve,Utd,N Ae Aug Zab,UMg,Uue,Uve,N Aw 2521574 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d210 : ¬Viable cfg r210 :=
  close_chunk cfg r210 l210 [] (by decide +kernel)
    (closed_nil _)
def r211 : St := ⟨Aq,[23,31,At,AI,Aa,Aq],0,⟨262654320817762689883045353050012123136000,131538302755978064163527620664394637156287⟩⟩
def l211 : List Step := [
N Aq 1638193 [BLc,BF,Bf,BMb],N Ajc 1795485 Zm,N Au 2817687 [Bf,BB],N 553197 6776663 [Bh,BB,Ba],N 1170968 14344358 [BB,Ba,Bwb,BD],N Aw 29072275 [Ba,Bt,Bwb],N 5149077 63076193 [BYd,Bg],N Aee 67522023 Zd,Upc,Upc,N AB 58144539 [Bwb,BYd],N 10111997 104911968 [BKc],N 26763320 277669445 [],N Aee 52922666 [],N ADb 32505604 [BKc],N Aed 40632002 [],N Ac Aff ZF,UIj,N ADb 13205401 ZF,N AR 15426110 [],N AR 16019422 [],N Aw 9048004 [Ba,Bt,Bwb],N Ac Axe Zn,UJg,N AB 10976264 [Bwb],N ADb 8634301 [],Uyj,Unc,N Aw 2818230 [],N Ab 3276793 [Bh,BB],N Ae Avh [BB,Ba],UNj,N Ac Ajg Zn,Ute,N AB 5339804 [],Ui,N Aw 3559870 [],N Au 2096884 [Bf,BMb],N Ab 3735544 [BMb,Bh,BB,Bp],N ANb 4882616 [Bh,BB,Bp,Ba],N Ae 7471082 Zgb,N Aw 10679611 Zjb,N Ay 15234137 ZH,N Ac Ayf Zn,N AB 35895353 [Bye,Bg],N Abg 37965770 Zd,Uw,Uh,N AB 21359218 [],N Ac Agf Zn,N AB 16316069 [],N AB 12756199 [],N Ay 9992284 [Ba,BD],N Ac Agf ZF,N AR 13052862 [],Uud,UM,UPj,UQj,N Ac Alg Zn,UHg,Uxe,N Ac Ajf Zn,UOj,N AB 5933116 [],N Ay 5569469 Zb,Uhb,Up,N Ae Avh Zgb,N Aw 5488133 Zjb,N Ay 6552317 ZH,N Ac AWi Zn,N AB 8009706 [],N AB 7119739 [],N Ac Ajf Zn,UIc,Ute,N Ay 5569469 Zb,Ur,Up,N Aw 4004854 Zz,N Ay 4422814 Zb,Ui,UGj,N ANb 2372860 [],R,N ANb 1688381 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d211 : ¬Viable cfg r211 :=
  close_chunk cfg r211 l211 [r210] (by decide +kernel)
    (closed_cons d210 (closed_nil _))
def r212 : St := ⟨Aa,[23,31,At,Am,AI,Aa],0,⟨1002069042309252113154091964694528000,501841978230513271718957314513296417⟩⟩
def l212 : List Step := [
N Aa 1048568 [BIb,Bz,BLc,Bf,BMb,Bm],R,R,N Ajc 1089064 [Bf,Bm],N Ab AAg Zo,N Al 1834782 Ze,N Ae AEe Zj,Unb,N Ae 1835002 [],Urg,N Ab Ami [BMb,Bm,Bh],N ANb 1460222 Zo,N Al 1572670 Ze,N Ae 1835002 [],UTb,N Al 1572670 Ze,Ule,UTb,N ANb 912638 [],UGd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d212 : ¬Viable cfg r212 :=
  close_chunk cfg r212 l212 [r209,r211] (by decide +kernel)
    (closed_cons d209 (closed_cons d211 (closed_nil _)))
def r213 : St := ⟨AF,[23,At,Am,AI,AF],0,⟨1941508769474175969236053181595648000,972322422302546527197480212846214177⟩⟩
def l213 : List Step := [
N AF 682492 [Bz,BLc,Bdc,Bf],N Aq 901006 [BLc,Bdc,BF,Bf],N Ajc 853591 [Bdc,BF,Bf],N Auc 1174520 Zm,N Au 1507135 Zf,N Ab 3047417 [Bh,BB],N Ae 3997684 [BB],N Aw 4746494 Zn,ULg,N Aw 3114886 [],UTi,N Ae AAf [BB],N Aw Aw [],URj,UTi,Ubb,Uxg,UDb,N Auc 1079289 Zm,N Au 1408843 Zf,N Ab 2129915 Ze,N Ae Azf Zab,UHj,UHc,UHc,Uyg,Ule,URj,Uyg,Ule,Uwg,Uob,N Ajc 559249 [Bdc,Bf],N Auc 571388 Zf,N Ab APg Zo,USj,UO,UO,Uke,N Auc 730107 Zf,N Ab APg Zo,USj,UO,UO,UTc
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d213 : ¬Viable cfg r213 :=
  close_chunk cfg r213 l213 [] (by decide +kernel)
    (closed_nil _)
def r214 : St := ⟨AI,[23,31,At,Am,AI],0,⟨7645180071329132943375335424000,3828779655534124800443708482527⟩⟩
def l214 : List Step := [
N 52108 540620 [Brb,BJ,Bl,BIb,Bz,BLc,Bf],N 290743 3016458 [BLc,Bf,Bm,BB,Bp],N 759835 6458597 [Bm,BB],N 2760282 23462397 ZF,N AR 32632156 [],N Aw 9048004 Zn,N AB 11866232 [],N 652697 7995538 [Bm,Bh,BB,Bp,BS],N 1729175 21182393 [Bj,BB,Bp,BS,BD,Bd],N 9860544 120791664 Zg,N 23918001 315418638 [⟨151887871,13,0,[AI]⟩],N 151887871 351240701 [⟨303775741,1,0,[151887871]⟩],N 303775741 379719676 [],N 6371590 78051977 [BS,Bd],N 41261598 466771827 [],UJh,N 5082181 62256717 [BD,Bd],N 10937924 133989569 Zg,N 31426515 414437166 [],N Ah AEk [],N AW 23076448 [BD,Bzb,Bd],N AR ARk [Bzb,Bd],N AWb 37675832 Zg,N Ah AMg [],Uwc,N AWb 26373082 Zg,Uih,UU,N AR 25512412 Zg,UYb,Ubf,N 1728832 21178192 [BB,Bp,BS,BD],N 6366941 77995027 [BS],N 41067390 464574849 [],N 5079222 62220469 ZF,N 10924229 133821805 [],N AW 23076448 [BD,Bzb],N AR ARk [Bzb],N AWb 37675832 [],N AWb 26373082 [],N AR 25512412 [],N Aw 11717906 [Bp,Bt,BS],N Ay 17527448 [Bt,Bd],N AB 23435808 Zg,UU,UI,N AB AUj [BS],N AW 12715594 [],N AW 9889906 [],N Ay 10483708 ZF,UMj,Ukb,N Al 4193788 Zib,N Ao 5242232 Zab,N Aw 6378100 [Bp,Bt],N Ay 8518012 Zn,N AB 10086297 [],N AB 7119739 [],N Ay 6552317 [],N Aw 5043149 [Bp,Bt],N Ay 6060893 Zn,UOj,Uhc,N Ay 4750430 [],UMg,Uqe,Uue,R,R,R,N Aq 655277 [BLc,BF,Bf],N Ajc 559249 Zm,Ut,Uvg,UO,Uke,N Au 720803 Zf,N Ab 1048574 [BMb,Bh],N ANb 821374 [],URe,N Ab 884734 [BMb],N ANb ANb [],N Ajc 529815 Zf,UL,Upb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d214 : ¬Viable cfg r214 :=
  close_chunk cfg r214 l214 [r198,r212,r213] (by decide +kernel)
    (closed_cons d198 (closed_cons d212 (closed_cons d213 (closed_nil _))))
def r215 : St := ⟨Aa,[23,31,73,127,At,Am,Aa],0,⟨54043201505191031881894723584000,27066607962381385670619562834437⟩⟩
def l215 : List Step := [
N Aa 229374 ZE,UTj
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d215 : ¬Viable cfg r215 :=
  close_chunk cfg r215 l215 [] (by decide +kernel)
    (closed_nil _)
def r216 : St := ⟨Am,[23,31,73,127,At,Am],0,⟨412316906014946227126272000,206503406263638681864177147⟩⟩
def l216 : List Step := [
N 13674 180325 [BPb,BEd,BXb,Bxb,Brb,BSc,BJ,Bl,BI],R,R,N 27855 315109 [Brb,Bl,BIb,Bz],N AHb 539639 [Bl,Bz,Bf],N Aa 991224 [Bz,Bf],N Aq 1408846 Zm,N Au 1802009 Zf,N Ab 3047417 [Bh,Bp],N Ae 3604469 Zz,UGj,Uve,N Ab APh Ze,Umc,N Ab Asg Zo,N Al 1441614 Ze,UDb,UId,N Aq 655277 Zm,N Au 655276 Zf,N Ab 950270 [],N Ab 819198 [],Uv,N Aa 499708 [BIb,Bz],N AF 539645 [Bz,Bdc,Bf],N Aq 606131 [Bdc,BF,Bf],N Auc 634876 Zm,N Au 655276 Zf,USc,UUj,N Au 622512 Zf,UUj,UUc,UNg,Uv,Uj,Uib,Ut,Uv,Uj,N AF 333310 ZD,UMd,Uvd,N AOb 225302 [BSc,Bl,BI],N AAc 241042 Zk,N Aa 401404 ZD,USe,N Aa 303101 [BI,Bz],N AC 373757 ZD,UVj,Umh,UWj,N AHb 230140 [BSc,BJ,Bl,BI],N AAc 254948 ZT,N AL 341500 [Bl,Bz],N Aa 532475 [Bz,Bf],Uib,Ut,UUc,UXb,UL,UMd,N Aa 376828 ZD,N Aq 409548 [],N AL 288508 [Bl,BI,Bz],N Aa 401404 [BI,Bz],N AC 513916 ZD,Uib,Ut,Uj,Uj,USe,N AC 345725 ZD,UOg,Unh,N Aa 327677 [BI,Bz],N AC 373757 ZD,UVj,Uvd,UTj,N AAc 185417 ZT,N AL 235517 Zk,N Aa 327677 [BIb,Bz],N AF 349182 ZD,UMd,N Aq 344020 [],N Aa 253950 [],N AL 217853 Zeb,N Aa 278525 [BI,BIb,Bz],N AC 317693 [BIb,Bz],N AF 333310 ZD,UOg,Uvd,N AF 285694 ZD,Unh,UTe,UXj,R,N AC 186878 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d216 : ¬Viable cfg r216 :=
  close_chunk cfg r216 l216 [r194,r214,r215] (by decide +kernel)
    (closed_cons d194 (closed_cons d214 (closed_cons d215 (closed_nil _))))
def r217 : St := ⟨At,[23,31,73,127,At],0,⟨50331653566277615616000,25211012851134010726917⟩⟩
def l217 : List Step := [
N 5122 57942 [BXf,BAb,Bgd,BEd,BXb,Bxb],N 14663 138381 [BXb,BXc,BJ,Bl],N 32291 230073 [BXc,Bl],N 66265 530120 [Bl,Bf],N 134024 1139204 Zf,Uug,Ubb,UL,N Aa 425980 [],N Akc 169266 [BJ,Bl,BI],N AL 217853 Zeb,UZi,N AC 429820 [],UTj,N Aa 245758 ZE,N AC 299006 [],UYj,N AL 141310 Zk,N Aa 212990 ZE,UWj,Udj,Uej,R,N 11340 138915 [Bxb,Brb,BJ,Bl],UPg,UUb,N AHb 146813 ZT,N AL 170750 Zk,UZj,N Aa 188414 [],UJc,UUb,Uwb,N AI 67211 [Bxb,Brb],N AOb 51334 [],UQg,N Aoc 62120 [],Uwd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d217 : ¬Viable cfg r217 :=
  close_chunk cfg r217 l217 [r216] (by decide +kernel)
    (closed_cons d216 (closed_nil _))
def r218 : St := ⟨Ao,[23,31,127,Atb,Aa,Ab,Ao],0,⟨829747047772813697580161313963779643599554068086784000,415537573116464710791977840500195436810071990327847613⟩⟩
def l218 : List Step := [
N Ao 23721101 [Bi,Ba,Bpc,Bwb,Bq,Bd],N 3688178 45180180 [Ba,Bwb,Bd,Bo,Bqd],N 30565997 403089085 [Bqd,Bg,BEb,BWc],N 512204563 5314122340 [BMc,Be],N ALc 8226586618 [Be,Byc],N Ai AZk [Byc,Bbe],N AJc 18760198012 [Bbe],N Asf 19896860657 [],N Asf 15305277428 [],N AJc 8422946046 [],N Ai Aoj [Byc],N AJc 8805807230 [],N 343225736 4204515266 [⟨520029463,3,0,[31,Ao]⟩,BO,BMc,Be,Bze],N 1009523378 10473805046 [BO,BMc,Be,Byc],N 16881474910 175145302191 [],N 2965624939 30768358741 [Byc,Bbe],N AJc 57812038774 [Bbe],N Asf 115554844586 [],N Asf 39793721314 [],N Ai 24293408756 [Byc],N AJc 35606090105 [],N AJc 12251557886 [],N Aib 6241075055 [BMc,Be,Bze,Byc],N ALc 9565798393 [Be,Byc],N Ai 16240345080 [Byc,⟨11868696703,7,0,[31,Ak]⟩,Bbe],N AJc 21057365116 [Bbe],N Asf 22957916143 [],N 11868696703 14835870878 [Bbe],N Asf 15305277428 [],N Asf 17601069042 [],N AJc 10337251966 [],N Ai AYg [Bze,Byc],N Atf 10193553916 [Byc],N AJc 11868696702 [],N AJc 10337251966 [],N Atf 6301469693 [Byc],N AJc AJc [],N AJc AJc [],N ALc 5548163068 Zc,N Ai Aoj [Byc],N AJc 8422946046 [],N Ai Adf [Bze],N Atf 5745457662 [],N Atf 3706746878 [],N Agc 597862393 [BWc,⟨520029463,3,0,[31,Ao]⟩],N Apd 698875900 [],N 520029463 520029463 [],N Apd 422576126 [],N ADb 69074408 [BKc,Bd,Bo],N Aed 122911807 [Bd,Bo,BEb],N 37108219 384997771 ZU,N Agc 681563128 [],N Az 248261538 ZU,N Agc 310888444 [],N Agc 125551102 [],N Ah 119537428 [Bo,BEb],N Az 225828266 ZU,N Agc 292952572 [],N Agc 125551102 [],N Az 95715292 ZU,N Agc Agc [],N Ah AWh Zl,N Az 73282019 Za,Ue,N Az Azi [Bqd],N AAd 48758689 [],N AAd 38600629 [],N Ac AMf [Bpc,Bd,BVc,Bqd,BAe,Bg],N Atc 54692794 ZN,N Ah AUf Zd,N Af APj ZU,N Agc 101636606 [],UKc,N Ah AMg [BVc,BAe,Bg],N Atd 42330622 Zd,UBb,N Auf Auf [],UQ,N Atd 34267646 Zd,UP,N AAd 34537405 Zd,UP,N Auf Auf [],Uw,N Atc 23181052 Zg,UMc,N ADb 26410803 [BKc,Bd],N Aed 28442401 Zg,N Ah Ayj [],Ukd,N Av 23363403 Zg,UU,UU
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d218 : ¬Viable cfg r218 :=
  close_chunk cfg r218 l218 [] (by decide +kernel)
    (closed_nil _)
def r219 : St := ⟨Al,[23,31,127,Atb,Aa,Ab,Al],0,⟨395702905236418101048580097021489709827751936000,198168229431098635358112140438351139905599375041⟩⟩
def l219 : List Step := [
N Al 13826394 [Bh,Bj,Bi,Ba,Bpc,Bwb,Bq],N 7771176 109767861 [Bwb,Bq,BVc,Br,BAe,BYf,Bc,BEb],N 177779477 2177798593 [Buf,BMc,BSe,BT,Be],N Aej 2182945084 ZC,Uy,Uab,Un,N ALc 2391449598 [BSe,BT,Be],N Adg 2193112468 ZC,Uy,Un,Uz,UMe,Uab,US,N Adg 2193112468 ZC,Uy,UD,UD,N Alb ABe [Be,BGd],N Ai AOf [BGd],UPb,UPb,N Ai AOf [BGd],UPb,N 21857060 267748985 [BVc,BYf,BEb,BWc],N 67815535 767163239 ZU,N 232993068 2417303080 ZC,UMe,UAd,UZ,N ATk 349394957 ZU,N Agc 556012025 [],N Agc 364696060 [BWc],N Apd 390070270 [],N Apd 276299774 [],N Atd 129007612 [Bc,BEb],N Ad ATe ZU,N Agc 167401470 [],N Agc 137508350 [],N AA 126925875 [BAe,BYf,BEb],N Auf 120722660 [],N ATk 121881961 ZU,Uye,Uye,N Auf 108234109 Za,UCb,N ATk 105631033 [Bc,BEb],N Ad ARf ZU,Uye,URg,N Ad Aph ZU,Uye,N Agc 113593854 [],R,Uuj,N Ac Aij [Bd,Bo],N Ah Arh Zl,UZb,Urb,Uvj,Uwj,N Ac AOh [Bpc],Uxj,N Atc 10866118 [],N ADb 12189601 [],Ub
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d219 : ¬Viable cfg r219 :=
  close_chunk cfg r219 l219 [r218] (by decide +kernel)
    (closed_cons d218 (closed_nil _))
def r220 : St := ⟨Ab,[23,31,127,Am,Atb,Aa,Ab],0,⟨377417769156332122383351484309655519232000,189011203647965643812335902948218784455103⟩⟩
def l220 : List Step := [
N Ab 6914034 [BPd,BMb,Bm,Bh,Bi,Ba,Bpc],N 1526991 18705639 [Bi,Ba,Bq,Bd],N 3119563 32365465 [Ba,Bd,Bo],N 12174749 126313020 [Bd,Bo,Bg],N 44380443 502053760 [],N 24785233 257146792 Zd,N 94840260 1072880441 [],Uie,N Ah AHe Zl,N Az 46362094 [],N Az 34397682 [],N Ac Alh Zg,ULc,Uh,N Av 16580479 [],UG,N 1500386 18379728 [Ba,Bd],N Ac Alh [Bd,Bye],N Ah Aah [Bye],N Abg 36505548 Zd,Uk,N Abg 30664660 [],UG,R,N Ae 13828056 [Bi,Ba,Bpc,Bwb,Bq],Uuj,N Ac Aij Zl,Urb,Uvj,Uwj,N Ac AOh [Bpc],Uxj,N Atc 10866118 [],N ADb 12189601 [],Ub,USf,USb,N Ac Alg [Bpc],Urd,Urd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d220 : ¬Viable cfg r220 :=
  close_chunk cfg r220 l220 [r219] (by decide +kernel)
    (closed_cons d219 (closed_nil _))
def r221 : St := ⟨Aa,[23,31,127,Am,Atb,Aa],0,⟨719867265999473805205061882609664000,360510948484256988657616730813883969⟩⟩
def l221 : List Step := [
N 253581 3106367 [BIb,Bz,Bae,Bf,BPd,BMb,Bm,Bi],N 174242838 2297827425 [Buf,⟨1495263487,8,0,[23,AF]⟩,BMc,BId,Be,BGd],N Aej 2182945084 [BId,Be],USg,Un,N 1495263487 2149441262 [BMc,BId,Be],N ALc 2200133630 [BId,Be],USg,Un,USg,Ud,N ALc 2295791614 [BId,Be],Uhh,Ud,US,USg,N Ai ACe [BGd],UPb,UPb,N 7792493 95458039 [Bwb,Bq,BVc,Br,BAe,Bc],N 189647972 2323187657 [Buf,BMc,BSe,Be,BGd],N Aej 2182945084 Zc,Ud,N ALc 2200133630 [BSe,Be],N Adg Adg [],Ulb,N Adg Adg [],N Ai And [BGd],UPb,UPb,N 22026534 228525290 [BVc,BEb],N 69474043 655661280 ZU,N 253810043 2157385365 Zc,Ulb,N Agc 310888444 [BWc],N Apd 308805630 [],N Atd 104818684 [Bc,BEb],N Ad ARf ZU,Uye,URg,N AA 108199107 [BAe,BEb],N Auf 89501282 [],URg,N Auf 83257007 Za,UE,N Ad Agh ZU,URg,N 845579 7187421 [Bm,Ba],N 4370079 37145671 [],UM,R,N ARe 4208092 [Bm,Bi,Ba],N Al 6552793 [Bj,Bi,Ba],N Ao 9436018 ZO,N Ak 10281916 Zb,N Ac Atj [],Ukg,Ujg,Unc,UEc,Uub,UN,N ANb 3924346 [Bm],N Al 6552793 [Bj,Ba],N Ao 9436018 Zb,Ukg,UEc,N Al 4193788 [Bj,Bi],N Ao Auh ZO,N Ak 4486654 Zb,Ui,Up,Ufc,Ua
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d221 : ¬Viable cfg r221 :=
  close_chunk cfg r221 l221 [r220] (by decide +kernel)
    (closed_cons d220 (closed_nil _))
def r222 : St := ⟨Aq,[23,31,127,Atb,Aq],0,⟨1439558783154709457625649873158144000,720936631429966076050663983111122529⟩⟩
def l222 : List Step := [
N Aq 1294172 [Bae,BF,Bf,BPd,BMb],N Acg 1245072 Zm,N Au 1998592 Zf,N 846071 7191603 Ze,N 4381050 37238925 [],N Ab 2818042 Ze,Uak,N Au 1802009 [Bf,BPd,BMb],N Ab 3047417 [BPd,BMb,Bh,Bi],N ARe 4208092 [Bh,Bi],N Ae ATg Zi,Uqf,Uub,N ANb 3924346 Ze,N Ae ATg [],N Ae 4194292 Zi,Ufc,Ua,N ARe 1809932 [],N ANb 1825277 [],N Ab APh [BPd,BMb,Bh],N ARe 2352912 Ze,N Ae Aug Zi,Ua,N ANb 2235964 Ze,N Ae Aug [],Uyc,N ARe 1221703 [],N ANb 1232062 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d222 : ¬Viable cfg r222 :=
  close_chunk cfg r222 l222 [] (by decide +kernel)
    (closed_nil _)
def r223 : St := ⟨Ab,[23,31,127,Am,Atb,Ab],0,⟨2879469063997895220820247530438656000,1442052045440758396688328485692630593⟩⟩
def l223 : List Step := [
N Ab Akf [BPd,BMb,Bm,Bh],N ARe 1176455 Zo,UQc,UV,UK,N ANb 1186430 Zo,UQc,UV,UK,Ubk,Uob,UV
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d223 : ¬Viable cfg r223 :=
  close_chunk cfg r223 l223 [] (by decide +kernel)
    (closed_nil _)
def r224 : St := ⟨Atb,[23,31,127,Am,Atb],0,⟨5492151382442274514809126912000,2750501243480685953854145698239⟩⟩
def l224 : List Step := [
N 86408 896483 [BJ,Bl,BIb,Bz,Bae,Bf,BPd,BMb],N 1043779 10829206 [Bm],N 234455583 2432476673 [BWc,⟨741785917,1,0,[31,127,AL]⟩,BMc,Bre,Be],N 2382431579 24717727631 [⟨4260888607,5,0,[127,Al]⟩,Bx,BZ],N 5404049934 45934424439 [],N 5403206870 56058271276 ZJ,N 14567569705 151138535689 [],N Arb 34355511292 [],N 741785917 2271719370 [⟨1483571833,1,0,[741785917]⟩,BMc,Be],N 1483571833 2596250707 [BMc,Be],N ALc 3826319357 Zc,N Ai Abl [],Uxd,N ALc 2487107582 Zc,Uxd,UZ,N ALc 2774081534 [Bre,Be],N AJe 2488572110 Zc,N Ai Aqj [⟨All,1,0,[AJe]⟩],N All 4402858347 [],URb,N AJe 2201429174 Zc,N Ai Ase [Bze,⟨All,1,0,[AJe]⟩],N Atf Atf [],N All All [],N Ai Ase [Bze],N Atf Atf [],R,N AF 1364986 [Bz,Bdc,Bf,Bm],N Aq 2719401 [Bdc,BF,Bf],N 540216 5604741 Zi,N Ak 5234430 [],N Au 5438792 [Bf,Bi],N 197962976 2425046456 [Buf,⟨1495263487,8,0,[23,AF]⟩,BMc,BJc,Be,BGd],N Aej 2694572837 Zc,UAb,N 1495263487 2242895230 [BMc,BJc,Be],N ALc 2582765566 [BJc,Be],UTg,UAd,UAb,UTg,UD,US,N ALc 2678423550 [BJc,Be],UTg,Uab,N Ai 3489660926 [⟨2967163483,2,0,[23,127,AF]⟩],N 2967163483 2967163483 [],UTg,Uz,N Ai AUe [BGd],UPb,UPb,UHf,N Ab 6422515 [Bh,Bi],N Ae AIk [Bi,By],N Ak AKj ZB,N Ar 20316077 Zx,N AZ 21331879 [],UFg,Uqf,N Auc 1841141 [Bf,Bm],N Ab 3276793 [Bm,Bh,Bi],N Al 4718011 [Bh,Bj,Bi],N Ae ATg [Bj,Bi],N Ao 9436018 Zi,N Ak 9721084 [],UXc,N Ao 5242232 Zi,UHf,UKb,N Ae Avh Zi,UKb,Ua,UEd,Unb,N Ab APh Zo,Uei,N Ae Aqi [Bj,Bi],N Ao 3538506 Zi,Ua,Ua,Utc,Uyc,N Al 1441614 [],R,N Acg 679130 Zf,UYe,UQc,UV,UK,R,N ARe ARe [],N ANb ANb []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d224 : ¬Viable cfg r224 :=
  close_chunk cfg r224 l224 [r221,r222,r223] (by decide +kernel)
    (closed_cons d221 (closed_cons d222 (closed_cons d223 (closed_nil _))))
def r225 : St := ⟨AHb,[23,127,Aid,As,AHb],0,⟨489139343342857263902943885656064000,244965983362098480964669966727095329⟩⟩
def l225 : List Step := [
N AHb 539639 [BJ,Bl,Bf],N 102069 1058965 [Bl,Bf,BNc],N 461297 5650888 [Bf,BNc,Ba],N 3839551 54233657 [Ba,Bd,Bhc,Br,Bw],N 45399598 683831444 [Bce,BA,⟨94918783,7,0,[127,Aid]⟩,⟨191297317,1,0,[Aid,As]⟩],N 153293788 2165274755 [⟨191297317,1,0,[Aid,As]⟩,Be],N 771630738 8005668906 Zc,N Ai AZk [],Ucd,N 142747374 2016306657 [],N 94918783 1162755091 [],N 191297317 765189268 [],N Ah AUf [Bhc,Br,Bw,Bce,BA,Bc],N AEb 77767875 [Bw,BRb,Bc],N AH 96451324 [BRb,Bc],N Axc 119642882 Za,Une,UCc,N Axc 86741089 Za,UX,Uo,N AA 70745569 [Bw],N AH 90161020 [],N AH Aki [Bce,Bc],N Acf 72565639 Za,Ue,UA,N Acf Acf [],UF,Ul,N AEb 55334833 [Bw,BRb],N AH 64999806 [BRb],N Axc 68794657 Za,Ul,N Axc 59821441 [],N AA 52018801 [Bw],N AH 58709502 [],N AH 60806270 [],N 1205093 14762389 [Bsd,Ba],N 6218264 76173734 [Bhc,Br,Bw,BBe,Bce,BA,Bc],N AEb 86741091 [Bw,BBe,BRb,Bc],N AH 115322236 [BBe,BRb,Bc],N Aeg 155457220 [BRb,Bc],N Axc 215357188 Za,UCd,UAc,N Axc 155535747 Za,UAc,Uzc,N Aeg 110613791 [BRb,Bc],N Axc 137589314 Za,UT,UCb,N Axc 110669665 Za,UCb,UE,N AA ADk [Bw,BBe],N AH 102741628 [BBe],N Aeg 128551162 [],N Aeg 92676420 [],N AH 96451324 [BBe,Bce,Bc],N Aeg 110613791 [Bce,Bc],N Acf 104817035 Za,Ukc,Une,N Acf 84659912 Za,UA,Uld,N Aeg 86697296 [Bce,BA,Bc],N Acf 72565639 Za,Ul,N AK 70733156 Za,Ul,UE,N Acf Acf [],UF,Uo,N Ac Aff [],Uhb,N Ab AAg [BNc,Bh],N AEc 1868477 [Bh,Bsd],N Ae AEe [Bsd],N Ajd 2429018 [],N Ajd 1961899 [],Uoc,N AEc 1167798 [],N Aa 991224 [Bf,BNc],N Ab Akf [BNc,Bh],N AEc 1494782 [Bh,Bsd],N Ae 1638394 [Bsd],N Ajd 1681628 [],N Ajd Ajd [],Uob,N AEc 1027662 [],Uv
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d225 : ¬Viable cfg r225 :=
  close_chunk cfg r225 l225 [] (by decide +kernel)
    (closed_nil _)
def r226 : St := ⟨As,[23,31,127,Aid,As],0,⟨7704437741665468496455139328000,3858521955078968622941231539167⟩⟩
def l226 : List Step := [
N 27651 312801 [Bxb,Brb,BJ,Bl,BIb],N 70182 596547 [Bl,Bf],N 151077 1567423 [Bf,BNc],N Ab Aqg [BNc,Bh],N AEc 3690242 [Bh,Bsd],N Ae Amg [Bsd,Ba],N Ajd 7380480 [Ba,⟨5840767,7,0,[AOb]⟩],N Ac Alg [⟨5840767,7,0,[AOb]⟩],N 5840767 8761150 [],N 5840767 7300958 [],Uq,N Ajd 4577766 Zb,Uc,UXe,N AEc 2008612 [Bsd],N Ajd 2055323 [],N Ab 786430 [BNc],N AEc 794102 [],R,N AL 465146 [Bl,BIb],N Aa 704506 [BIb,Bf],N AF 872956 [Bdc,Bf,BNc],N Auc 1015802 [Bf,BNc],N Ab Asg [BNc,Bh],N AEc 1728341 [Bh,Bsd],N Ae 1769466 [Bsd],N Ajd 1868476 [],N Ajd 1681628 [],UDb,N AEc 1074374 [],N Ab Atg [BNc,Bh],N AEc 1307934 Ze,Uob,UK,N AEc 887526 [],N Ab 851966 [BNc],N AEc 887526 [],Uck,UNg,Uj,Uj,N Aa 499708 [BIb,Bae],Uck,UNg,Uv,Uj,N Acg Acg [],N AF 333310 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d226 : ¬Viable cfg r226 :=
  close_chunk cfg r226 l226 [r225] (by decide +kernel)
    (closed_cons d225 (closed_nil _))
def r227 : St := ⟨Am,[23,31,127,Aid,Am],0,⟨470298970923298040315904000,235548620662900227271914507⟩⟩
def l227 : List Step := [
N 10286 135646 [⟨Atb,1,0,[Aid]⟩,BPb,Bxb,Brb,BJ,Bl],R,R,UPg,Uwb,UUg,N AL 147198 Zk,N Aa 196606 [],Uqh,UJc,Uwb,N Aa Aa []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d227 : ¬Viable cfg r227 :=
  close_chunk cfg r227 l227 [r224,r226] (by decide +kernel)
    (closed_cons d224 (closed_cons d226 (closed_nil _)))
def r228 : St := ⟨Aid,[23,31,127,Aid],0,⟨57409542349035405312000,28757004109742427941877⟩⟩
def l228 : List Step := [
N Aid 41602 [BXf,BAb,⟨Atb,1,0,[Aid]⟩],N 10836 86688 [⟨Atb,1,0,[Aid]⟩,BXc],N 150548 940925 Zf,UHd,Ubb,N Akc 98410 [BJ],N AL 100094 [],R,N Atb 72981 [Bxb,Brb],Udk,N AHb 75390 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d228 : ¬Viable cfg r228 :=
  close_chunk cfg r228 l228 [r227] (by decide +kernel)
    (closed_cons d227 (closed_nil _))
def r229 : St := ⟨7129,[73,127,7129],0,⟨70090759751476445184000,35110238448082508785347⟩⟩
def l229 : List Step := [
N 7129 27179 [BAb,Bgd,BEd],N Am 77302 [Bgd,BPb,BEd,BSc],N 47243 490145 [Bl,Bvf,Bz],N Aa 761849 [Bvf,Bz,Bf],N 228127 1126376 [Bz,Bf,Bm],N Aq 1982214 Zm,N Au 3047034 Zf,N 656333 8040079 [Bh,Ba],N 1754575 21493543 Zb,N Ac AMf Zd,Uk,Ufb,N Ab AXi Ze,N Ae Amg Zb,Uq,N Ab 1703932 Zo,N Al 1900310 Ze,N Ae AAf Zj,UFc,Ush,Urg,N Aq 1048444 [BF,Bf,Bde],N Au 1310552 [Bf,Bde],N Ab APh [Bde,Bh],N Avf 2623468 Ze,UXe,Umc,N Avf 1425798 [],N Ab AAg [Bde,Bh],N Avf 1825022 Ze,N Ae Aji [],Uoc,N Avf 1083606 [],N Ab 1048574 [Bde,Bm,Bh],N Avf 1083606 Zo,USj,UO,UO,UGd,URe,N 228127 527543 [Bz,Bf],N Aq 655277 Zm,N Au 688039 Zf,Uvg,UO,UTc,Uv,Uib,Ut,Uv,Uv,N As 139238 [BEd,BSc,Bl],N 75668 539134 [Bl,Bvf,Bf],N 179019 1521661 [Bvf,Bf,Bde],N 831627 7068829 [BB,Ba],N Aw 10679611 ZH,N Ac Ahg Zn,N AB 25512399 [],N AB 14536134 [],USb,N Ab 2818042 [Bde,Bh,BB],N Avf 4106299 [Bh,BB],N Ae ATg [BB,Ba],N Aw 8603020 ZH,N Ac Axe Zn,UJg,N AB 10086297 [],UEc,N Aw 4746494 ZH,UKg,Uhc,ULg,N Ae 3801077 [BB],N Aw 4301510 Zb,Ui,N Aw 2966558 [],N Avf 1825022 [],N 228127 698638 Zf,UVe,UK,Upb,N AAc 134427 Zk,Uze,N Aa 172030 ZE,UYj,N AI 115881 [],Ume,N AO 50218 [],N AI AI []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d229 : ¬Viable cfg r229 :=
  close_chunk cfg r229 l229 [] (by decide +kernel)
    (closed_nil _)
def r230 : St := ⟨AL,[Am,AO,Akc,AL],1,⟨35156646646761431033329527407015834419200,17606588235642584386238392889813646845667⟩⟩
def l230 : List Step := [
N 126125 1308546 [Bl,Bbd,Buc,Bz,Bf,Bm,BYb],N 3342571 40946494 [Ba,⟨11959039,8,1,[AO]⟩],N 16460798 201644775 [Bg,BCb,BRc],N Af 411038545 [BCb,BRc,Bob],N 140784255 1724607123 [Bob,BO],N AKb 2889304054 [BO,Be],N Aib 3489633364 Zc,Usb,N Ai 3489660926 [],N Aib 1879033350 [⟨1760352001,1,0,[AO,AL]⟩],N 1760352001 1760352001 [],N AXc 419379197 [Bob],N AKb 459227134 [],N AKb 440092670 [],N AVb 280459832 [],Unf,N 11959039 47836156 [],N 548150 4659275 [],N 388050 3298425 [Bf,Bm],N 1493362 15493630 [],N Al 5176706 Zj,N Ao 7208069 [],N Aq 2473672 [BF,Bf,BYb,Bs],N Au 4947335 [Bf,BYb,Bs,Bnd],N 3350272 41040832 [⟨11959039,8,1,[AO]⟩,Bd],N 11959039 47836156 Zg,N Ah Ani [],N Ah 51380122 [],N Aqc 6219565 [],N Ap 7045114 [],N Asd 3924058 [],N Ab 5930996 [Bh,BYb,Bs,Bnd],N Ae 9895907 [BYb,Bs,Bnd],N 2180873 22626557 [],N 2043078 25027705 Zt,N AG 32112611 [],N Asd 11398456 [],N Aqc 7321767 [],N Ap 8765432 [],N Asd 5232078 [],N Aqc 2440589 [],N Ap 3031037 [],N Ab 1998844 [Bm,Bh,BYb,Bs],N Al 2424533 [Bh,BYb,Bs,Bj],N Ae Aug [BYb,Bs,Bj,Bnd],N Aqc 3149147 Zj,Udi,N Ap 3768316 Zj,N Ao 4193786 [],N Ao 3276394 [Bnd],Uek,Uek,N Aqc 2361860 Zj,Ufe,N Ap 3031037 Zj,N Ao 3014283 [],Ufe,N Ae AAf [BYb,Bs],N Aqc 2361860 [],N Ap 3031037 [],N Aqc 1810759 [],N Ap 2293758 [],N Al 1376086 [BYb,Bs],N Aqc Aqc [],UUi,N Aqc Aqc []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d230 : ¬Viable cfg r230 :=
  close_chunk cfg r230 l230 [] (by decide +kernel)
    (closed_nil _)
def r231 : St := ⟨Aq,[23,AO,Akc,Aa,Aq],1,⟨12820840300349123076185139600289021761788313600,6420722402105369755729348856926825451991248061⟩⟩
def l231 : List Step := [
N Aq 1752866 [BF,Bf,Beb,BYb,Bs],N Au 2358994 [Bf,Beb,BYb,Bs],N Ab 4456439 [Beb,Bh,BYb,Bs,Bnd,Bpb,Ba],N Asb 5475833 [Bh,Ba],N Ae 9895907 Zb,Ulc,Ur,N Ae 6094830 [BYb,Bs,Bnd,Bpb,Ba],N Aqc 7872868 [Bpb,Ba],N ACb 8595557 Zb,UNb,Ufb,N Ap 9338872 [Bpb,Ba],N ACb 9884890 Zb,N Ac AOd Zt,Ugf,N Ac Akg Zt,Udc,N Asd 6353237 Zb,Ux,N ACb 5802001 Zb,UJ,UJ,N Aqc 5038636 [Bpb,Ba],N ACb 4297778 Zb,UN,Up,N Ap 5898235 [Bpb,Ba],N ACb 5372223 Zb,Uyb,Uhb,N Asd 3924058 [],N ACb 3868000 [],Ui,N Asb 2531836 [],N Aqc 2283131 [],N Ap 2785277 [],N Ab 2818042 [Beb,Bh,BYb,Bs],N Asb 3061756 Ze,Uak,N Ae AOg [BYb,Bs,Bnd],N Aqc 3621519 [Bpb],UAe,N Ap 4259836 [Bpb,Ba],Ufk,UN,Uek,N Aqc 2912961 [],N Ap 3276797 [],N Asb 1648638 [],Ugk,Uhk
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d231 : ¬Viable cfg r231 :=
  close_chunk cfg r231 l231 [] (by decide +kernel)
    (closed_nil _)
def r232 : St := ⟨Aa,[23,Am,AO,Akc,Aa],1,⟨48913595334624599698545429435848117452800,24496195894507936544934584420061826676451⟩⟩
def l232 : List Step := [
N Aa 1114103 [Bbd,Buc,Bsc,Bz,Bf,Beb,Bm],N 207910 2157066 Zf,N Ab 4194296 [Bh,Bpb,Ba],N Ae ATg [Bpb,Ba],N ACb 6016890 Zb,Ux,Ux,Ufk,UN,N Aic 1938661 [Bz,BAc,Bf,Bm],N 572326 5937882 Zb,UJ,N AFc 3526953 [Bf,Bm],N 1021184 12509504 [Bm,Bh,Ba,Bwf,Bq],N 39272862 517910867 Za,N 94682624 1248627104 Zs,N AS 1644154595 [],N 39096884 515590157 Za,N 93666193 1235222920 Zs,Ucf,N Ac AOh [Bwf],N Afj 17938414 Zg,Us,N Afj 12706376 Zw,Ub,Ub,N Al 5176706 [Bj,Ba],N Ao 7208069 Zb,USb,Uyb,N Ab AXi Zo,N Al 4718011 [Bh,Bj,Ba],N Ae 7012331 [Bj,Ba],N Ao Aei Zb,Ulc,UBd,N Ao 5635399 Zb,Ur,Uc,N Ae Avh Zb,Uc,UEd,Unb,N AZb 1575032 [Bz,Bf,Bm],N 350515 3636592 Zm,N 1057816 10974841 Zb,N Ac Atj [],N 1057547 12954950 Zb,N Ac 17039225 Zg,Us,N Ab Aqg Zo,N Al 3210868 [Bh,Bj],N Ae 4259827 [Bj,Ba],N Ao 5242232 Zb,Uyb,Ui,UQi,UXe,N Al 1703726 [],R,N Ab AAg [Beb,Bm,Bh,BYb,Bs],N Asb 1471998 Zo,USi,Usg,URc,N Al 1703726 [Bh,BYb,Bs],N Ae 1966074 [BYb,Bs],N Aqc 1732030 [],N Ap 2211838 Zj,Unb,Ugk,Uhk,N Ae Ari [BYb,Bs],Ugk,Uhk,N Aqc 1417116 [],Ugi,Uqc,Urg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d232 : ¬Viable cfg r232 :=
  close_chunk cfg r232 l232 [r231] (by decide +kernel)
    (closed_cons d231 (closed_nil _))
def r233 : St := ⟨Akc,[23,Am,AO,Akc],1,⟨373181116749760434711802897917542400,186892568871130429652131931701610781⟩⟩
def l233 : List Step := [
N Akc 594401 [BHb,BJ,Bl,Bbd,Buc,Bsc,Bz,Bf],N 157818 1637361 [Bz,Bf,Bfb,Bm],N 396638 4115119 [BF,Bf,Bfb,Bpb],N 1629741 16908562 [Bpb],N ACb 26001561 [],N 1629104 19956524 [Bpb,Bd],N ACb 32448229 Zg,Uwc,UH,N 1004735 10424125 [Bpb,Bcb],N ACb 11818891 ZL,N Ajb 16056095 [BWb],N ADc 19005173 [],N Ajb 13107017 [BWb],N ADc 13107016 [],UAe,N Ab 2818042 [Bfb,Bm,Bh],N AX 4382659 [Bm,Bh,Bpb],N Al 6552793 [Bh,Bj,Bpb,Bcb],N Ae AIk [Bj,Bpb,Bcb],N Ao 23721101 [Bpb,Bcb],N 4388003 45525530 ZL,N 26913146 279223889 [],N Ajb 37354999 [BWb],N ADc 56360169 [],N ACb 15472003 ZL,N Ajb 19988201 [BWb],N ADc 24247979 [],UPh,N ADc 16383769 [],N Ao 8387572 [Bpb,Bcb],N ACb 8595557 ZL,N Ajb 10157938 [],Uik,N ACb 6016890 ZL,N Ajb 6225832 [],N Ajb 6553508 [],N Ae ATg [Bpb,Bcb],N ACb 6016890 ZL,N Ajb 6225832 [],N Ajb 6553508 [],Ufk,N Al 3604036 [Bh,Bj,Bpb],N Ae Amg [Bj,Bpb],N Ao 6028567 [Bpb],N ACb 5587112 [],N ACb 4297778 [],N Ao 4062730 [Bpb],UAe,UAe,N Ae 3604469 [Bpb],UAe,N AX 2129890 [Bm],N Al 2621117 Zj,Uuc,N Al 1834782 [],R,R,N ARc 655276 Zf,N Ab 950270 [],N Aic 607291 [Bz,BAc,Bf],N Aq 901006 [BAc,BF,Bf],N AFc 1214580 Zm,N Au 1703718 Zf,N Ab AXi Ze,UCh,N Ab APh Ze,Uyc,URj,Uug,Ubb,Uxg,UId,N AFc 794148 Zf,UYe,UQc,UV,UK,UTc,N AZb 588797 [Bz,Bf],N Aq 802714 Zm,N Au 917386 Zf,UUe,Uoc,UVe,UK,UUj,N Aq 704422 Zm,N Au 753567 Zf,N Ab APg [Beb,Bh],Uqc,UO,USc,UXb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d233 : ¬Viable cfg r233 :=
  close_chunk cfg r233 l233 [r230,r232] (by decide +kernel)
    (closed_cons d230 (closed_cons d232 (closed_nil _)))
def r234 : St := ⟨Aq,[Afc,AO,AT,AL,Aq],0,⟨11985441967556147064743125550378153202941952000,6002356056464354955602435686670075657209747941⟩⟩
def l234 : List Step := [
N Aq 1294172 [BF,Bf,Bfb],N Au 1703718 [Bf,Bfb],N Ab 3047417 Zdb,N AX 4956091 Ze,N Ae 8388584 ZL,Uik,UAj,N AX 2375647 [],N Ab APh Zdb,N AX 2949079 Ze,N Ae 3604469 [],Uyc,Ujk
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d234 : ¬Viable cfg r234 :=
  close_chunk cfg r234 l234 [] (by decide +kernel)
    (closed_nil _)
def r235 : St := ⟨Ab,[Afc,Am,AO,AT,AL,Ab],0,⟨23973810425642768100201607742326414610792448000,12006200616439322525983015588270595114632835397⟩⟩
def l235 : List Step := [
N Ab Akf [Bfb,Bm,Bh],N AX 1515498 Zo,USi,Ush,URc,Ubk,Uob,UV
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d235 : ¬Viable cfg r235 :=
  close_chunk cfg r235 l235 [] (by decide +kernel)
    (closed_nil _)
def r236 : St := ⟨AL,[Afc,Am,AO,AT,AL],0,⟨45726414538655792427447524532940701696000,22900054009424842740680229699135387897531⟩⟩
def l236 : List Step := [
N AL 889078 [Bl,Bz,Bf,Bfb],N 251936 3086216 [Bz,Bf,Bfb,Bm],N 6490598 79509825 [Bjc,Bc],N ACc 137053175 Za,N Ad AGd [Bxc],N Anc Anc [],Um,N Ab 6914034 [Bfb,Bm,Bh,Ba],N 1865705 26353083 [Ba,Bcb,Bjc,Bd],N Ac AVj [Bcb,Bjc,Bd,Bg],N 9360476 132216723 [BWb,Bjc,Bd,Bg],N 87234124 1395745984 [Bob,BZf],N AKb 2047387640 [],N AUk 1415777487 [],N 22315228 336123121 [Bg,Bob],N 66622742 1003505051 [Bob,BZf],N AKb 1377681403 [BO],N Aib 1342166678 [],N AUk 956606410 [],UWi,N 21174144 318935544 [Bg,Bob],N 57389301 864426346 [Bob,BZf],N AKb 1109798908 [BO],Uti,N AUk 765285128 [],N AKb AKb [],Uie,N ACc 61472380 ZN,N Ah Amk Zd,URf,Ujd,N Ah 60817288 Zd,Ujd,ULe,N Ajb 41942456 [BWb,Bjc,Bd],N ADc 56360169 [Bjc,Bd],N ACc 79611770 [Bd,Bc],N Ah 112197410 Za,Ukc,Uo,N Ah AUf Za,Ue,N ACc 52402684 Zg,UKh,N Ah 51380122 [],N ACc 29224574 Zg,N Ah Afg [],UYb,N Al 12843475 [Bh,Bj,Ba],N 6475802 91470703 [Bjc,Bc],N ACc 167285493 Za,N Ad Awf [Bxc],N Anc 188741374 [],Uld,N Ao 23721101 [Ba,Bjc,Bd],N Ac AMf [Bjc,Bd,Bg],N ACc 43332988 ZN,N Ah AKg Zd,UQf,UY,N Ah Arj Zd,UBb,Uk,N ACc 24185854 Zg,UMc,Ujc,N Ac AOh [Bjc],Ukk,N Ae AIk Zb,N Ac AOh [Bjc],Ukk,Unc,N AX 4956091 [Bm,Ba],N Al 8387576 [Bj,Ba,Bcb],N Ao 12188190 [Ba,Bcb],N Ac AAh ZL,N Ajb 20971228 [BWb,Bjc],N ADc 26214032 [Bjc],N ACc 28216830 [],N ACc 22170366 [],UPh,N ADc 16383769 [Bjc],Ukk,N Ac AXd ZL,UQh,N ADc 11796314 [],Uik,N Ac APd ZL,N Ajb Ajb [],N Al 3997204 Zj,UWf,Up,R,R,N AX 942066 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d236 : ¬Viable cfg r236 :=
  close_chunk cfg r236 l236 [r234,r235] (by decide +kernel)
    (closed_cons d234 (closed_cons d235 (closed_nil _)))
def r237 : St := ⟨AT,[23,Afc,Am,AO,AT],0,⟨485377192368543992309013295398912000,243082297593860782539304188639224133⟩⟩
def l237 : List Step := [
N AT 547832 [BJ,Bl,Bz,Bf],R,N Aa 876536 [Bz,Bf,Bfb],N Aq 1179499 [BF,Bf,Bfb],N Au 1408843 [Bf,Bfb],N Ab APh Zdb,N AX 2621404 Ze,N Ae Aqi [⟨2897263,4,0,[23,Afc]⟩],N 2897263 2897263 [],Umc,Ujk,N Ab AAg Zdb,N AX 2007011 Ze,Ubb,Ule,N AX 1310702 [],N Ab APg [Bfb,Bm,Bh],N AX 1269742 Zo,Ubk,Uob,UV,N Al 1179502 Ze,UWe,UWe,N AX 901107 [],Uib,Ut,N Ab AQg [Bfb],N AX 778228 [],N Ab 688126 [Bfb],N AX 696310 [],UL
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d237 : ¬Viable cfg r237 :=
  close_chunk cfg r237 l237 [r236] (by decide +kernel)
    (closed_cons d236 (closed_nil _))
def r238 : St := ⟨Aa,[23,Afc,Am,AO,Aa],1,⟨776603507789670387694421272638259200,388933456559832598398529514631913797⟩⟩
def l238 : List Step := [
N Aa 524284 [Bbd,Buc,Bsc,Bz],N ARc 532411 Zf,Uv,N Aic 537219 [Bz,BAc,Bf],N Aq 606131 [BAc,BF,Bf],N AFc 654004 Zm,N Au 720803 Zf,Uvg,UO,USc,N Au 589748 Zf,N Ab 819198 [],UEb,UXi,Upb,Uj,N AZb 544637 [Bz,Bf],Uib,Ut,UUc,UXb,UL,Uib,Ut,Upb,Upb
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d238 : ¬Viable cfg r238 :=
  close_chunk cfg r238 l238 [] (by decide +kernel)
    (closed_nil _)
def r239 : St := ⟨AO,[23,Afc,Am,AO],1,⟨5925014555280078031115884953600,2967349425577226071354681925307⟩⟩
def l239 : List Step := [
N 29051 328638 [BXc,BHb,BJ,Bl,Bbd,Buc,Bsc,Bz],R,R,N AL 506362 [Bl,Bbd,Buc,Bz],N Aa 761849 [Bbd,Buc,Bz,Bf],N ARc 1023868 Zf,UUe,URc,N Aic 1004366 [Bz,BAc,Bf],N Aq 1523519 [BAc,BF,Bf],N AFc 2335731 Zm,N Au 4193768 Zf,N 1927519 23612107 [Ba,Bwf,Bjc,Bd],N Ac Auk [Bwf,Bjc,Bd,Bg],N Afj 64279318 [Bjc,Bd,Bg],N ACc 93720185 ZN,N Ah 174063273 Zd,N Af 285210419 [],N Af 121633855 [],N Ah AEk Zd,UXf,Upc,N ACc 55425916 ZN,N Ah Amk Zd,URf,Uhd,N Ah AWh Zd,URd,UY,N Afj 27655055 [Bjc,Bd],N ACc 32247806 Zg,Uwc,Uag,N ACc 26201342 Zg,UYb,UU,N Ab 4947958 [Bh,Ba],N Ae 8388584 Zb,UNb,Uq,N Au 1998592 Zf,N Ab 3964920 Ze,N Ae 5636079 Zb,Ur,UJd,N Ae Aug [],N AFc 1284652 [Bf,Bm],N Ab 1998844 Zo,N Al 2424533 [Bh,Bj],N Ae 2818039 Zj,N Ao 3014283 [],UFc,Umc,URi,N Ab Asg Zo,N Al 1441614 Ze,UTb,UId,N Aq 999298 Zm,N Au 1212260 Zf,N Ab 1703932 [Bh,Bs],N Ae 1835002 [Bs],UGh,ULf,N Ab Asg [Bh,Bs],N Ae 1441787 [Bs],Umf,UUi,Utg,N ARc 532411 Zf,Uj,N Aic 537219 [Bz,BAc,Bf],N Aq ABf [BAc,BF,Bf],N AFc 654004 Zm,N Au 753567 Zf,Uwg,UV,Utg,Ut,UTc,UEb,UXi,Upb,UL,Uib,Ut,Upb,Uv,R,N ARc 327638 [],N Aic 303645 ZD,Uvd,N AZb 279678 ZD,UTe,UOg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d239 : ¬Viable cfg r239 :=
  close_chunk cfg r239 l239 [r233,r237,r238] (by decide +kernel)
    (closed_cons d233 (closed_cons d237 (closed_cons d238 (closed_nil _))))
def r240 : St := ⟨ATc,[23,73,Afc,Am,ATc],0,⟨12986333271846746369569062912000,6504158074108531811545813030971⟩⟩
def l240 : List Step := [
N ATc 136952 [BXb,BXc,BJ,Bl],N Aoc 156140 [BXc,Bl],N Akc 228313 Zk,N Aa 376828 ZD,UVj,UVg,N Akc 145647 ZT,N AL 158974 Zeb,N Aa 212990 ZE,UWj,UWg,N Aa 180222 ZE,N AC 186878 [],UJc,N Aa 155646 ZE,UWg,Uod
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d240 : ¬Viable cfg r240 :=
  close_chunk cfg r240 l240 [] (by decide +kernel)
    (closed_nil _)
def r241 : St := ⟨Aoc,[Afc,Am,Aoc],1,⟨17034416846430224339458169241600,8531725101068288981569176983787⟩⟩
def l241 : List Step := [
N Aoc 97378 [BXc,BHb],N Akc 114156 [BHb],N AT 133118 Zk,Uod,N AT 102398 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d241 : ¬Viable cfg r241 :=
  close_chunk cfg r241 l241 [] (by decide +kernel)
    (closed_nil _)
def r242 : St := ⟨AT,[23,73,Afc,Am,AT],0,⟨51945333087386985478276251648000,26017585100488149688462398441531⟩⟩
def l242 : List Step := [
N AT AT []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d242 : ¬Viable cfg r242 :=
  close_chunk cfg r242 l242 [] (by decide +kernel)
    (closed_nil _)
def r243 : St := ⟨Am,[23,73,Afc,Am],1,⟨634098304289391912576614400,317601351340814093048772549⟩⟩
def l243 : List Step := [
N Am 84981 [Bgd,BPb,BBc,BXb,BXc,BHb],R,N As 139238 [BBc,BXb,BXc,BHb,BJ,Bl],N 31672 387982 [BXc,BJ,Bl,BI],N 63710 660991 [BJ,Bl,BI,BZb,Bf],N 196807 2041872 Zf,N Ab 3964920 Ze,UCh,N Aa 1605619 [BI,BZb,Bf],N 725837 8891503 Zb,Ukg,N Abb 1746155 Zf,N Ab 3276793 Ze,N Ae 4194292 ZR,N AY 4513139 Zb,Ui,UN,UJd,UYi,N AC 1130616 Zf,UHd,Usg,N Abb 564142 Zf,Uke,Uke,N AL 547577 [Bl,BI,Bf],N Aa 933880 [BI,Bf],N 150601 1844862 Zf,N Ab 3047417 Ze,Uak,N Ab Akf [Bh,⟨1149457,1,0,[73,Afc]⟩],N Ae Apf [⟨1149457,1,0,[73,Afc]⟩],N 1149457 1149457 [],N 1149457 1149457 [],Ulk,Utg,Uj,N Aa 532475 [BI,BZb,Bf],Ulk,USc,N Abb 537278 Zf,N Ab Ab [],Uv,Umk,N Aoc 214904 [BXc,BHb,Bl],N Akc 366088 [BHb,Bl,Bxf],N AT 547832 [Bl,Bf],N 133984 1390084 [Bf,Bfb],N Ab Ali Zdb,N AX 3235795 Ze,UAj,Uyc,N AX 1761255 [],N Ab 720894 [Bfb],N AX 737269 [],N Aa 532475 [Bxf,Bf],N AHg 532380 Zf,Uv,Upb,Unk,N AT 296956 Zk,N Aa 524284 [],N Aa 327677 [Bxf],Unk,N Akc 169266 [BHb,BJ,Bl,BI],N AT 220156 [BJ,Bl,BI],N AL 270844 Zeb,N Aa 401404 ZE,N AC 513916 [],N AC 345725 [],N Aa 303101 ZE,N AC 373757 [],N AC 233598 [],N AL 200189 Zeb,N Aa 303101 ZE,N AC 345725 [Bxf],Unk,UXj,N Aa 221182 ZE,N AC 252286 [Bsc],N AZb AZb [],UYj,N AT 153598 [BJ,Bl,BI],N AL 188414 Zeb,N Aa 262142 ZE,N AC 317693 [],N AC 205566 [],N Aa 204798 ZE,UXj,UWg,N AL 147198 Zk,N Aa 204798 ZE,N AC 214910 [],Udj,Uej,R,R,N Akc 90537 [BHb],N AT 92158 [],R
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d243 : ¬Viable cfg r243 :=
  close_chunk cfg r243 l243 [r239,r240,r241,r242] (by decide +kernel)
    (closed_cons d239 (closed_cons d240 (closed_cons d241 (closed_cons d242 (closed_nil _)))))
def r244 : St := ⟨Afc,[23,73,Afc],1,⟨77404578160326161203200,38774429415311206574139⟩⟩
def l244 : List Step := [
N Afc 35428 [BAb,Bgd,BBc,BXb],R,N AO 58393 [BBc],N ATc 92155 [BXc],N Akc 106283 [BJ],N AL 117758 [],N ATc 40958 [BXb],N Aoc 28541 [],UXg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d244 : ¬Viable cfg r244 :=
  close_chunk cfg r244 l244 [r243] (by decide +kernel)
    (closed_cons d243 (closed_nil _))
def r245 : St := ⟨As,[23,31,127,AO,As],1,⟨12327100386664749594328222924800,6174031619507245049518740584079⟩⟩
def l245 : List Step := [
N As 139238 [BBc,Bve,BQd,Bmd,Bxb,Brb,BHb,BJ,Bl],N ATc 270066 [Bxb,Brb,BJ,Bl,BIb],N AOb 387863 Zk,Uaj,UXb,N AHb 396793 ZT,N AL 547577 [Bl,Bf],N Aa 819193 Zf,N Ab 1048574 Ze,URe,Uj,Ubj,Uj,N AL 323836 [Bl,BIb],N Aa 475132 [BIb],Uck,UNg,UL,UL,N AF 349182 [],N Aa 352252 [BIb],N AF 380926 [],N AF AF [],N APe 131440 [BTf,Brb,Bl],N 58417 178901 [Brb,⟨116833,1,0,[58417]⟩,Bl],N AHb 285691 [⟨116833,1,0,[58417]⟩,Bl],N 116833 401613 Zk,Uaj,UEb,N Aa 475132 [],N 116833 219061 Zk,N Aa 352252 [BIb],N AF 380926 [],N Aa 278525 [BIb],N AF 269822 [],N AHb 182524 Zk,N Aa 262142 [],UUb,N Afe 143836 [⟨79357,1,0,[Afe]⟩,BJ,Bl],N 79357 183512 ZT,Uok,N Aa 303101 [],UZj,N AL 164862 Zk,UVg,Uze,N ATd 139696 [Bxb,Brb,BJ,Bl],N AOb 165412 Zk,UZj,N AHb 182524 ZT,N AL 235517 Zk,N Aa 327677 [],N Aa 245758 [],N AL 158974 Zk,UVg,Uze,N AOb 139744 [BHb,Bl],N AT 163838 Zk,N Aa 212990 [],UUb,N AHb 158717 [BHb,BJ,Bl],N AT 189437 ZT,Uok,N Aa 278525 [],Ucj,N AL 170750 Zk,N Aa 221182 [Buc],N Aic Aic [],N Aa 188414 [Buc],N Aic Aic [],N AT 143358 ZT,N AL 158974 Zk,N Aa 212990 [],Uze,UJc,UUb,Upk
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d245 : ¬Viable cfg r245 :=
  close_chunk cfg r245 l245 [] (by decide +kernel)
    (closed_nil _)
def r246 : St := ⟨AO,[23,31,127,Am,AO],1,⟨752478353477276864505446400,376901997405973081589569659⟩⟩
def l246 : List Step := [
N AO 88174 [BPe,BPb,BBc,Bve,BQd,Bmd,Bxb,Brb,BHb],N 15872 179552 [BPb,Bxb,Brb,BJ,Bl],N 511654 5308410 [Bf,⟨629857,1,0,[31,Abf]⟩,BMb,Bpb],N 21235174 260130881 [Bqd,Bw,⟨106584943,4,0,[23,31,AO]⟩,⟨115893871,4,0,[23,31,Abf]⟩,⟨161243647,9,0,[31,Abf]⟩,⟨186908671,18,0,[23,31]⟩,BWc],N 61244753 692831268 [Bob],N AKb 880185340 [],N 57857328 762993513 [⟨106584943,4,0,[23,31,AO]⟩,⟨115893871,4,0,[23,31,Abf]⟩,⟨161243647,9,0,[31,Abf]⟩,⟨186908671,18,0,[23,31]⟩,BWc,Bob,⟨644974591,11,0,[31,Abf]⟩],N 126554935 1194362198 [],N 115893871 1093748407 [Bob],N AKb 1913446393 [],N 161243647 1007772793 [Bob,BDd],N AKb 1511622650 [],N ASd ASd [],N 186908671 922861562 [Bob],N AKb 1377681403 [],N Apd 991428604 [Bob,BDd],N AKb 1377681403 [],N ASd ASd [],N AKb 937588732 [⟨644974591,11,0,[31,Abf]⟩],N 644974591 806218238 [],N 644974591 644974591 [],N 106584943 226493003 [],N 115893871 210057641 [],N 161243647 241865470 [],N 186908671 233635838 [],N Apd Apd [],N 2726418 23174553 [Bpb],N 13169408 82308800 [Bw],N AH 134193148 [],N 1710019 14535161 [],N ACb 4512667 [],N AOb 225302 Zk,N Aa 352252 ZD,UMd,N AHb 242044 ZT,N AL 306172 [Bl,Bz],N Aa 499708 ZD,Uib,Ut,Uj,Uj,Uvd,N Aa 352252 ZD,UOg,Uok,N Aa 303101 [BIb,Bz],N AF 317438 ZD,Uvd,Umh,Ucj,R,N ATc 136952 [Bxb,Brb,BJ,Bl],UPg,Uwb,UUg,N AL 141310 Zk,Uze,Upk,UJc,Uod,N Aa Aa [],N APe 78498 [BTf,Brb],N 58417 83974 [Brb],N AHb 95230 [],N AHb 79358 [],N Afe 91757 [⟨79357,1,0,[Afe]⟩],N 79357 89276 [],N ATd 86357 [Bxb,Brb],N AOb 82706 [],N AHb 95230 [BJ],N AL AL [],N AOb 82706 [BHb],N AT AT [],N AHb 91262 [BHb],N AT 97278 [BJ],N AL AL [],N AT 87038 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d246 : ¬Viable cfg r246 :=
  close_chunk cfg r246 l246 [r245] (by decide +kernel)
    (closed_cons d245 (closed_nil _))
def r247 : St := ⟨Am,[23,31,73,127,Am],1,⟨80530645706044184985600,40340575554529924177413⟩⟩
def l247 : List Step := [
N Am 51193 [Bgd,BPe,BPb,BEd,BBc,BXb,Bve,BQd,Bmd,⟨45259,2,1,[31,73]⟩,Bxb],R,N Abf 67937 [BPb,BXb,Bxb,Brb],N As 116714 [BXb,Bxb,Brb,BJ],N Aoc 132635 [Brb,Bl],N AHb 158717 Zk,UVg,Upk,N AOb 122632 [],UUg,UJc,N Aa 155646 ZE,UWg,Uod,N AL 117758 [],N Aoc 72193 [Brb],N AHb 75390 [],Udk,UQg,N As 65524 [BEd,BBc,BXb,Bve,BQd,Bmd,⟨45259,2,1,[31,73]⟩,Bxb,Brb],N AI 75322 [BBc,BQd,Bxb,Brb],N ATc 119033 [Bxb,Brb,BJ],UPg,N Aa Aa [],UUg,UJc,UUb,Uwb,N AL 129534 [],N Afe 71918 [],N AOb 68446 [],N AHb 79358 [],N ATc 92155 [BXb,Bxb,Brb,BSc],N Aoc 102415 [Brb],N AHb 115070 [],N AOb 85558 [BSc],Ume,N AHb 95230 [BSc,BJ],Ume,N AL AL [],Ume,N Aoc 67157 [BQd,Bmd,Brb],N Afe 61998 [],N ATd 60958 [],UQg,N APe 51115 [],N Afe 59518 [],N ATd 58418 [Bxb],Uwd,N 45259 45259 [],Udk,UQg,N AI 53305 [BBc,BQd,Bxb],N ATc 70396 [Bxb,Brb],N AOb 59890 [],N AHb 71422 [],N Afe 42158 [],Uwd,N ATc 62716 [BXb,Bxb],N Aoc 62120 [],N AOb 51334 [],N Aoc 47010 [BQd,Bmd],N Afe Afe [],N ATd ATd [],N APe 34685 [],N Afe 42158 [],N ATd ATd [],N 45259 45259 [],Uwd
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d247 : ¬Viable cfg r247 :=
  close_chunk cfg r247 l247 [r246] (by decide +kernel)
    (closed_cons d246 (closed_nil _))
def r248 : St := ⟨127,[23,31,73,127],1,⟨9830401087163596800,4924987859178357243⟩⟩
def l248 : List Step := [
N 2560 28960 [⟨2851,2,0,[23,31]⟩,⟨Aj,7,0,[31]⟩,BZe,⟨Aid,4,1,[73]⟩,⟨7129,1,1,[23,31]⟩,BXf,BAb,Bgd,BPe,BEd,BBc,BXb],N 25099 236871 [Bmd,BSc,BHb,Bl,BI],N 65643 525144 [Bl,BI,Bf],N 131503 1117775 [BI,Bf],N 1092252 9284142 Zb,Ulc,Uug,Ubb,Ulk,UVe,UV,UL,N AAc 268855 [BHb,Bl],N AT 547832 [Bl,Bf],N 153353 1303500 [Bf,Bfb],N Ab Ali Zdb,N AX 3522511 Ze,N Ae Avh Zb,Up,UYi,Ujk,Uj,Ubj,UL,N AT 368635 Zeb,N Aa 532475 [BI,Bf],N AC 803578 [Bf,Bfb,Byf],N Ab APg [Bfb,Byf,Bh],N AX 1228783 [Byf,Bh],N Ajh 1086229 Ze,UO,UK,N Ajh 905191 [],UO,N AX 819188 [Byf],N Ajh Ajh [],N Ajh Ajh [],Uv,Umk,UZi,Umk,N AC 270974 [],R,R,R,R,R,R,N AO 37955 [BPe,BBc,Bve],N Abf 50159 [Bxb],Uwd,N ATc 47357 [Bxb],Uwd,N APe APe [],N Abf 31111 [BXb],UXg,N AI 23176 [BBc],N ATc 24318 [],N ATc 29438 [BXb],UXg,UXg
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d248 : ¬Viable cfg r248 :=
  close_chunk cfg r248 l248 [r162,r217,r228,r229,r244,r247] (by decide +kernel)
    (closed_cons d162 (closed_cons d217 (closed_cons d228 (closed_cons d229 (closed_cons d244 (closed_cons d247 (closed_nil _)))))))
def r249 : St := ⟨73,[23,31,73],1,⟨76800008493465600,38779431962034309⟩⟩
def l249 : List Step := [
N 120 1020 [BCe,BYc,Bke,Bzf,⟨919,3,1,[23]⟩,Bee],R,N 257 1718 [⟨457,1,0,[229]⟩,Bee],N 591 4210 [Bee,⟨Aj,7,0,[31]⟩],N 1465 9156 [⟨7927,3,0,[991]⟩,BAb],N 7927 9908 [BAb,Bgd],N Am 20477 [Bgd,BPb],N AO 26860 [BPb],N As 32762 [],N As 21499 [],N AO 10510 [],N Am 14334 [Bgd],N AO 18686 [BPb],N As 19452 [],N Aj 4462 [],N 991 2477 [⟨1831,3,0,[229]⟩],N 1831 2746 [],N 367 1651 [Bzf,Bje,Bee,Bud,BAf],N 619 1663 [Bje,⟨1237,1,0,[619]⟩],N 733 2657 [⟨1237,1,0,[619]⟩],N 1237 4252 [⟨2473,1,0,[1237]⟩],N 2473 5718 [],N 1237 2009 [],N 733 2107 [Bee,Bud,BAf],N 991 2848 [Bud,BAf],N AM 3916 [BVd],N 2557 4634 [],N 1459 2735 [],N AM 2717 [BVd],N 2557 2716 [],N 1459 1641 [],N 991 1858 [Bud,BAf],N AM 2318 [],N 1459 1459 [],N AM 1678 [],N 1459 1459 [],N 619 850 [],N 919 919 [],N 991 1052 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d249 : ¬Viable cfg r249 :=
  close_chunk cfg r249 l249 [r248] (by decide +kernel)
    (closed_cons d248 (closed_nil _))
def r250 : St := ⟨37,[23,31,37],1,⟨1037837952614400,531225095370333⟩⟩
def l250 : List Step := [
N 45 382 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,BCe,BYc,Bke],R,R,N 127 737 [BYc,Bke,Bzf],N 229 873 [⟨457,1,0,[229]⟩],N 457 1142 [Bee],N 991 1176 [],N 367 917 [Bzf,Bje,Bhe],N 619 773 [Bje],N 733 824 [],N 733 1007 [Bhe,Bee],N 739 739 [],N 991 991 [],N 739 739 [],N 619 619 [],N 229 314 [],N 367 389 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d250 : ¬Viable cfg r250 :=
  close_chunk cfg r250 l250 [r24,r249] (by decide +kernel)
    (closed_cons d24 (closed_cons d249 (closed_nil _)))
def r251 : St := ⟨31,[23,19,31],1,⟨27311525068800,14357435010009⟩⟩
def l251 : List Step := [
N 31 166 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩,BCe,BBf],R,N 61 274 [BCe,BBf,BYc],N 127 436 [BBf,BYc,Bke,⟨379,2,1,[19]⟩],N 151 575 [BYc,Bke,Bie],N 229 615 [⟨457,1,0,[229]⟩,Bie],N 457 685 [Bie],N 487 852 [],N 487 669 [],N 367 665 [Bie],N 487 760 [Bje],N 733 778 [],N 487 608 [],N 229 400 [],N 367 435 [⟨379,2,1,[19]⟩],N 379 379 [],N 379 379 [],N 151 320 [BYc],UBe,UBe,N 127 246 [BBf,BYc],N 151 302 [BYc],UBe,UBe,N 151 178 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d251 : ¬Viable cfg r251 :=
  close_chunk cfg r251 l251 [r250] (by decide +kernel)
    (closed_cons d250 (closed_nil _))
def r252 : St := ⟨19,[23,19],1,⟨853485158400,463143064839⟩⟩
def l252 : List Step := [
N 19 93 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],R,N 37 127 [⟨73,1,0,[37]⟩,BCe],N 73 154 [BCe],N 127 254 [BYc],UBe,N 127 166 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d252 : ¬Viable cfg r252 :=
  close_chunk cfg r252 l252 [r251] (by decide +kernel)
    (closed_cons d251 (closed_nil _))
def r253 : St := ⟨3,[23],2,⟨42674257920,24375950781⟩⟩
def l253 : List Step := [
N 7 52 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],R,N 31 100 [⟨61,1,0,[31]⟩],N 61 118 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d253 : ¬Viable cfg r253 :=
  close_chunk cfg r253 l253 [r252] (by decide +kernel)
    (closed_cons d252 (closed_nil _))
end FiveLarge.ThreePacked.Tree23
namespace FiveLarge.ThreePacked
theorem closed_23 : ¬Viable (fiveCfg [3,7,13,23,79,157,313]) (fiveRoot [3,7,13,23,79,157,313] [23] 2) := Tree23.d253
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

