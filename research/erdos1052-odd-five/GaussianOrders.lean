import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two primitive primes in every binary divisor block of the odd-five family

For every odd d ≥ 5, the cyclotomic
value Φ_(2d)(4) has at least two distinct prime divisors. For a unitary
perfect n whose only repeated odd prime is 5, suppose e = v₅(n) is odd
and write a = v₂(n). Every nontrivial d | a/2 forces two distinct simple
binary primes of exact order 4d, both 1 modulo 12d. Every nontrivial
j | e supplies a separate simple prime where 5 has order 2j; that prime
is 1 modulo 6j. The doubled divisor count is τ(e) + 2τ(a/2) + 35 ≤ a.
The number-level theorems derive all auxiliary lower bounds.

Schinzel proved the classical primitive-prime result in “On primitive prime
factors of a^n − b^n” (1962), DOI 10.1017/S0305004100040561.
Pomerance, “Cyclotomic primes”, §2, records the two primitive prime factors
for indices 8k+4, k≥3. At d=5 the two factors of Φ₂₀(2)=205 are 5 and 41.
The Gaussian factorization and uniform Möbius estimate below give an
independent Lean proof of the two-factor statement. The application here
uses disjoint exact orders for the two exponents and the valuation budget
of the forced core to obtain the constant 35 in the count for unitary-perfect n.
https://doi.org/10.1017/S0305004100040561
https://math.dartmouth.edu/~carlp/cyclotomicprimes.pdf

Credits. Adam M. Carter (@adammcarter) proved the registered unitary balance,
simple-prime supply and exclusion lemmas, Graham-path estimates, and H3.R1's
odd-exponent sieve through 283. @jacklarmer's registered H3.R3 proves the
cyclotomic plus-one product and an earlier bound τ(e) ≤ a. The forced core,
index restrictions and component-size estimate below come from @kaleidoKurt's
odd-five work, using Graham's argument and the component bound of Subbarao
and Warren. The binary Aurifeuillean identity at a single exponent appeared
in the contest work of Progren and RGerhardt-Pressmind. The general
cyclotomic order implication uses Mathlib's roots-of-unity results and the
evaluation argument in `Mathlib.NumberTheory.PrimesCongruentOne`.
-/

/- The following two lemmas are reproduced from @jacklarmer's registered H3.R3 reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3
namespace FiveDivisor

open Polynomial

/-- For odd m, the divisors of 2m outside m are precisely twice the divisors of m. -/
private theorem double_divisors {m : ℕ} (hm : Odd m) :
    (2*m).divisors \ m.divisors = m.divisors.image (2 * ·) := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  ext k
  constructor
  · intro hk
    rcases Finset.mem_sdiff.mp hk with ⟨hk, hn⟩
    have hkd := (Nat.mem_divisors.mp hk).1
    have he : Even k := by
      by_contra h
      have hc : k.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
      exact hn (Nat.mem_divisors.mpr ⟨hc.dvd_of_dvd_mul_left hkd, hm0⟩)
    obtain ⟨r, hr⟩ := he
    have hr' : k = 2*r := by omega
    rw [hr'] at hkd
    exact Finset.mem_image.mpr ⟨r, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hkd, hm0⟩, hr'.symm⟩
  · intro hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by omega⟩, ?_⟩
    intro h
    exact hm.not_two_dvd_nat ((dvd_mul_right 2 d).trans (Nat.mem_divisors.mp h).1)

/-- The plus-one factorization indexed by all divisors of an odd exponent. -/
theorem cyclotomic_plus_one_product {m : ℕ} (hm : Odd m) (q : ℕ) (hq : 1 < q) :
    (∏ d ∈ m.divisors, ((cyclotomic (2*d) ℤ).eval (q : ℤ)).natAbs) = q^m+1 := by
  have hm0 : m ≠ 0 := (by obtain ⟨k, hk⟩ := hm; omega)
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (d := m) (n := 2*m) (dvd_mul_left _ _) (by omega)
  rw [double_divisors hm, Finset.prod_image (by intro i _ j _ e; change 2*i = 2*j at e; omega)] at h
  apply_fun Polynomial.eval (q : ℤ) at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_prod] at h
  rw [mul_comm 2 m, pow_mul, pow_two] at h
  have hq' : (1:ℤ) < q := by exact_mod_cast hq
  have hpos : 0 < (q:ℤ)^m-1 := by
    have := one_lt_pow₀ hq' hm0
    omega
  have eq : (∏ d ∈ m.divisors, (cyclotomic (2*d) ℤ).eval (q : ℤ)) = (q:ℤ)^m+1 := by
    apply mul_left_cancel₀ (ne_of_gt hpos)
    linear_combination h
  have habs := congrArg Int.natAbs eq
  rw [← Int.natAbsHom_apply, map_prod] at habs
  simpa only [Int.natAbsHom_apply, ← Nat.cast_one (R := ℤ), ← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using habs

end FiveDivisor
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3

namespace OddFiveAnchor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 2004/1625 else
  if p=13 then 3507/3250 else
  if p=19 then 56/51 else
  if p=31 then 224/213 else
  if p=37 then 266/255 else
  if p=61 then 217/213 else
  if p=73 then 259/255 else
  if p=79 then 1280/1251 else
  if p=127 then 112/111 else
  if p=157 then 1264/1251 else
  if p=199 then 1400/1389 else
  if p=313 then 1256/1251 else
  if p=397 then 1393/1389 else
  if p=487 then 4880/4869 else
  B p

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c)
    (hp : p.Prime) (hd : c∣p+1) (h3 : ¬3∣p+1)
    (chk : ∀ k : Fin (q/c+1), (c*k.val-1).Prime → ¬3∣(c*k.val-1)+1 →
       c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change (c*k-1).Prime → ¬3∣(c*k-1)+1 → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp h3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : p.Prime) (h3 : ¬3∣p+1)
    (h13 : 13∣p+1 → 1001≤p) (hd : c∣p+1) (hsp : W c≠B c) :
       (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h3 hd).elim
    · rcases lw (q:=97) {13} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤97) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/7)).trans (by norm_num [W,B])
    · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1001) (h13 hd))
      exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/13)).trans (by norm_num [W,B])
    · rcases lw (q:=151) {37} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=853) {487} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤853) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1021) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1021) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤631) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1777) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤6367) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=2503) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤2503) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=5557) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5557) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have hpow : 1≤(2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
  have hu' : 3≤2^K*u := by nlinarith
  have htail := fiber_bound hu' T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((601295421440000/534052262626119)*((640000/634773)*((1000000000/994755249)*((488281250/487207539)*((12500/12499)*((244140625/244117188)*(78125/78122))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=11) Q {19,79,1279,5119} (by decide : 3≤5^1) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {199} (by decide : 3≤5^2) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {499,1999} (by decide : 3≤5^3) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {1249,4999} (by decide : 3≤5^4) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q ∅ (by decide : 3≤5^5) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q {31249} (by decide : 3≤5^6) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 7 (by decide) Q hf)).trans (by norm_num)

theorem small_thirteen_parent {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : Odd e) : ∃ p∈P,13∣p+1 ∧ p<1001 := by
  classical
  by_contra! h13
  have h3 : 3 ∣ 1+5^e := by
    have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have h6 : 6∣5^e+1 := by simpa using hd
    rw [add_comm]
    exact (by decide : 3∣6).trans h6
  obtain ⟨_,_,_,seed,_,_,_,used⟩ := facts hP (hK5 e) E
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c _ hd _ hsp =>
        step (hP p hp).1 (used 3 (by decide) (by decide) (by decide) h3 p hp)
          (h13 p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1025/1024 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^10) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 3126/3125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFiveAnchor

/- Identify the possible supplier below the cut. -/
namespace OddFiveSelection
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option maxRecDepth 10000 in
theorem mandatory_103 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ho : Odd e)
    (parent : ∃ p∈P,13∣p+1 ∧ p<1001) : 103∈P := by
  classical
  have h3 : 3 ∣ 1+5^e := by
    have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have h6 : 6∣5^e+1 := by simpa using hd
    rw [add_comm]
    exact (by decide : 3∣6).trans h6
  obtain ⟨follows,_,uniq,_,_,square,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨p,hp,hd,hb⟩ := parent
  have h13P := follows 13 (by decide) (by decide) (by decide) p hp hd
  have h7u (p : ℕ) (hp : p∈P) (h : 7∣p+1) : p=13 :=
    uniq 7 (by decide) (by decide) (by decide) p hp 13 h13P h (by decide)
  have h11 : 11∉P := fun hh => used 3 (by decide) (by decide) (by decide) h3 11 hh (by decide)
  have h17 : 17∉P := fun hh => used 3 (by decide) (by decide) (by decide) h3 17 hh (by decide)
  obtain ⟨k,hk⟩ := hd
  have hk' : k<78 := by omega
  have eq : 13*k-1=p := by omega
  have small : ∀ t : Fin 78, (13*t.val-1).Prime → ¬3∣(13*t.val-1)+1 →
      13*t.val-1∈({103,181,337,571,727,883}:Finset ℕ) := by decide +kernel
  have sm := small ⟨k,hk'⟩
  change (13*k-1).Prime → ¬3∣(13*k-1)+1 →
      13*k-1∈({103,181,337,571,727,883}:Finset ℕ) at sm
  rw [eq] at sm
  have hh := sm (hP p hp).1 (used 3 (by decide) (by decide) (by decide) h3 p hp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hp
  · have := h7u 181 hp (by decide); omega
  · exact (square 13 (by decide) (by decide) (by decide) 337 hp (by decide)).elim
  · exact (h11 (follows 11 (by decide) (by decide) (by decide) 571 hp (by decide))).elim
  · have := h7u 727 hp (by decide); omega
  · exact (h17 (follows 17 (by decide) (by decide) (by decide) 883 hp (by decide))).elim

end OddFiveSelection

/- The simple prime 103 supplies thirteen uniquely. -/
namespace OddFiveStructural
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem unique_13_parent {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : Odd e) :
    103∈P ∧ (∀p∈P, 13∣p+1 → p=103) ∧ ¬13∣2^a+1 ∧ a%12≠6 := by
  have small := OddFiveAnchor.small_thirteen_parent hP E ha he ho
  have h103 := OddFiveSelection.mandatory_103 hP E ho small
  obtain ⟨_,_,uniq,seed,_,_,_,_⟩ := facts hP (hK5 e) E
  have h13 : ¬13∣2^a+1 := fun h =>
    seed 13 (by decide) (by decide) (by decide) h 103 h103 (by decide)
  refine ⟨h103,fun p hp hd => uniq 13 (by decide) (by decide) (by decide) p hp 103 h103 hd (by decide),h13,?_⟩
  intro hm
  apply h13
  apply (ZMod.natCast_eq_zero_iff _ 13).mp
  have h : a=12*(a/12)+6 := by omega
  have k : (2 : ZMod 13)^12=1 := by decide
  push_cast
  rw [h,pow_add,pow_mul,k,one_pow,one_mul]
  decide

end OddFiveStructural

/- A second abundance estimate forces 37. -/
namespace OddFiveChain
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 64/51 else
  if p=13 then 56/51 else
  if p=19 then 16/15 else
  if p=31 then 256/243 else
  if p=61 then 248/243 else
  if p=127 then 112/111 else
  B p

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,61,127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h61,h127⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h61,h127] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c)
    (hp : p.Prime) (hd : c∣p+1) (h3 : ¬3∣p+1) (hn : p≠37)
    (chk : ∀ k : Fin (q/c+1), (c*k.val-1).Prime → ¬3∣(c*k.val-1)+1 →
       c*k.val-1≠37 → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change (c*k-1).Prime → ¬3∣(c*k-1)+1 → c*k-1≠37 → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp h3 hn)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : p.Prime) (h3 : ¬3∣p+1)
    (hn : p≠37) (hd : c∣p+1) (hsp : W c≠B c) :
       (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,61,127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h3 hd).elim
    · rcases lw (q:=97) {13} (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤97) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/7)).trans (by norm_num [W,B])
    · rcases lw (q:=103) ∅ (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤103) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/13)).trans (by norm_num [W,B])
    · rcases lw (q:=151) ∅ (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=487) ∅ (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤487) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 hn (by decide +kernel) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1777) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h61,h127⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h61,h127])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have hpow : 1≤(2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
  have hu' : 3≤2^K*u := by nlinarith
  have htail := fiber_bound hu' T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((52428800/47773557)*((80000/79101)*((250000000/248502249)*((244140625/243555039)*(3125/3122))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {19,79,1279} (by decide : 3≤5^1) hp hf (by decide +kernel) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {199} (by decide : 3≤5^2) hp hf (by decide +kernel) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {499,1999} (by decide : 3≤5^3) hp hf (by decide +kernel) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q {1249,4999} (by decide : 3≤5^4) hp hf (by decide +kernel) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 5 (by decide) Q hf)).trans (by norm_num)

theorem thirtyseven_forced {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : Odd e) : 37∈P := by
  classical
  by_contra h37
  have h3 : 3 ∣ 1+5^e := by
    have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have h6 : 6∣5^e+1 := by simpa using hd
    rw [add_comm]
    exact (by decide : 3∣6).trans h6
  obtain ⟨_,_,_,seed,_,_,_,used⟩ := facts hP (hK5 e) E
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c _ hd _ hsp =>
        step (hP p hp).1 (used 3 (by decide) (by decide) (by decide) h3 p hp)
          (fun hh => h37 (hh ▸ hp)) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1025/1024 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^10) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 3126/3125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFiveChain

/- The 103 and 37 chains force 13, 7 and 19. -/
namespace OddFiveStructural
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem distinct_parents {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : Odd e) :
    103∈P ∧ 37∈P ∧ (∀p∈P,13∣p+1 → p=103) ∧ (∀p∈P,19∣p+1 → p=37) := by
  obtain ⟨h103,own,_,_⟩ := unique_13_parent hP E ha he ho
  have h37 := OddFiveChain.thirtyseven_forced hP E ha he ho
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP (hK5 e) E
  exact ⟨h103,h37,own,fun p hp hd => uniq 19 (by decide) (by decide) (by decide) p hp 37 h37 hd (by decide)⟩

end OddFiveStructural

namespace OddFiveStructural
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem odd_five_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5)) :
    103∣n ∧ 37∣n ∧ padicValNat 2 n%12≠6 := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨h103,h37,_,_⟩ := distinct_parents hP E ha he ho
  have hm := (unique_13_parent hP E ha he ho).2.2.2
  exact ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h103).1)).2.1,
         (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h37).1)).2.1, hm⟩

theorem three_divisor_subcase {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hm : padicValNat 2 n%4=2) (hd : 3∣padicValNat 2 n) : padicValNat 2 n≤9 := by
  by_contra! hh
  have nc := (odd_five_divisors h hs (by omega) he ho).2.2
  omega

end OddFiveStructural

/- Congruences and necessary prime divisors for an odd repeated exponent of five.
The no-repeated-supply facts and the prime divisor lemma modulo three are from
adammcarter's registered ancestor. -/
namespace OddFiveSupply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p

private theorem period {b t m : ℕ} (h : b^t ≡ 1 [MOD m]) (k : ℕ) :
    b^k ≡ b^(k%t) [MOD m] := by
  calc
    b^k = b^(k%t) * (b^t)^(k/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b^(k%t)*1^(k/t) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

private theorem three_seed {e : ℕ} (ho : Odd e) : 3 ∣ 1+5^e := by
  have d := ho.nat_add_dvd_pow_add_pow (x := 5) (y := 1)
  rw [add_comm]
  exact (by decide : 3∣6).trans (by simpa using d)

theorem indices {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (E : balance a e P)
    (ha : 0<a) (ho : Odd e) : a%4=2 ∧ ¬ 3∣e := by
  have h3 := three_seed ho
  have sq := S_sq hP (hK5 e) E Nat.prime_three (by decide) (by decide)
  have ae : a%2=0 := by
    by_contra nh
    have d := three_dvd_two_pow_add_one (m:=a) (by omega)
    exact sq ((mul_dvd_mul d h3).mul_right _)
  have e3 : ¬ 3 ∣ e := by
    intro hd
    have oe := Nat.odd_iff.mp ho
    have d := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=3) (e:=e) (by omega)
    exact sq ((((by decide : 3*3 ∣ 1+5^3).trans d).mul_left _).mul_right _)
  refine ⟨?_,e3⟩
  by_contra hn
  have a4 : a%4=0 := by omega
  have hz3 := period (by decide : (2:ℕ)^2 ≡ 1 [MOD 3]) a
  have hz5 := period (by decide : (2:ℕ)^4 ≡ 1 [MOD 5]) a
  have hz2 : 2∣2^a := dvd_pow_self 2 (by omega)
  rw [ae, pow_zero] at hz3
  rw [a4, pow_zero] at hz5
  change 2^a % 3 = 1 at hz3
  change 2^a % 5 = 1 at hz5
  obtain ⟨r,hr,hd,hr3⟩ := exists_prime_mod3 (2^a+1) (by omega)
  obtain ⟨_,fromA,_,_,_,_,_,used⟩ := facts hP (hK5 e) E
  have r2 : r≠2 := by rintro rfl; omega
  have r5 : r≠5 := by rintro rfl; omega
  have rP := fromA r hr r2 (by simpa using r5) hd
  exact used 3 Nat.prime_three (by decide) (by decide) h3 r rP (by omega)
end OddFiveSupply

namespace OddFive73
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 12800/10287 else
  if p=13 then 11200/10287 else
  if p=19 then 400/369 else
  if p=31 then 5120/4869 else
  if p=37 then 380/369 else
  if p=61 then 4960/4869 else
  if p=103 then 10400/10287 else
  if p=127 then 1280/1269 else
  if p=199 then 6400/6351 else
  if p=397 then 6368/6351 else
  if p=487 then 4880/4869 else
  if p=499 then 8800/8769 else
  if p=823 then 10300/10287 else
  if p=997 then 43912/43845 else
  if p=1249 then 12500/12489 else
  if p=1993 then 43868/43845 else
  if p=1999 then 1600/1599 else
  B p

set_option maxHeartbeats 0 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,103,127,199,397,487,499,823,997,1249,1993,1999} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h103,h127,h199,h397,h487,h499,h823,h997,h1249,h1993,h1999⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h103,h127,h199,h397,h487,h499,h823,h997,h1249,h1993,h1999] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ p≠73 ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37)

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : Good p) (hd : c∣p+1) (hsp : W c≠B c) :
    (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,103,127,199,397,487,499,823,997,1249,1993,1999} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.2 hd]; norm_num [W,B]
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=7621) {823} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤7621) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/103)).trans (by norm_num [W,B])
    · rcases lw (q:=2539) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2539) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤6367) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=12703) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤12703) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
    · rcases lw (q:=30937) {997} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤30937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/499)).trans (by norm_num [W,B])
    · rcases lw (q:=41149) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤41149) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/823)).trans (by norm_num [W,B])
    · rcases lw (q:=43867) {1993} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤43867) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/997)).trans (by norm_num [W,B])
    · rcases lw (q:=24979) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤24979) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1249)).trans (by norm_num [W,B])
    · rcases lw (q:=87691) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤87691) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1993)).trans (by norm_num [W,B])
    · rcases lw (q:=15991) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15991) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1999)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h103,h127,h199,h397,h487,h499,h823,h997,h1249,h1993,h1999⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h103,h127,h199,h397,h487,h499,h823,h997,h1249,h1993,h1999])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have hpow : 1≤(2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
  have hu' : 3≤2^K*u := by nlinarith
  have htail := fiber_bound hu' T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((6553600000/5876147511)*((5120000/5074449)*((14080000000/14007609369)*((78125000000/77993817489)*(3125/3122))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {19,79,1279} (by decide : 3≤5^1) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {199} (by decide : 3≤5^2) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {499,1999} (by decide : 3≤5^3) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q {1249,4999} (by decide : 3≤5^4) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 5 (by decide) Q hf)).trans (by norm_num)

theorem forced_73 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 12≤a) (he : 7≤e) (ho : Odd e) : 73∈P := by
  classical
  by_contra hx
  have h3 : 3 ∣ 1+5^e := by
    have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have h6 : 6∣5^e+1 := by simpa using hd
    rw [add_comm]
    exact (by decide : 3∣6).trans h6
  obtain ⟨follows,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨h103,_,own13,own19⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h13P := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨(hP p hp).1,used 3 (by decide) (by decide) (by decide) h3 p hp,fun h => hx (h ▸ hp),
     fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide),
     own13 p hp,own19 p hp⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 4097/4096 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 78126/78125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFive73

/- The weighted bound after excluding 313 is strictly below two. -/
namespace OddFive313
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 12800/10287 else
  if p=13 then 11200/10287 else
  if p=19 then 70400/64173 else
  if p=31 then 5120/4869 else
  if p=37 then 66880/64173 else
  if p=61 then 4960/4869 else
  if p=73 then 65120/64173 else
  if p=79 then 2560/2511 else
  if p=103 then 10400/10287 else
  if p=127 then 1280/1269 else
  if p=157 then 2528/2511 else
  if p=199 then 6400/6351 else
  if p=397 then 6368/6351 else
  if p=487 then 4880/4869 else
  if p=499 then 8800/8769 else
  if p=823 then 10300/10287 else
  if p=997 then 43912/43845 else
  if p=1249 then 12500/12489 else
  if p=1459 then 64240/64173 else
  if p=1993 then 43868/43845 else
  if p=1999 then 1600/1599 else
  if p=2917 then 64196/64173 else
  if p=4999 then 19375/19371 else
  if p=5119 then 235520/235473 else
  if p=12799 then 160000/159987 else
  B p

set_option maxHeartbeats 0 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,397,487,499,823,997,1249,1459,1993,1999,2917,4999,5119,12799} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h397,h487,h499,h823,h997,h1249,h1459,h1993,h1999,h2917,h4999,h5119,h12799⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h397,h487,h499,h823,h997,h1249,h1459,h1993,h1999,h2917,h4999,h5119,h12799] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ p≠313 ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37)

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : Good p) (hd : c∣p+1) (hsp : W c≠B c) :
    (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,103,127,157,199,397,487,499,823,997,1249,1459,1993,1999,2917,4999,5119,12799} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.2 hd]; norm_num [W,B]
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=5839) {1459} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5839) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤631) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=7621) {823} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤7621) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/103)).trans (by norm_num [W,B])
    · rcases lw (q:=2539) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2539) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤6367) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=12703) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤12703) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
    · rcases lw (q:=30937) {997} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤30937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/499)).trans (by norm_num [W,B])
    · rcases lw (q:=41149) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤41149) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/823)).trans (by norm_num [W,B])
    · rcases lw (q:=43867) {1993} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤43867) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/997)).trans (by norm_num [W,B])
    · rcases lw (q:=24979) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤24979) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1249)).trans (by norm_num [W,B])
    · rcases lw (q:=29179) {2917} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤29179) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1459)).trans (by norm_num [W,B])
    · rcases lw (q:=87691) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤87691) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1993)).trans (by norm_num [W,B])
    · rcases lw (q:=15991) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15991) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1999)).trans (by norm_num [W,B])
    · rcases lw (q:=128347) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤128347) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2917)).trans (by norm_num [W,B])
    · rcases lw (q:=309937) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤309937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/4999)).trans (by norm_num [W,B])
    · rcases lw (q:=470947) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤470947) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/5119)).trans (by norm_num [W,B])
    · rcases lw (q:=639949) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤639949) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/12799)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h397,h487,h499,h823,h997,h1249,h1459,h1993,h1999,h2917,h4999,h5119,h12799⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h397,h487,h499,h823,h997,h1249,h1459,h1993,h1999,h2917,h4999,h5119,h12799])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have hpow : 1≤(2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
  have hu' : 3≤2^K*u := by nlinarith
  have htail := fiber_bound hu' T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((5697053528623677440000000/5084020805886348333970221)*((13107200000000/13004775116163)*((225280000000/224332074369)*((4843750000000/4838246455581)*((1250000000/1249925001)*((244140625/244123047)*((156250/156249)*(390625/390622)))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {19,79,1279,5119,20479} (by decide : 3≤5^1) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=10) Q {199,12799} (by decide : 3≤5^2) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {499,1999} (by decide : 3≤5^3) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {1249,4999} (by decide : 3≤5^4) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=5) Q {49999} (by decide : 3≤5^5) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {31249} (by decide : 3≤5^6) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q ∅ (by decide : 3≤5^7) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 8 (by decide) Q hf)).trans (by norm_num)

theorem forced_313 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 12≤a) (he : 7≤e) (ho : Odd e) : 313∈P := by
  classical
  by_contra hx
  have h3 : 3 ∣ 1+5^e := by
    have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have h6 : 6∣5^e+1 := by simpa using hd
    rw [add_comm]
    exact (by decide : 3∣6).trans h6
  obtain ⟨follows,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨h103,_,own13,own19⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h13P := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨(hP p hp).1,used 3 (by decide) (by decide) (by decide) h3 p hp,fun h => hx (h ▸ hp),
     fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide),
     own13 p hp,own19 p hp⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 4097/4096 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 78126/78125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFive313

namespace OddFiveTerminal
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 12800/10287 else
  if p=13 then 11200/10287 else
  if p=19 then 70400/64173 else
  if p=31 then 5120/4869 else
  if p=37 then 66880/64173 else
  if p=61 then 4960/4869 else
  if p=73 then 65120/64173 else
  if p=79 then 10240/10011 else
  if p=103 then 10400/10287 else
  if p=127 then 1280/1269 else
  if p=157 then 10112/10011 else
  if p=199 then 6400/6351 else
  if p=313 then 10048/10011 else
  if p=397 then 6368/6351 else
  if p=487 then 4880/4869 else
  if p=823 then 10300/10287 else
  if p=1249 then 12500/12489 else
  if p=1459 then 64240/64173 else
  if p=1999 then 1600/1599 else
  if p=2503 then 10016/10011 else
  if p=2917 then 64196/64173 else
  if p=4999 then 19375/19371 else
  B p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,823,1249,1459,1999,2503,2917,4999} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h397,h487,h823,h1249,h1459,h1999,h2503,h2917,h4999⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h397,h487,h823,h1249,h1459,h1999,h2503,h2917,h4999] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (37∣p+1 → p=73) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313)

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : Good p)
    (hd : c∣p+1) (hsp : W c≠B c) : (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,823,1249,1459,1999,2503,2917,4999} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=5839) {1459} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5839) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=11329) {823} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤11329) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/103)).trans (by norm_num [W,B])
    · rcases lw (q:=2539) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2539) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.2 hd]; norm_num [W,B]
    · rcases lw (q:=6367) {397} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤6367) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=15649) {2503} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15649) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=12703) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤12703) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
    · rcases lw (q:=41149) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤41149) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/823)).trans (by norm_num [W,B])
    · rcases lw (q:=24979) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤24979) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1249)).trans (by norm_num [W,B])
    · rcases lw (q:=29179) {2917} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤29179) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1459)).trans (by norm_num [W,B])
    · rcases lw (q:=15991) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15991) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1999)).trans (by norm_num [W,B])
    · rcases lw (q:=20023) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤20023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2503)).trans (by norm_num [W,B])
    · rcases lw (q:=128347) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤128347) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2917)).trans (by norm_num [W,B])
    · rcases lw (q:=309937) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤309937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/4999)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h397,h487,h823,h1249,h1459,h1999,h2503,h2917,h4999⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h397,h487,h823,h1249,h1459,h1999,h2503,h2917,h4999])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤2^K*u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have htail := fiber_bound hu T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((212770944252174734748286976000000000/189219709627145621978909075756023743)*((429496729600000000/426124113693555249)*((204800000000/203852913849)*((3100000000000000000/3096545470651084419)*((800000000000000000000/799957000472498675001)*((1953125000/1952998047)*((781250000000/781248125001)*((4882812500000/4882807812501)*((15258789062500/15258781250001)*(9765625/9765622)))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=18) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^18*5^1) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=15) Q {199,12799,51199} (by decide : 3≤2^15*5^2) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {499,1999} (by decide : 3≤2^13*5^3) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=10) Q {1249,4999,79999} (by decide : 3≤2^10*5^4) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=9) Q {49999,199999,799999} (by decide : 3≤2^9*5^5) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=7) Q {31249} (by decide : 3≤2^7*5^6) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=5) Q {1249999} (by decide : 3≤2^5*5^7) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {3124999} (by decide : 3≤2^4*5^8) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q {7812499} (by decide : 3≤2^2*5^9) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 10 (by decide) Q hf)).trans (by norm_num)

private def Leaf (p : ℕ) : Prop :=
  (∃k,p+1=2^k) ∨ ∃k j,1≤k ∧ 1≤j ∧ p+1=2^k*5^j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem upper (L : Finset ℕ) (hp : ∀p∈L,p.Prime) (hl : ∀p∈L,Leaf p) :
    ∏p∈L,W p ≤ 18707220957835557353007165858768422651595936550092800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/9322544051779361462249069771788434258163282412512683768207337413943959082634839653503271148200579168805233019331515174589625524510908459645777830174874415218802518799640617709264290853 := by
  classical
  let M := L.filter (fun p => ∃k,p+1=2^k)
  let Z := L.filter (fun p => ¬∃k,p+1=2^k)
  have hM := fixed_slice (K:=19) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^19*1)
    (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hp p (Finset.mem_filter.mp hh).1).two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) (by intro k; fin_cases k <;> norm_num) (by decide)
  have hZ := smooth Z (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,nh⟩ := Finset.mem_filter.mp hh
    exact (hl p hq).resolve_left nh)
  have hall := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃k,p+1=2^k,W p)*(∏ p ∈ L with ¬∃k,p+1=2^k,W p) ≤ _ at hall
  rw [Finset.prod_filter_mul_prod_filter_not] at hall
  exact hall.trans (by norm_num [W,B])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem terminals {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 12≤a) (he : 7≤e) (ho : Odd e) : ({31,127,199,499}:Finset ℕ) ⊆ P := by
  classical
  have h3 : 3 ∣ 1+5^e := by
    have h6 : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact (by decide : 3∣6).trans (by rwa [add_comm] at h6)
  obtain ⟨follows,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨h103,_,own13,own19⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h73 := OddFive73.forced_73 hP E ha he ho
  have h313 := OddFive313.forced_313 hP E ha he ho
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h157 := follows 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨(hP p hp).1,used 3 (by decide) (by decide) (by decide) h3 p hp,
     fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
     own13 p hp,own19 p hp,
     fun hd => uniq 37 (by decide) (by decide) (by decide) p hp 73 h73 hd (by decide),
     fun hd => uniq 79 (by norm_num) (by decide) (by decide) p hp 157 h157 hd (by decide),
     fun hd => uniq 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide)⟩
  obtain ⟨L,hLP,leaf,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) hd hsp)
  have hLF (p : ℕ) (hp : p∈L) : Leaf p := by
    by_cases hh : ∃k,p+1=2^k
    · exact Or.inl hh
    · exact Or.inr (zleaf_form (by decide) (by decide) (hP p (hLP hp)).1 (hP p (hLP hp)).2 (leaf p hp) hh)
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 4097/4096 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^12) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 78126/78125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have hscaled := hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul ht hs (by positivity) (by norm_num))
    (Finset.prod_nonneg fun p hp => nonneg (hP p (hLP hp)).1.two_le))
  intro t ht'
  by_contra no
  have nl : t∉L := fun h => no (hLP h)
  have spec : t.Prime ∧ Leaf t := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
    rcases ht' with rfl|rfl|rfl|rfl
    · exact ⟨by norm_num,Or.inl ⟨5,by decide⟩⟩
    · exact ⟨by norm_num,Or.inl ⟨7,by decide⟩⟩
    · exact ⟨by norm_num,Or.inr ⟨3,2,by decide,by decide,by decide⟩⟩
    · exact ⟨by norm_num,Or.inr ⟨2,3,by decide,by decide,by decide⟩⟩
  have up := upper (insert t L) (fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact spec.1
    · exact (hP p (hLP h)).1) (fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact spec.2
    · exact hLF p h)
  rw [Finset.prod_insert nl] at up
  have hfinal : 2*W t ≤ (4097/4096:ℚ)*(78126/78125)*(18707220957835557353007165858768422651595936550092800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000/9322544051779361462249069771788434258163282412512683768207337413943959082634839653503271148200579168805233019331515174589625524510908459645777830174874415218802518799640617709264290853) := by
    calc
      2*W t ≤ ((4097/4096:ℚ)*(78126/78125)*(∏p∈L,W p))*W t :=
        mul_le_mul_of_nonneg_right hscaled (nonneg spec.1.two_le)
      _ = (4097/4096:ℚ)*(78126/78125)*(W t*∏p∈L,W p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left up (by norm_num)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht'
  rcases ht' with rfl|rfl|rfl|rfl <;> norm_num [W,B] at hfinal

end OddFiveTerminal

namespace OddFiveHigher
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def core : Finset ℕ := {3,7,13,19,31,37,73,79,103,127,157,199,313,499}

theorem core_subset {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (E : OddFiveSupply.balance a e P)
    (ha : 12≤a) (he : 7≤e) (ho : Odd e) : core ⊆ P := by
  obtain ⟨h103,h37,_,_⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h73 := OddFive73.forced_73 hP E ha he ho
  have h313 := OddFive313.forced_313 hP E ha he ho
  have term := OddFiveTerminal.terminals hP E ha he ho
  obtain ⟨follows,_,_,_,_,_,seed,_⟩ := facts hP (hK5 e) E
  have h3 : 3∈P := by
    have h6 : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact seed 3 (by decide) (by decide) (by decide) ((by decide : 3∣6).trans (by rwa [add_comm] at h6))
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h7 := follows 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := follows 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h157 := follows 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have h79 := follows 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
  intro p hp
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | assumption | exact term (by decide)

end OddFiveHigher

namespace OddFiveExtra61
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 512/411 else
  if p=13 then 448/411 else
  if p=19 then 800/729 else
  if p=31 then 320/309 else
  if p=37 then 760/729 else
  if p=73 then 740/729 else
  if p=79 then 40/39 else
  if p=103 then 416/411 else
  if p=127 then 1280/1269 else
  if p=157 then 79/78 else
  B p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,73,79,103,127,157} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h73,h79,h103,h127,h157⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h73,h79,h103,h127,h157] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (37∣p+1 → p=73) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ p≠61

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : Good p)
    (hd : c∣p+1) (hsp : W c≠B c) : (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,73,79,103,127,157} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=619) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=1459) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1459) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=823) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤823) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/103)).trans (by norm_num [W,B])
    · rcases lw (q:=2539) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2539) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.2.1 hd]; norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h73,h79,h103,h127,h157⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h73,h79,h103,h127,h157])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤2^K*u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have htail := fiber_bound hu T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((9444732965739290427392000000000/8373917988218938595781381684111)*((6710886400000000/6642463746758301)*((128000000000/127360263249)*((1250000000000000/1247465714137461)*((800000000000000000000/799957000472498675001)*((1953125000/1952998047)*((781250000000/781248125001)*((4882812500000/4882807812501)*((15258789062500/15258781250001)*(9765625/9765622)))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=18) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^18*5^1) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=15) Q {199,12799,51199} (by decide : 3≤2^15*5^2) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {499,1999} (by decide : 3≤2^13*5^3) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=10) Q {1249,4999,79999} (by decide : 3≤2^10*5^4) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=9) Q {49999,199999,799999} (by decide : 3≤2^9*5^5) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=7) Q {31249} (by decide : 3≤2^7*5^6) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=5) Q {1249999} (by decide : 3≤2^5*5^7) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {3124999} (by decide : 3≤2^4*5^8) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q {7812499} (by decide : 3≤2^2*5^9) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 10 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem forced_61 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 16≤a) (he : 7≤e) (ho : Odd e) : 61∈P := by
  classical
  by_contra hx
  have h3 : 3 ∣ 1+5^e := by
    have h6 : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact (by decide : 3∣6).trans (by rwa [add_comm] at h6)
  obtain ⟨follows,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨h103,_,own13,own19⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h73 := OddFive73.forced_73 hP E (by omega) he ho
  have h313 := OddFive313.forced_313 hP E (by omega) he ho
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h157 := follows 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨(hP p hp).1,used 3 (by decide) (by decide) (by decide) h3 p hp,
     fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
     own13 p hp,own19 p hp,
     fun hd => uniq 37 (by decide) (by decide) (by decide) p hp 73 h73 hd (by decide),
     fun hd => uniq 79 (by norm_num) (by decide) (by decide) p hp 157 h157 hd (by decide),
     fun hd => uniq 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide),fun h => hx (h ▸ hp)⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := fixed_slice (K:=19) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^19*1)
    (fun p hh => (hP p (hmP p hh)).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hP p (hmP p hh)).1.two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) (by intro k; fin_cases k <;> norm_num) (by decide)
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 65537/65536 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^16) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 78126/78125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFiveExtra61

/- The bound after excluding 397 forces the supplier of 199. -/
namespace OddFiveExtra397
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 4/3 else
  if p=7 then 12800/10287 else
  if p=13 then 11200/10287 else
  if p=19 then 70400/64173 else
  if p=31 then 5120/4869 else
  if p=37 then 66880/64173 else
  if p=61 then 4960/4869 else
  if p=73 then 65120/64173 else
  if p=79 then 10240/10011 else
  if p=103 then 10400/10287 else
  if p=127 then 22016/21831 else
  if p=157 then 10112/10011 else
  if p=199 then 2500/2487 else
  if p=313 then 10048/10011 else
  if p=487 then 4880/4869 else
  if p=499 then 8800/8769 else
  if p=823 then 10300/10287 else
  if p=997 then 43912/43845 else
  if p=1249 then 12500/12489 else
  if p=1279 then 20480/20451 else
  if p=1459 then 64240/64173 else
  if p=1993 then 43868/43845 else
  if p=1999 then 1600/1599 else
  if p=2503 then 10016/10011 else
  if p=2539 then 21844/21831 else
  if p=2557 then 20464/20451 else
  if p=2917 then 64196/64173 else
  if p=4999 then 19375/19371 else
  if p=5077 then 109177/109155 else
  if p=5113 then 20456/20451 else
  if p=5119 then 235520/235473 else
  if p=6367 then 79600/79587 else
  B p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,487,499,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,6367} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h487,h499,h823,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113,h5119,h6367⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h487,h499,h823,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113,h5119,h6367] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (37∣p+1 → p=73) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ p≠397

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : Good p)
    (hd : c∣p+1) (hsp : W c≠B c) : (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,103,127,157,199,313,487,499,823,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,6367} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · rw [hp.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=5839) {1459} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5839) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=11329) {823} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤11329) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/103)).trans (by norm_num [W,B])
    · rcases lw (q:=7873) {2539} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤7873) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rw [hp.2.2.2.2.2.2.2.1 hd]; norm_num [W,B]
    · rcases lw (q:=9949) {6367} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9949) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=15649) {2503} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15649) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
    · rcases lw (q:=30937) {997} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤30937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/499)).trans (by norm_num [W,B])
    · rcases lw (q:=41149) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤41149) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/823)).trans (by norm_num [W,B])
    · rcases lw (q:=43867) {1993} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤43867) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/997)).trans (by norm_num [W,B])
    · rcases lw (q:=24979) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤24979) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1249)).trans (by norm_num [W,B])
    · rcases lw (q:=25579) {2557} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤25579) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1279)).trans (by norm_num [W,B])
    · rcases lw (q:=29179) {2917} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤29179) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1459)).trans (by norm_num [W,B])
    · rcases lw (q:=87691) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤87691) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1993)).trans (by norm_num [W,B])
    · rcases lw (q:=15991) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15991) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/1999)).trans (by norm_num [W,B])
    · rcases lw (q:=20023) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤20023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2503)).trans (by norm_num [W,B])
    · rcases lw (q:=126949) {5077} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤126949) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2539)).trans (by norm_num [W,B])
    · rcases lw (q:=112507) {5113} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤112507) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2557)).trans (by norm_num [W,B])
    · rcases lw (q:=128347) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤128347) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/2917)).trans (by norm_num [W,B])
    · rcases lw (q:=309937) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤309937) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/4999)).trans (by norm_num [W,B])
    · rcases lw (q:=436621) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤436621) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/5077)).trans (by norm_num [W,B])
    · rcases lw (q:=40903) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤40903) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/5113)).trans (by norm_num [W,B])
    · rcases lw (q:=470947) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤470947) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/5119)).trans (by norm_num [W,B])
    · rcases lw (q:=318349) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤318349) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/6367)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h487,h499,h823,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113,h5119,h6367⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h103,h127,h157,h199,h313,h487,h499,h823,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113,h5119,h6367])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤2^K*u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have htail := fiber_bound hu T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((626397659878402419098956857344000000000/557251047144422637471323232510702510189)*((167772160000000000/166866740789776713)*((7208960000000/7179061050369)*((3100000000000000000/3096545470651084419)*((800000000000000000000/799957000472498675001)*((1953125000/1952998047)*((781250000000/781248125001)*((4882812500000/4882807812501)*((15258789062500/15258781250001)*(9765625/9765622)))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=18) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^18*5^1) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=15) Q {199,12799,51199} (by decide : 3≤2^15*5^2) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {499,1999} (by decide : 3≤2^13*5^3) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=10) Q {1249,4999,79999} (by decide : 3≤2^10*5^4) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=9) Q {49999,199999,799999} (by decide : 3≤2^9*5^5) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=7) Q {31249} (by decide : 3≤2^7*5^6) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=5) Q {1249999} (by decide : 3≤2^5*5^7) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {3124999} (by decide : 3≤2^4*5^8) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q {7812499} (by decide : 3≤2^2*5^9) hp hf
      (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 10 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem forced_397 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 16≤a) (he : 7≤e) (ho : Odd e) : 397∈P := by
  classical
  by_contra hx
  have h3 : 3 ∣ 1+5^e := by
    have h6 : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact (by decide : 3∣6).trans (by rwa [add_comm] at h6)
  obtain ⟨follows,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨h103,_,own13,own19⟩ := OddFiveStructural.distinct_parents hP E (by omega) (by omega) ho
  have h73 := OddFive73.forced_73 hP E (by omega) he ho
  have h313 := OddFive313.forced_313 hP E (by omega) he ho
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h157 := follows 157 (by norm_num) (by decide) (by decide) 313 h313 (by decide)
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨(hP p hp).1,used 3 (by decide) (by decide) (by decide) h3 p hp,
     fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
     own13 p hp,own19 p hp,
     fun hd => uniq 37 (by decide) (by decide) (by decide) p hp 73 h73 hd (by decide),
     fun hd => uniq 79 (by norm_num) (by decide) (by decide) p hp 157 h157 hd (by decide),
     fun hd => uniq 157 (by norm_num) (by decide) (by decide) p hp 313 h313 hd (by decide),fun h => hx (h ▸ hp)⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := fixed_slice (K:=19) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^19*1)
    (fun p hh => (hP p (hmP p hh)).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hP p (hmP p hh)).1.two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) (by intro k; fin_cases k <;> norm_num) (by decide)
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 65537/65536 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^16) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 78126/78125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z

end OddFiveExtra397

namespace OddFiveHigher

def core16 : Finset ℕ := insert 61 (insert 397 core)

theorem core16_subset {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (E : OddFiveSupply.balance a e P)
    (ha : 16≤a) (he : 7≤e) (ho : Odd e) : core16 ⊆ P :=
  Finset.insert_subset_iff.mpr ⟨OddFiveExtra61.forced_61 hP E ha he ho,
    Finset.insert_subset_iff.mpr ⟨OddFiveExtra397.forced_397 hP E ha he ho,
      core_subset hP E (by omega) he ho⟩⟩

end OddFiveHigher

/- Effective bounds for the sizes of individual components in a unitary
perfect balance. The estimate also controls prime exponents. -/

namespace OddFiveSize

def up (L : List ℕ) := (L.map (· + 1)).prod

private theorem prod_le_up (L : List ℕ) : L.prod ≤ up L := by
  induction L with
  | nil => rfl
  | cons h T ih =>
    change h*T.prod ≤ (h+1)*up T
    exact Nat.mul_le_mul (by omega) ih

/-- An elementary product form of the union bound. -/
private theorem shortfall (m : ℕ) (L : List ℕ) (h : ∀ x ∈ L, m ≤ x) :
    (m+1)*up L ≤ (m+1)*L.prod + L.length*up L := by
  induction L with
  | nil => simp [up]
  | cons x T ih =>
    have hx := h x (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    have h1 := Nat.mul_le_mul_left x hi
    have h2 := Nat.mul_le_mul_right (up T) (show m+1 ≤ x+1 by omega)
    change (m+1)*((x+1)*up T) ≤ (m+1)*(x*T.prod)+(T.length+1)*((x+1)*up T)
    nlinarith only [h1,h2,Nat.zero_le (T.length*up T)]

private theorem up_pos (L : List ℕ) : 0 < up L := by
  induction L with
  | nil => decide
  | cons x T ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem prod_lt_up (x : ℕ) (T : List ℕ) : (x::T).prod < up (x::T) := by
  change x*T.prod < (x+1)*up T
  have h := Nat.mul_le_mul_left x (prod_le_up T)
  have hh := up_pos T
  nlinarith only [h,hh]

private theorem next_le {U V x : ℕ} {T : List ℕ} (hV : 0<V)
    (E : U*up (x::T) = V*(x::T).prod) (hs : ∀ y ∈ T, x ≤ y) :
    x+1 ≤ (T.length+1)*V := by
  let L := x::T
  have h : ∀ y ∈ L, x ≤ y := by simpa [L] using And.intro (le_refl x) hs
  have hlt := prod_lt_up x T
  have hu : U < V := by
    by_contra! hv
    have h₁ := Nat.mul_le_mul_right (up L) hv
    have h₂ : V*L.prod < V*up L := Nat.mul_lt_mul_of_pos_left hlt hV
    change U*up L = V*L.prod at E
    omega
  have hn := shortfall x L h
  have hprod := Nat.mul_le_mul_left V hn
  have hplus := Nat.mul_le_mul_right ((x+1)*up L) (show U+1 ≤ V by omega)
  change U*up L = V*L.prod at E
  have hEq := congrArg ((x+1)*·) E
  have hfin : (x+1)*up L ≤ (L.length*V)*up L := by
    nlinarith only [hprod,hplus,hEq]
  exact Nat.le_of_mul_le_mul_right hfin (up_pos L)

/-- If the denominators of a finite exact completion are ordered increasingly,
each update multiplies the current denominator by at most m times itself. -/
theorem component_bound {U V M : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0<x)
    (hs : L.Pairwise (· ≤ ·)) (hV : 0<V) (hM : L.length≤M)
    (E : U*up L=V*L.prod) :
    ∀ z ∈ L, z ≤ (M*V)^(2^(L.length-1)) := by
  induction L generalizing U V with
  | nil => simp
  | cons x T ih =>
    have hx := hpos x (by simp)
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    have hnext := next_le hV E hl
    have hn : x ≤ M*V := by
      have h := Nat.mul_le_mul_right V hM
      simp only [List.length_cons] at h
      omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hn.trans (Nat.le_self_pow (by positivity) _)
    · have hT : T ≠ [] := by rintro rfl; simp at hzt
      have hTlen : 0<T.length := List.length_pos_iff.mpr hT
      have E' : (U*(x+1))*up T=(V*x)*T.prod := by
        change U*((x+1)*up T) = V*(x*T.prod) at E
        simpa [Nat.mul_assoc] using E
      have h := ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj)) ht
        (Nat.mul_pos hV hx) (by simpa using Nat.le_trans (Nat.le_succ _) hM) E' z hzt
      have hsq : M*(V*x)≤(M*V)^2 := by
        rw [pow_two,← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hn
      have hpow := Nat.pow_le_pow_left hsq (2^(T.length-1))
      apply h.trans (le_trans hpow ?_)
      rw [← pow_mul, List.length_cons, Nat.add_sub_cancel]
      rw [show 2*2^(T.length-1) = 2^T.length by
        rw [Nat.mul_comm, ← pow_succ]; congr 1; omega]


/-- An exact unitary balance bounds every component from the sole repeated
odd prime using only the exponent of two. -/
theorem five_size_of_support {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p)
    (hcard : P.card ≤ a) :
    5^e ≤ (2*(a+2))^(2^(a+1)) := by
  classical
  let L := 2^a::5^e::P.toList
  let T := L.mergeSort (fun x y => decide (x≤y))
  have hp : T.Perm L := List.mergeSort_perm _ _
  have hsort : T.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have hpos : ∀ x ∈ T, 0<x := by
    intro x hx
    have hx' := hp.mem_iff.mp hx
    simp only [L,List.mem_cons,Finset.mem_toList] at hx'
    rcases hx' with rfl|rfl|h
    · positivity
    · positivity
    · exact (hP x h).1.pos
  have hlen : T.length≤a+2 := by simpa [hp.length_eq,L] using Nat.add_le_add_right hcard 2
  have ET : 1*up T=2*T.prod := by
    rw [one_mul,up,(hp.map _).prod_eq,hp.prod_eq]
    simp only [L,List.map_cons,List.prod_cons,Finset.prod_map_toList,Finset.prod_toList]
    rw [pow_succ (2:ℕ) a] at E
    simpa only [Nat.add_comm 1, Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using E
  have h := component_bound T hpos hsort (by decide) hlen ET (5^e) (hp.mem_iff.mpr (by simp [L]))
  rw [Nat.mul_comm (a+2) 2] at h
  exact h.trans (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The support-cardinality argument is due to jacklarmer, H3.R3. -/
theorem support_card_le {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*∏ p ∈ P, p) :
    P.card ≤ a := by
  have heven : 2 ∣ 1+5^e := by
    have ho : Odd (5^e : ℕ) := (by decide : Odd (5 : ℕ)).pow
    obtain ⟨k, hk⟩ := ho
    omega
  have hprod : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have ho := (hP p hp).1.odd_of_ne_two (hP p hp).2
    obtain ⟨k,hk⟩ := ho
    omega
  have hd : 2^(P.card+1) ∣ 2^(a+1) * (5^e * ∏ p ∈ P, p) := by
    have h := (mul_dvd_mul heven hprod).mul_left (2^a+1)
    rw [← mul_assoc, E, mul_assoc] at h
    simpa only [pow_succ, Nat.mul_comm 2 (2^P.card)] using h
  by_contra h
  have hl := (pow_dvd_pow 2 (by omega : (a+1)+1 ≤ P.card+1)).trans hd
  rw [pow_succ 2 (a+1)] at hl
  have hx := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(a+1)) hl
  rcases Nat.prime_two.dvd_mul.mp hx with hf | hf
  · have := Nat.prime_two.dvd_of_dvd_pow hf
    omega
  · obtain ⟨p, hp, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hf
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2).symm


theorem exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) :
    5^(n.factorization 5) ≤ (2*(padicValNat 2 n+2))^(2^(padicValNat 2 n+1)) := by
  obtain ⟨hP,_,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  exact five_size_of_support hP E (support_card_le hP E)

end OddFiveSize

namespace OddFiveCoprime
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- An odd prime common to an exponent and its power-plus-one divides the latter twice. -/
theorem square_of_common_prime {p x e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : p ∣ e) (hd : p ∣ x^e+1) : p^2 ∣ x^e+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,rfl⟩ := he
  rw [Nat.mul_comm p d,pow_mul] at hd ⊢
  let y := x^d
  change p ∣ y^p+1 at hd
  change p^2 ∣ y^p+1
  have hback : p ∣ y+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa using hf
  have hy : ¬ p ∣ y := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hback)
  have hv := padicValNat.pow_add_pow (p:=p) (hp.odd_of_ne_two hp2) hback hy
    (hp.odd_of_ne_two hp2)
  simp only [one_pow,padicValNat_self] at hv
  have hv1 : 1 ≤ padicValNat p (y+1) := one_le_padicValNat_of_dvd (by omega) hback
  apply (padicValNat_dvd_iff_le (show y^p+1 ≠ 0 by omega)).mpr
  rw [hv]
  omega

/-- No prime divisor of an odd exponent divides the corresponding power of five plus one. -/
theorem coprime_core {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p∈P,(p+1) = 2^(a+1)*5^e*∏ p∈P,p)
    (ho : Odd e) : e.Coprime (5^e+1) := by
  by_contra hn
  obtain ⟨p,hp,hpe,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hp2 : p ≠ 2 := by
    rintro rfl
    have he := Nat.odd_iff.mp ho
    omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    have h0 : 5 ∣ 5^e := dvd_pow_self 5 (Odd.pos ho).ne'
    have h1 : 5 ∣ 1 := (Nat.dvd_add_right h0).mp hd
    norm_num at h1
  have hh := square_of_common_prime hp hp2 hpe hd
  rw [pow_two,add_comm (5^e)] at hh
  exact S_sq hP (hK5 e) E hp hp2 (by simpa using hp5) ((hh.mul_left _).mul_right _)

end OddFiveCoprime

namespace JointOddBlocks
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OddFiveHigher (core16 core16_subset)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem two_budget {a e k : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (hd : 2^k∣∏p∈P,(p+1)) : k≤a := by
  have oddpow : Odd (5^e : ℕ) := (by decide : Odd (5:ℕ)).pow
  have h5odd := Nat.odd_iff.mp oddpow
  have z2 : 2∣1+5^e := by omega
  have total : 2^(k+1)∣2^(a+1)*(5^e*∏p∈P,p) := by
    rw [←mul_assoc,←E]
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using (mul_dvd_mul z2 hd).mul_left (2^a+1)
  by_contra! h
  have q := (pow_dvd_pow 2 (show (a+1)+1≤k+1 by omega)).trans total
  rw [pow_succ 2 (a+1)] at q
  have heq := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(a+1)) q
  rcases Nat.prime_two.dvd_mul.mp heq with hf|hg
  · exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow hf)
  · obtain ⟨p,hp,h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hg
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

theorem extra_core {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (E : OddFiveSupply.balance a e P) (hc : core16 ⊆ P) :
    P.card+22 ≤ a := by
  classical
  apply two_budget hP E
  have hfixed : 2^38 ∣ ∏ p ∈ core16,(p+1) := by decide +kernel
  have hrest : 2^(P \ core16).card ∣ ∏ p ∈ P \ core16,(p+1) := by
    rw [←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have odd := (hP p (Finset.mem_sdiff.mp hp).1).1.odd_of_ne_two (hP p (Finset.mem_sdiff.mp hp).1).2
    obtain ⟨j,hj⟩ := odd
    omega
  have hb := Nat.mul_dvd_mul hrest hfixed
  rw [←pow_add, Finset.prod_sdiff hc] at hb
  have hcount : core16.card = 16 := by decide +kernel
  have le := Finset.card_le_card hc
  have deq := Finset.card_sdiff_of_subset hc
  rwa [show (P \ core16).card+38 = P.card+22 by omega] at hb

private theorem binary_div {d a : ℕ} (hm : a%4=2) (hd : d∣a) (ho : d%2=1) :
    2^(2*d)+1 ∣ 2^a+1 := by
  rw [Nat.add_comm (2^_),Nat.add_comm (2^a)]
  exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd ho hm)

private theorem certifyNoPower {b p k u n : ℕ} (hk : 0<k) (hu : u∣k)
    (period : b^k ≡ 1 [MOD p]) (hn : ¬u∣n)
    (table : ∀ i : Fin k, i.val%u≠0 → (b^i.val+1)%p≠0) : ¬p∣b^n+1 := by
  intro hd
  have eq : b^n ≡ b^(n%k) [MOD p] := by
    calc b^n = b^(n%k)*(b^k)^(n/k) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
         _ ≡ b^(n%k)*1^(n/k) [MOD p] := (Nat.ModEq.refl _).mul (period.pow _)
         _ = _ := by simp
  have bad := (eq.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  apply table ⟨n%k,Nat.mod_lt _ hk⟩ _ bad
  change (n%k)%u ≠ 0
  rw [Nat.mod_mod_of_dvd _ hu]
  exact fun h => hn (Nat.dvd_of_mod_eq_zero h)

private theorem cert4_7 {n:ℕ} (hn : ¬2∣n) : ¬7∣4^n+1 :=
  certifyNoPower (k:=6) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_13 {n:ℕ} (hn : ¬3∣n) : ¬13∣4^n+1 :=
  certifyNoPower (k:=6) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_19 {n:ℕ} (hn : ¬2∣n) : ¬19∣4^n+1 :=
  certifyNoPower (k:=18) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_31 {n:ℕ} (hn : ¬2∣n) : ¬31∣4^n+1 :=
  certifyNoPower (k:=10) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_37 {n:ℕ} (hn : ¬3∣n) : ¬37∣4^n+1 :=
  certifyNoPower (k:=18) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_73 {n:ℕ} (hn : ¬2∣n) : ¬73∣4^n+1 :=
  certifyNoPower (k:=18) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_79 {n:ℕ} (hn : ¬2∣n) : ¬79∣4^n+1 :=
  certifyNoPower (k:=78) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_103 {n:ℕ} (hn : ¬2∣n) : ¬103∣4^n+1 :=
  certifyNoPower (k:=102) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_127 {n:ℕ} (hn : ¬2∣n) : ¬127∣4^n+1 :=
  certifyNoPower (k:=14) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_157 {n:ℕ} (hn : ¬13∣n) : ¬157∣4^n+1 :=
  certifyNoPower (k:=26) (u:=13) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_199 {n:ℕ} (hn : ¬2∣n) : ¬199∣4^n+1 :=
  certifyNoPower (k:=198) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_313 {n:ℕ} (hn : ¬3∣n) : ¬313∣4^n+1 :=
  certifyNoPower (k:=78) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_499 {n:ℕ} (hn : ¬2∣n) : ¬499∣4^n+1 :=
  certifyNoPower (k:=166) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_61 {n:ℕ} (hn : ¬3∣n) : ¬61∣4^n+1 :=
  certifyNoPower (k:=30) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert4_397 {n:ℕ} (hn : ¬11∣n) : ¬397∣4^n+1 :=
  certifyNoPower (k:=22) (u:=11) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_7 {n:ℕ} (hn : ¬3∣n) : ¬7∣5^n+1 :=
  certifyNoPower (k:=6) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_13 {n:ℕ} (hn : ¬2∣n) : ¬13∣5^n+1 :=
  certifyNoPower (k:=4) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_19 {n:ℕ} (hn : ¬2∣n) : ¬19∣5^n+1 :=
  certifyNoPower (k:=18) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_31 {n:ℕ} (hn : ¬2∣n) : ¬31∣5^n+1 :=
  certifyNoPower (k:=6) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_37 {n:ℕ} (hn : ¬2∣n) : ¬37∣5^n+1 :=
  certifyNoPower (k:=36) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_73 {n:ℕ} (hn : ¬2∣n) : ¬73∣5^n+1 :=
  certifyNoPower (k:=72) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_79 {n:ℕ} (hn : ¬2∣n) : ¬79∣5^n+1 :=
  certifyNoPower (k:=78) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_103 {n:ℕ} (hn : ¬3∣n) : ¬103∣5^n+1 :=
  certifyNoPower (k:=102) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_127 {n:ℕ} (hn : ¬3∣n) : ¬127∣5^n+1 :=
  certifyNoPower (k:=42) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_157 {n:ℕ} (hn : ¬2∣n) : ¬157∣5^n+1 :=
  certifyNoPower (k:=156) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_199 {n:ℕ} (hn : ¬2∣n) : ¬199∣5^n+1 :=
  certifyNoPower (k:=66) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_313 {n:ℕ} (hn : ¬2∣n) : ¬313∣5^n+1 :=
  certifyNoPower (k:=8) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_499 {n:ℕ} (hn : ¬2∣n) : ¬499∣5^n+1 :=
  certifyNoPower (k:=498) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_61 {n:ℕ} (hn : ¬3∣n) : ¬61∣5^n+1 :=
  certifyNoPower (k:=30) (u:=3) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)
private theorem cert5_397 {n:ℕ} (hn : ¬2∣n) : ¬397∣5^n+1 :=
  certifyNoPower (k:=396) (u:=2) (by decide) (by decide) (by decide +kernel) hn (by decide +kernel)

set_option maxRecDepth 10000 in
theorem core_bundle {a e:ℕ} {P:Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (ha : 16≤a) (he : 7≤e) (ho : Odd e) :
    (∀p∈core16.erase 3, ¬p∣(5^e+1)*(4^(a/2)+1)) ∧ ¬3∣a ∧ ¬5∣a ∧
      True := by
  classical
  let t := a/2
  obtain ⟨hm,e3⟩ := OddFiveSupply.indices hP E (by omega) ho
  have ha' : a=2*t := by dsimp [t]; omega
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hc := core16_subset hP E ha he ho
  obtain ⟨_,fromA,uniq,used,_,_,_,Kused⟩ := facts hP (hK5 e) E
  have h3 : ¬3∣a := by
    intro hd
    have d := (by decide : 13∣2^(2*3)+1).trans (binary_div hm hd (by decide))
    exact used 13 (by decide) (by decide) (by decide) d 103 (hc (by decide +kernel)) (by decide)
  have h13 : ¬13∣a := by
    intro hd
    have d := (by decide : 157∣2^(2*13)+1).trans (binary_div hm hd (by decide))
    exact used 157 (by decide) (by decide) (by decide) d 313 (hc (by decide +kernel)) (by decide)
  have h11 : ¬11∣a := by
    intro hd
    have d := (by decide : 2113∣2^(2*11)+1).trans (binary_div hm hd (by decide))
    have pm := fromA 2113 (by decide +kernel) (by decide) (by decide) d
    have eq := uniq 7 (by decide) (by decide) (by decide) 13 (hc (by decide +kernel)) 2113 pm (by decide) (by decide)
    omega
  have h5 : ¬5∣a := by
    intro hd
    have d := (by decide : 41∣2^(2*5)+1).trans (binary_div hm hd (by decide))
    have middle := fromA 41 (by decide) (by decide) (by decide) d
    have six : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact Kused 3 (by decide) (by decide) (by decide) ((by decide : 3∣6).trans (by rwa [add_comm] at six)) 41 middle (by decide)
  have t2 := ht.not_two_dvd_nat
  have e2 := ho.not_two_dvd_nat
  have t3 : ¬3∣t := by omega
  have t11 : ¬11∣t := by omega
  have t13 : ¬13∣t := by omega
  have hbin : 2^a = 4^t := by rw [ha',pow_mul]; rfl
  have no25 : ¬25∣4^t+1 := certifyNoPower (k:=10) (u:=5) (by decide) (by decide)
    (by decide +kernel) (by omega) (by decide +kernel)
  let U := core16.erase 3
  have hU : U ⊆ P := (Finset.erase_subset _ _).trans hc
  have hu : U.card = 15 := by decide +kernel
  have keys : core16.erase 3 = ({7,13,19,31,37,73,79,103,127,157,199,313,499,61,397} : Finset ℕ) := by decide +kernel
  have away (p : ℕ) (hp : p∈U) : ¬p∣(5^e+1)*(4^t+1) := by
    have pp := (hP p (hU hp)).1
    change p∈core16.erase 3 at hp
    rw [keys] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    intro hd
    rcases pp.dvd_mul.mp hd with hd | hd
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert5_7 e3 hd
      · exact cert5_13 e2 hd
      · exact cert5_19 e2 hd
      · exact cert5_31 e2 hd
      · exact cert5_37 e2 hd
      · exact cert5_73 e2 hd
      · exact cert5_79 e2 hd
      · exact cert5_103 e3 hd
      · exact cert5_127 e3 hd
      · exact cert5_157 e2 hd
      · exact cert5_199 e2 hd
      · exact cert5_313 e2 hd
      · exact cert5_499 e2 hd
      · exact cert5_61 e3 hd
      · exact cert5_397 e2 hd
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cert4_7 t2 hd
      · exact cert4_13 t3 hd
      · exact cert4_19 t2 hd
      · exact cert4_31 t2 hd
      · exact cert4_37 t3 hd
      · exact cert4_73 t2 hd
      · exact cert4_79 t2 hd
      · exact cert4_103 t2 hd
      · exact cert4_127 t2 hd
      · exact cert4_157 t13 hd
      · exact cert4_199 t2 hd
      · exact cert4_313 t3 hd
      · exact cert4_499 t2 hd
      · exact cert4_61 t3 hd
      · exact cert4_397 t11 hd
  exact ⟨away,h3,h5,True.intro⟩
end JointOddBlocks

/- Exact orders in every nontrivial cyclotomic divisor block of an
odd-exponent unitary-perfect balance. The passage from a prime factor of
a cyclotomic value to exact order uses the same evaluation map as
mathlib's PrimesCongruentOne. -/
namespace JointOddOrders
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3 (FiveDivisor.cyclotomic_plus_one_product)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

noncomputable def block (b d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval (b:ℤ)).natAbs

theorem order_of_block {b d p : ℕ} (hp : p.Prime) (hd : p∣block b d)
    (hchar : ¬p∣2*d) : orderOf (b:ZMod p) = 2*d ∧ 2*d∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hroot : IsRoot (cyclotomic (2*d) (ZMod p)) (Nat.castRingHom (ZMod p) b) := by
    have aux : ((b:ℤ):ZMod p) = ↑(Int.castRingHom (ZMod p) b) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int (2*d) (ZMod p), eval_map, Nat.coe_castRingHom,
      ← Int.cast_natCast, aux, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact_mod_cast hd
  haveI : NeZero ((2*d : ℕ):ZMod p) := NeZero.of_not_dvd (ZMod p) hchar
  have eq : 2*d = orderOf (b:ZMod p) := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
  have pos : 0<2*d := by
    by_contra! h
    have hz : 2*d=0 := by omega
    exact hchar (hz.symm ▸ (dvd_zero p))
  have pn : ¬p∣b := hp.coprime_iff_not_dvd.mp (coprime_of_root_cyclotomic pos hroot).symm
  exact ⟨eq.symm,eq ▸ ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 pn)⟩

private theorem peeled {b u d : ℕ} (hu : Odd u) (hb : 3≤b) (du : d∣u) (dl : 1<d) :
    1<block b d ∧ ((b+1)*block b d) ∣ b^u+1 := by
  let F := block b
  have S := FiveDivisor.cyclotomic_plus_one_product hu b (by omega)
  have h1 : 1∈u.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hu.pos.ne'⟩
  have hd : d∈u.divisors.erase 1 := Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨du,hu.pos.ne'⟩⟩
  have base : F 1 = b+1 := by simp only [F,block,mul_one,cyclotomic_two,eval_add,eval_X,eval_one,←Nat.cast_one (R := ℤ),←Nat.cast_add,Int.natAbs_natCast]
  have hz : F 1*(∏ k∈u.divisors.erase 1,F k)=b^u+1 := by rw [Finset.mul_prod_erase _ F h1]; exact S
  have gt := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega)
  refine ⟨(show 1≤b-1 by omega).trans_lt gt,?_⟩
  rw [←hz,←base]
  exact Nat.mul_dvd_mul_left (F 1) (Finset.dvd_prod_of_mem F hd)

theorem primitive_block {b u d : ℕ} (hu : Odd u) (hb : 3≤b) (du : d∣u) (dl : 1<d)
    (cop : u.Coprime (b^u+1)) (hodd : ¬(2*(b+1))∣b^u+1) :
    ∃p, p.Prime ∧ p∣block b d ∧ p∣b^u+1 ∧ orderOf (b:ZMod p)=2*d ∧ 2*d∣p-1 := by
  obtain ⟨bg,div⟩ := peeled hu hb du dl
  let p := (block b d).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p∣block b d := Nat.minFac_dvd _
  have s := hd.trans ((dvd_mul_left (block b d) (b+1)).trans div)
  have h2 : p≠2 := by
    intro h
    have bad := (Nat.mul_dvd_mul_left (b+1) (h ▸ hd : 2∣block b d)).trans div
    exact hodd (by simpa [mul_comm] using bad)
  have no : ¬p∣2*d := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · have one := Nat.dvd_gcd (h.trans du) s
      rw [cop.gcd_eq_one] at one
      exact hp.not_dvd_one one
  exact ⟨p,hp,hd,s,order_of_block hp hd no⟩

end JointOddOrders

namespace JointOddOrders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem six_base {e : ℕ} (ho : Odd e) : 3∣1+5^e := by
  have hd := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  exact (by decide : 3∣6).trans (by simpa [Nat.add_comm] using hd)

theorem three_predecessor {a e p : ℕ} {P : Finset ℕ}
    (hP : ∀r∈P,r.Prime ∧ r≠2) (E : OddFiveSupply.balance a e P)
    (ho : Odd e) (pp : p.Prime) (p3 : p≠3) (pm : p∈P) : 3∣p-1 := by
  obtain ⟨_,_,_,_,_,_,_,blocked⟩ := facts hP (hK5 e) E
  have hbad := blocked 3 (by decide) (by decide) (by decide) (six_base ho) p pm
  have pos := pp.two_le
  have np : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
  omega

theorem three_coprime {d : ℕ} (hd3 : ¬3∣d) (s : ℕ) (hs : ¬3∣s) : Nat.Coprime 3 (s*d) :=
  Nat.prime_three.coprime_iff_not_dvd.mpr (fun div => (Nat.prime_three.dvd_mul.mp div).elim hs hd3)

theorem all_five_orders {a e d : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance a e P) (ha : 0<a) (ho : Odd e) (du : d∣e) (dl : 1<d) :
    ∃p∈P, p.Prime ∧ p∣5^e+1 ∧ orderOf (5:ZMod p)=2*d ∧ 6*d∣p-1 ∧ 6*d+1≤p := by
  have cop := OddFiveCoprime.coprime_core hP E ho
  have odd : ¬2*(5+1)∣5^e+1 := by
    have hm : 5^e%4=1 := by rw [Nat.pow_mod,show 5%4=1 by decide,one_pow]; decide
    omega
  obtain ⟨p,pp,hb,dv,ord,pred⟩ := primitive_block ho (by decide : 3≤5) du dl cop odd
  have pos := pp.two_le
  have pbig := Nat.le_of_dvd (by omega : 0<p-1) pred
  have p5 : p≠5 := by
    rintro rfl
    have hpow : 5∣5^e := dvd_pow_self 5 ho.pos.ne'
    omega
  obtain ⟨_,_,_,_,_,_,fromK,_⟩ := facts hP (hK5 e) E
  have pm := fromK p pp (by omega) (by simpa using p5) (by simpa only [Nat.add_comm 1] using dv)
  have t3 := three_predecessor hP E ho pp (by omega) pm
  have d3 := (OddFiveSupply.indices hP E ha ho).2
  have hd3 : ¬3∣d := fun h => d3 (h.trans du)
  have all := (three_coprime hd3 2 (by decide)).mul_dvd_of_dvd_of_dvd t3 pred
  have dd : 6*d∣p-1 := by simpa only [←Nat.mul_assoc] using all
  exact ⟨p,pm,pp,dv,ord,dd,by have le := Nat.le_of_dvd (by omega : 0<p-1) dd; omega⟩

end JointOddOrders

/- Exact binary orders for every nontrivial divisor of the odd half-exponent. -/
namespace JointOddOrders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem binary_div {d a : ℕ} (hm : a%4=2) (hd : d∣a) (ho : d%2=1) :
    2^(2*d)+1 ∣ 2^a+1 := by
  rw [Nat.add_comm (2^_),Nat.add_comm (2^a)]
  exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd ho hm)

theorem double_order {p d:ℕ} (ho : orderOf (4:ZMod p)=2*d) : orderOf (2:ZMod p)=4*d := by
  let L := orderOf (2:ZMod p)
  have four : (4:ZMod p)=(2:ZMod p)^2 := by norm_num
  have oe : L / L.gcd 2=2*d := by simpa only [four, orderOf_pow' _ (by decide : 2≠0)] using ho
  change L=4*d
  by_cases ev : 2∣L
  · rw [Nat.gcd_eq_right ev] at oe
    omega
  · have gi : Nat.Coprime L 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    rw [gi.gcd_eq_one,Nat.div_one] at oe
    omega

theorem all_binary_orders {t e d : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance (2*t) e P) (ha : 16≤2*t) (he : 7≤e) (ho : Odd e)
    (ht : Odd t) (du : d∣t) (dl : 1<d) :
    ∃p∈P, p.Prime ∧ p∣4^t+1 ∧ orderOf (2:ZMod p)=4*d ∧ 12*d∣p-1 ∧ 12*d+1≤p := by
  have hw : (2:ℕ)^(2*t)=4^t := by rw [pow_mul]; rfl
  have hm := (OddFiveSupply.indices hP E (by omega) ho).1
  have hc := OddFiveHigher.core16_subset hP E ha he ho
  obtain ⟨_,fromA,_,used,Asq,_,_,Kused⟩ := facts hP (hK5 e) E
  have t3 : ¬3∣t := by
    intro hd
    have h := (by decide : 13∣2^(2*3)+1).trans (binary_div hm (hd.trans (dvd_mul_left t 2)) (by decide))
    exact used 13 (by decide) (by decide) (by decide) h 103 (hc (by decide +kernel)) (by decide)
  have t5 : ¬5∣t := by
    intro hd
    have h := (by decide : 41∣2^(2*5)+1).trans (binary_div hm (hd.trans (dvd_mul_left t 2)) (by decide))
    have middle := fromA 41 (by decide) (by decide) (by decide) h
    have six : 6∣5^e+1 := by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    exact Kused 3 (by decide) (by decide) (by decide) ((by decide : 3∣6).trans (by rwa [add_comm] at six)) 41 middle (by decide)
  have cop : t.Coprime (4^t+1) := by
    by_contra hn
    obtain ⟨p,hp,pt,ps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have p2 : p≠2 := fun hp2 => ht.not_two_dvd_nat (hp2 ▸ pt)
    have p5 : p≠5 := fun hp5 => t5 (hp5 ▸ pt)
    have sq := OddFiveCoprime.square_of_common_prime hp p2 pt ps
    exact Asq p hp p2 (by simpa using p5) (by simpa only [hw,pow_two] using sq)
  have hodd : ¬2*(4+1)∣4^t+1 := by
    have ev : Even (4^t:ℕ) := Even.pow_of_ne_zero (by decide : Even (4:ℕ)) ht.pos.ne'
    obtain ⟨u,hu⟩ := ev
    omega
  obtain ⟨p,pp,_,dv,o4,pred⟩ := primitive_block ht (by decide : 3≤4) du dl cop hodd
  have pos := pp.two_le
  have db := Nat.le_of_dvd (by omega : 0<p-1) pred
  have dd := Nat.odd_iff.mp (ht.of_dvd_nat du)
  have pm := fromA p pp (by omega) (by simpa using (show p≠5 by omega)) (by simpa only [hw] using dv)
  have tpred := three_predecessor hP E ho pp (by omega) pm
  have o2 := double_order o4
  letI : Fact p.Prime := ⟨pp⟩
  have pn : ¬p∣2 := fun h => (show p≠2 by omega) ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
  have op : 4*d∣p-1 := o2 ▸ (ZMod.orderOf_dvd_card_sub_one (a:=(2:ZMod p)) (mt (CharP.cast_eq_zero_iff _ _ _).1 pn))
  have hd3 : ¬3∣d := fun h => t3 (h.trans du)
  have all := (three_coprime hd3 4 (by decide)).mul_dvd_of_dvd_of_dvd tpred op
  have strong : 12*d∣p-1 := by simpa only [←Nat.mul_assoc] using all
  exact ⟨p,pm,pp,dv,o2,strong,by have le := Nat.le_of_dvd (by omega : 0<p-1) strong; omega⟩

end JointOddOrders

/- A second prime of exact binary order at every prime index adds one
entry per distinct prime divisor of the binary half-exponent to the budget. -/
namespace JointOddOrders
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OddFiveHigher (core16 core16_subset)

private theorem multiplicity_count {ι : Type*} [DecidableEq ι] (I K : Finset ι) (U : Finset ℕ)
    (tag : ℕ → ι) (sub : K⊆I)
    (one : ∀i∈I,∃p∈U,tag p=i)
    (two : ∀i∈K,∃p∈U,∃q∈U,p≠q ∧ tag p=i ∧ tag q=i) : I.card+K.card≤U.card := by
  classical
  choose f hf using (fun i : I => one i i.2)
  have extra (i:K) : ∃q, q∈U ∧ tag q=i.val ∧ q≠f ⟨i.val,sub i.2⟩ := by
    obtain ⟨p,hp,q,hq,pq,tp,tq⟩ := two i i.2
    by_cases a : p=f ⟨i.val,sub i.2⟩
    · exact ⟨q,hq,tq,fun b => pq (a.trans b.symm)⟩
    · exact ⟨p,hp,tp,a⟩
  choose g hg using extra
  let j : I ⊕ K → U := Sum.elim (fun i => ⟨f i,(hf i).1⟩) (fun i => ⟨g i,(hg i).1⟩)
  have inj : Function.Injective j := by
    rintro (i|i) (k|k) h
    · have eq : f i=f k := congrArg Subtype.val h
      have same : i.val=k.val := (hf i).2.symm.trans ((congrArg tag eq).trans (hf k).2)
      exact congrArg Sum.inl (Subtype.ext same)
    · have eq : f i=g k := congrArg Subtype.val h
      have same : i.val=k.val := (hf i).2.symm.trans ((congrArg tag eq).trans (hg k).2.1)
      have fi : i=⟨k.val,sub k.2⟩ := Subtype.ext same
      exact ((hg k).2.2 (by rw [←fi]; exact eq.symm)).elim
    · have eq : g i=f k := congrArg Subtype.val h
      have same : i.val=k.val := (hg i).2.1.symm.trans ((congrArg tag eq).trans (hf k).2)
      have fi : k=⟨i.val,sub i.2⟩ := Subtype.ext same.symm
      exact ((hg i).2.2 (by rwa [←fi])).elim
    · have eq : g i=g k := congrArg Subtype.val h
      have same : i.val=k.val := (hg i).2.1.symm.trans ((congrArg tag eq).trans (hg k).2.1)
      exact congrArg Sum.inr (Subtype.ext same)
  simpa using Fintype.card_le_of_injective j inj

theorem count_index_set {t e : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance (2*t) e P) (ha : 16≤2*t) (he : 7≤e) (ho : Odd e) (ht : Odd t)
    (B : Finset ℕ) (Bsub : B⊆t.divisors.erase 1)
    (pairs : ∀d∈B, ∃p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣4^d+1 ∧ r∣4^d+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod r)=4*d) :
    e.divisors.card+t.divisors.card+B.card+36≤2*t := by
  classical
  have hw : (2:ℕ)^(2*t)=4^t := by rw [pow_mul]; rfl
  have hhalf : 2*t / 2=t := by omega
  obtain ⟨away,h3,h5,_⟩ := JointOddBlocks.core_bundle hP E ha he ho
  rw [hhalf] at away
  obtain ⟨_,fromA,_,_,_,_,_,_⟩ := facts hP (hK5 e) E
  let U := P \ core16
  let V := e.divisors.erase 1
  let W := t.divisors.erase 1
  let I := V.disjSum W
  let K := (∅:Finset ℕ).disjSum B
  let tag (p:ℕ) : ℕ ⊕ ℕ := if p∣4^t+1 then .inr (orderOf (2:ZMod p)/4) else .inl (orderOf (5:ZMod p)/2)
  have sub : K ⊆ I := by
    intro i mem
    rcases i with d|d
    · simpa [K] using mem
    · exact Finset.inr_mem_disjSum.mpr (Bsub (Finset.inr_mem_disjSum.mp mem))
  have outside {p:ℕ} (p3 : p≠3) (pm : p∈P) (pd : p∣(5^e+1)*(4^t+1)) : p∈U := by
    exact Finset.mem_sdiff.mpr ⟨pm,fun hc => away p (Finset.mem_erase.mpr ⟨p3,hc⟩) pd⟩
  have one (i) (hi : i∈I) : ∃p∈U,tag p=i := by
    rcases i with d|d
    · have di := Finset.mem_erase.mp (Finset.inl_mem_disjSum.mp hi)
      have dd := Nat.mem_divisors.mp di.2
      have dpos := Nat.pos_of_dvd_of_pos dd.1 ho.pos
      obtain ⟨p,pm,pp,pd,ord,_,large⟩ := all_five_orders hP E (by omega) ho dd.1 (by omega)
      have u := outside (by omega) pm (pd.mul_right (4^t+1))
      have no : ¬p∣4^t+1 := by
        intro pb
        have pb' : p∣2^(2*t)+1 := by rwa [hw]
        have pd' : p∣1+5^e := by rwa [add_comm]
        exact S_sq hP (hK5 e) E pp (by omega) (by simpa using (show p≠5 by omega)) ((mul_dvd_mul pb' pd').mul_right _)
      exact ⟨p,u,by simp [tag,no,ord]⟩
    · have di := Finset.mem_erase.mp (Finset.inr_mem_disjSum.mp hi)
      have dd := Nat.mem_divisors.mp di.2
      have dpos := Nat.pos_of_dvd_of_pos dd.1 ht.pos
      obtain ⟨p,pm,_,pd,ord,_,large⟩ := all_binary_orders hP E ha he ho ht dd.1 (by omega)
      exact ⟨p,outside (by omega) pm (pd.mul_left (5^e+1)),by simp [tag,pd,ord]⟩
  have two (i) (hi : i∈K) : ∃p∈U,∃r∈U,p≠r ∧ tag p=i ∧ tag r=i := by
    rcases i with d|d
    · simpa [K] using hi
    · have di := Finset.inr_mem_disjSum.mp hi
      have dmem := Finset.mem_erase.mp (Bsub di)
      have dt := (Nat.mem_divisors.mp dmem.2).1
      have dpos := Nat.pos_of_dvd_of_pos dt ht.pos
      have db : 2≤d := by omega
      obtain ⟨p,r,pp,rp,sep,pd,rd,op,orr⟩ := pairs d di
      have seed : 4^d+1∣(4^t+1:ℕ) := by
        simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=4) (mod_of_dvd_odd dt (Nat.odd_iff.mp ht))
      have enter {z:ℕ} (zp : z.Prime) (zd : z∣4^t+1) (oz : orderOf (2:ZMod z)=4*d) : z∈U ∧ tag z=.inr d := by
        have z2 : z≠2 := by
          rintro rfl
          have even := (by decide : 2∣4).trans (dvd_pow_self 4 ht.pos.ne')
          omega
        let : Fact z.Prime := ⟨zp⟩
        have nz : ¬z∣2 := fun h => z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp h)
        have level : 4*d∣z-1 := oz ▸ (ZMod.orderOf_dvd_card_sub_one (a:=(2:ZMod z)) (mt (CharP.cast_eq_zero_iff _ _ _).1 nz))
        have zpos := zp.two_le
        have large := Nat.le_of_dvd (by omega : 0<z-1) level
        have mem := fromA z zp z2 (by simpa using (show z≠5 by omega)) (by simpa only [hw] using zd)
        exact ⟨outside (by omega) mem (zd.mul_left (5^e+1)),by simp [tag,zd,oz]⟩
      have ep := enter pp (pd.trans seed) op
      have er := enter rp (rd.trans seed) orr
      exact ⟨p,ep.1,r,er.1,sep,ep.2,er.2⟩
  have cnt := multiplicity_count I K U tag sub one two
  have hc := core16_subset hP E ha he ho
  have ex := JointOddBlocks.extra_core hP E hc
  have core_card : core16.card=16 := by decide +kernel
  have ein : 1∈e.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ho.pos.ne'⟩
  have tin : 1∈t.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ht.pos.ne'⟩
  simp only [I,K,V,W,U,Finset.card_disjSum,Finset.card_empty,zero_add,Finset.card_erase_of_mem ein,
    Finset.card_erase_of_mem tin,Finset.card_sdiff_of_subset hc,core_card] at cnt
  have epos := Finset.card_pos.mpr ⟨1,ein⟩
  have tpos := Finset.card_pos.mpr ⟨1,tin⟩
  have sz := Finset.card_le_card hc
  omega

theorem count_all_pairs {t e : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance (2*t) e P) (ha : 16≤2*t) (he : 7≤e) (ho : Odd e) (ht : Odd t)
    (pairs : ∀d∈t.divisors.erase 1, ∃p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣4^d+1 ∧ r∣4^d+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod r)=4*d) :
    e.divisors.card+2*t.divisors.card+35≤2*t := by
  have h := count_index_set hP E ha he ho ht _ (by rfl) pairs
  have mem : 1∈t.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ht.pos.ne'⟩
  have pos := Finset.card_pos.mpr ⟨1,mem⟩
  rw [Finset.card_erase_of_mem mem] at h
  omega

end JointOddOrders

/- Gaussian norms split every binary divisor block into opposite Aurifeuillean factors. -/
namespace JointGaussian
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3 (FiveDivisor.cyclotomic_plus_one_product)
open JointOddOrders (block)
def piG : GaussianInt := ⟨1,1⟩
def N : GaussianInt →* ℕ := Int.natAbsHom.toMonoidHom.comp Zsqrtd.normMonoidHom
noncomputable def G (z:GaussianInt) (d:ℕ) : ℕ := N ((cyclotomic d GaussianInt).eval z)

theorem prod_G (z:GaussianInt) {d:ℕ} (h : 0<d) : ∏i∈d.divisors,G z i=N (z^d-1) := by
  have prod := congrArg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one h GaussianInt)
  simp only [eval_prod,eval_sub,eval_X,eval_pow,eval_one] at prod
  simpa only [G,map_prod] using congrArg N prod

private theorem pi_square : piG^2=(⟨0,2⟩:GaussianInt) := by decide +kernel
private theorem pi_four : piG^4=(-4:GaussianInt) := by decide +kernel

private theorem N_odd_pair {d:ℕ} (od : Odd d) : N (piG^d-1)*N ((-piG)^d-1)=4^d+1 := by
  have neg := od.neg_pow piG
  obtain ⟨k,h⟩ := od
  have hg : piG^(2*d)=(-4:GaussianInt)^k*(⟨0,2⟩:GaussianInt) := by
    rw [show 2*d=4*k+2 by omega,pow_add,pow_mul,pi_four,pi_square]
  have hh : (piG^d-1)*((-piG)^d-1) = 1-piG^(2*d) := by
    rw [neg,Nat.mul_comm 2 d,pow_mul]; ring
  rw [←map_mul,hh,hg]
  let v : ℤ := (-4)^k
  have vc : (-4:GaussianInt)^k=(v:GaussianInt) := by simp [v]
  rw [vc]
  have eq : 1-(v:GaussianInt)*(⟨0,2⟩:GaussianInt) = (⟨1,-(2*v)⟩ : GaussianInt) := by
    ext <;> simp [Zsqrtd.re_sub,Zsqrtd.im_sub] <;> ring
  rw [eq]
  change (1 * 1 - -1 * (-(2*v)) * (-(2*v))).natAbs=4^d+1
  have sq : v*v=16^k := by dsimp [v]; rw [←mul_pow]; norm_num
  have natv : (1 * 1 - -1 * (-(2*v)) * (-(2*v)) : ℤ) = ((4^d+1 : ℕ):ℤ) := by
    rw [h,pow_add,pow_mul]
    push_cast
    linear_combination 4*sq
  rw [natv,Int.natAbs_natCast]

theorem product_block {d:ℕ} (od:Odd d) : G piG d * G (-piG) d=block 4 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let A (j:ℕ) := G piG j * G (-piG) j
    have pa : (∏j∈d.divisors,A j)=4^d+1 := by
      simp only [A,Finset.prod_mul_distrib,prod_G _ od.pos,N_odd_pair od]
    have pb := FiveDivisor.cyclotomic_plus_one_product od 4 (by decide)
    change (∏j∈d.divisors,block 4 j)=4^d+1 at pb
    have di : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,od.pos.ne'⟩
    have r : (∏j∈d.divisors.erase d, A j)=(∏j∈d.divisors.erase d,block 4 j) := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
      have dv := (Nat.mem_divisors.mp mem).1
      exact ih j (lt_of_le_of_ne (Nat.le_of_dvd od.pos dv) ne) (od.of_dvd_nat dv)
    rw [←Finset.mul_prod_erase _ A di,r] at pa
    rw [←Finset.mul_prod_erase _ (block 4) di] at pb
    apply Nat.eq_of_mul_eq_mul_right (m:=(∏j∈d.divisors.erase d,block 4 j))
    · by_contra! low
      have hz : (∏j∈d.divisors.erase d,block 4 j)=0 := by omega
      rw [hz,mul_zero] at pb
      exact (Nat.succ_ne_zero _) pb.symm
    · exact pa.trans pb.symm

private theorem lift_norm (w : GaussianInt) : ((N w:ℕ):ℤ)=w.norm := GaussianInt.abs_natCast_norm w

private theorem norm_diff (w:GaussianInt) : ((N (-w-1):ℕ):ℤ) - (N (w-1):ℕ)=4*w.re := by
  rw [lift_norm,lift_norm]
  simp only [Zsqrtd.norm_def,Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_neg,Zsqrtd.im_neg,
    Zsqrtd.re_one,Zsqrtd.im_one]
  ring

private theorem abs_re_pi {d:ℕ} (od:Odd d) : (piG^d).re.natAbs=2^(d/2) := by
  let k:=d/4
  let v:ℤ := (-4)^k
  have vc : (-4:GaussianInt)^k=(v:GaussianInt) := by simp [v]
  have odd := Nat.odd_iff.mp od
  have cv : v.natAbs=2^(2*k) := by dsimp [v]; rw [Int.natAbs_pow,pow_mul]; rfl
  by_cases rem : d%4=1
  · have dx : d=4*k+1 := by dsimp [k]; omega
    have dy : d/2=2*k := by dsimp [k]; omega
    rw [dy,dx,pow_add,pow_mul,pi_four,vc,pow_one]
    simpa [piG,Zsqrtd.re_mul] using cv
  · have dx : d=4*k+3 := by dsimp [k]; omega
    have dy : d/2=2*k+1 := by dsimp [k]; omega
    rw [dy,dx,pow_add,pow_mul,pi_four,vc,show piG^3=(⟨-2,2⟩:GaussianInt) by decide +kernel]
    simp [Zsqrtd.re_mul,Int.natAbs_mul,cv,pow_succ]

theorem opposite_coprime {d:ℕ} (od:Odd d) : Nat.Coprime (G piG d) (G (-piG) d) := by
  by_contra hn
  obtain ⟨p,pp,pd,rd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have di : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,od.pos.ne'⟩
  have d1 := (Finset.dvd_prod_of_mem (G piG) di).trans (dvd_of_eq (prod_G _ od.pos))
  have d2 := (Finset.dvd_prod_of_mem (G (-piG)) di).trans (dvd_of_eq (prod_G _ od.pos))
  have p1 := pd.trans d1
  have p2 := rd.trans d2
  have pn : p≠2 := by
    rintro rfl
    have full := p1.mul_right (N ((-piG)^d-1))
    rw [N_odd_pair od] at full
    have power := (by decide : 2∣4).trans (dvd_pow_self 4 od.pos.ne')
    omega
  rw [od.neg_pow] at p2
  have li : (p:ℤ)∣(N (piG^d-1):ℤ) := by exact_mod_cast p1
  have ri : (p:ℤ)∣(N (-(piG^d)-1):ℤ) := by exact_mod_cast p2
  have df := dvd_sub ri li
  rw [norm_diff] at df
  have pw : p∣4*2^(d/2) := by simpa only [Int.natAbs_mul,Int.natAbs_natCast,show (4:ℤ).natAbs=4 by decide,abs_re_pi od] using (Int.natAbs_dvd_natAbs.mpr df)
  have res : p∣2^(2+d/2) := by rwa [pow_add]
  exact pn ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow res))

end JointGaussian

/- A finite-product estimate for cyclotomic values at 1+i and its negative. -/
namespace JointGaussian
open Polynomial
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable abbrev r : ℝ := 5/7

private theorem prod_deficit (S : Finset ℕ) :
    1-(∑i∈S,r^i) ≤ ∏i∈S,(1-r^i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have pos : 0 ≤ r^i := pow_nonneg (by norm_num) _
    have upper : r^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have sums : 0≤ ∑j∈S,r^j := Finset.sum_nonneg (fun j _ => pow_nonneg (by norm_num) _)
    have a:=mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr upper)
    nlinarith [mul_nonneg pos sums]

private theorem tail_sum (S:Finset ℕ) (hS : ∀ i ∈ S, 7 ≤ i) : (∑i∈S,r^i) < 1/2 := by
  let f (i:ℕ):=i-7
  have inj : Set.InjOn f S := by intro a ha b hb eq; have := hS a ha; have := hS b hb; dsimp [f] at eq; omega
  have mult : (∑i∈S,r^i)=r^7 * ∑j∈S.image f,r^j := by
    rw [Finset.sum_image inj,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [←pow_add,show 7+f i=i by dsimp [f]; have := hS i hi; omega]
  have upper := (summable_geometric_of_lt_one (by norm_num : 0≤r) (by norm_num : r<1)).sum_le_tsum (S.image f) (fun i _ => pow_nonneg (by norm_num) _)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at upper
  rw [mult]
  calc
    r^7*(∑j∈S.image f,r^j) ≤ r^7 * (1-r)⁻¹ := mul_le_mul_of_nonneg_left upper (by norm_num)
    _ < 1/2 := by norm_num

private theorem least_prod {d : ℕ} (hd:0<d) (rough : ∀k∈d.divisors.erase 1,7≤k) :
    (1/7:ℝ) ≤ ∏k∈d.divisors,(1-r^k) := by
  have one : 1∈d.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩
  rw [←Finset.mul_prod_erase d.divisors (fun k=>1-r^k) one,pow_one]
  have l := prod_deficit (d.divisors.erase 1)
  have t := tail_sum _ rough
  dsimp [r] at *
  linarith

private theorem local_ratio {z:ℂ} (hN : ‖z‖^2=2) {k:ℕ} (hk:0<k) (j:ℕ) :
    1-r^k ≤ (‖z^k-1‖/‖z‖^k)^(μ j) := by
  let A := ‖z‖^k
  let B := ‖z^k-1‖/A
  have norm_pos := norm_nonneg z
  have nz : 0<‖z‖ := by nlinarith
  have AP : 0<A := pow_pos nz _
  have scale : 1≤ r^k*A := by
    change 1 ≤ r^k * ‖z‖^k
    rw [←mul_pow]
    exact one_le_pow₀ (by dsimp [r]; nlinarith : 1≤r*‖z‖)
  have low : 1-r^k ≤ B := by
    apply (le_div_iff₀ AP).2
    have tr := norm_sub_norm_le (z^k) (1:ℂ)
    simp only [norm_pow,norm_one] at tr
    change A-1≤_ at tr
    nlinarith
  have hi : B ≤ 1+r^k := by
    apply (div_le_iff₀ AP).2
    have tr := norm_sub_le (z^k) (1:ℂ)
    simp only [norm_pow,norm_one] at tr
    change _≤A+1 at tr
    nlinarith
  have rk : 0≤r^k := pow_nonneg (by norm_num) _
  have rk1 : r^k<1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have bp : 0<B := by linarith
  change 1-r^k≤B^(μ j)
  rcases moebius_eq_or j with h|h|h
  · rw [h,zpow_zero]; linarith
  · rw [h,zpow_one]; exact low
  · rw [h,zpow_neg_one]
    rw [←one_div]
    apply (le_div_iff₀ bp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1-r^k by linarith),sq_nonneg (r^k)]

theorem cyclotomic_weight {z:ℂ} {d:ℕ} (hN : ‖z‖^2=2) (hd:0<d) :
    (∏k∈d.divisors,(1-r^k))*‖z‖^d.totient ≤ ‖(cyclotomic d ℂ).eval z‖ := by
  let u (i:ℕ) := ‖(cyclotomic i ℂ).eval z‖ / ‖z‖^i.totient
  let v (i:ℕ) := ‖z^i-1‖ / ‖z‖^i
  have nz := norm_nonneg z
  have hi : 1<‖z‖ := by nlinarith
  have pp (n:ℕ) (hn:0<n) : (∏i∈n.divisors,u i)=v n := by
    have pr := congrArg (Polynomial.eval z) (prod_cyclotomic_eq_X_pow_sub_one hn ℂ)
    simp only [eval_prod,eval_sub,eval_X,eval_pow,eval_one] at pr
    simp only [u,v,Finset.prod_div_distrib,←norm_prod,Finset.prod_pow_eq_pow_sum,Nat.sum_totient,pr]
  have vg (n:ℕ) (hn:0<n) : v n≠0 := by
    apply div_ne_zero _ (pow_ne_zero _ (by linarith))
    apply norm_ne_zero_iff.mpr
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_pow,norm_one] at e
    exact (ne_of_gt (one_lt_pow₀ hi hn.ne')) e
  have ug (n:ℕ) (hn:0<n) : u n≠0 := by
    intro h
    apply vg n hn
    rw [←pp n hn]
    exact Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩) h
  have inv := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero ug vg).mp pp d hd
  rw [Nat.prod_divisorsAntidiagonal' (fun j k => v k ^ μ j)] at inv
  have lc : (∏k∈d.divisors,(1-r^k)) ≤ ∏k∈d.divisors,v k ^ μ (d/k) := by
    apply Finset.prod_le_prod
    · intro i mem
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · intro i mem
      exact local_ratio hN (Nat.pos_of_mem_divisors mem) _
  rw [inv] at lc
  change _ ≤ ‖(cyclotomic d ℂ).eval z‖/‖z‖^d.totient at lc
  exact (le_div_iff₀ (pow_pos (by linarith : 0<‖z‖) d.totient)).mp lc

theorem cyclotomic_size {z:ℂ} {d:ℕ} (hN : ‖z‖^2=2) (hd:0<d)
    (rough : ∀k∈d.divisors.erase 1,7≤k) (phi : 6≤d.totient) :
    1 < ‖(cyclotomic d ℂ).eval z‖ := by
  have bound := cyclotomic_weight hN hd
  have pr := least_prod hd rough
  have hi : 1<‖z‖ := by nlinarith [norm_nonneg z]
  have positive := pow_pos (by linarith : 0<‖z‖) d.totient
  have bound := (mul_le_mul_of_nonneg_right pr positive.le).trans bound
  have pw := pow_le_pow_right₀ (le_of_lt hi) phi
  have sixth : ‖z‖^6=8 := calc
    ‖z‖^6 = (‖z‖^2)^3 := (pow_mul _ 2 3)
    _ = 8 := by rw [hN]; norm_num
  rw [sixth] at pw
  linarith
private theorem odd_tail_sum (S:Finset ℕ) (hS : ∀ i ∈ S, Odd i ∧ 3 ≤ i) : (∑i∈S,r^i) < 3/4 := by
  let f (i:ℕ):=(i-3)/2
  have ident {i} (hi:i∈S) : 3+2*f i=i := by
    have odd:=Nat.odd_iff.mp (hS i hi).1
    have low:=(hS i hi).2
    dsimp [f]
    omega
  have inj : Set.InjOn f S := by intro a ha b hb eq; have := ident ha; have := ident hb; omega
  have mult : (∑i∈S,r^i)=r^3 * ∑j∈S.image f,(r^2)^j := by
    rw [Finset.sum_image inj,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [←pow_mul,←pow_add,ident hi]
  have upper := (summable_geometric_of_lt_one (by norm_num : 0≤r^2) (by norm_num : r^2<1)).sum_le_tsum (S.image f) (fun i _ => pow_nonneg (by norm_num) _)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at upper
  rw [mult]
  calc
    r^3*(∑j∈S.image f,(r^2)^j) ≤ r^3 * (1-r^2)⁻¹ := mul_le_mul_of_nonneg_left (by simpa using upper) (by norm_num)
    _ < 3/4 := by norm_num

private theorem odd_phi {d:ℕ} (od:Odd d) (large:11≤d) : 8≤d.totient := by
  let B:Finset ℕ:={1,2,4,8,d-1,d-2,d-4,d-8}
  have h2:=Nat.coprime_two_right.mpr od
  have h4:d.Coprime 4:=h2.pow_right 2
  have h8:d.Coprime 8:=h2.pow_right 3
  have add (n:ℕ) (h:n≤d) : d.Coprime (d-n) ↔ d.Coprime n := Nat.coprime_self_sub_right h
  have sub : B ⊆ (Finset.range d).filter (fun n=>d.Coprime n) := by
    intro i hi
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply Finset.mem_filter.mpr
    all_goals constructor
    all_goals first | exact Finset.mem_range.mpr (by omega) | exact Nat.coprime_one_right _ | assumption | apply (add _ (by omega)).mpr; first | exact Nat.coprime_one_right _ | assumption
  have dn := Nat.odd_iff.mp od
  have sz : B.card=8 := by
    dsimp only [B]
    repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton];omega)]
    simp
  rw [Nat.totient_eq_card_coprime,←sz]
  exact Finset.card_le_card sub

theorem odd_cyclotomic_size {z:ℂ} {d:ℕ} (hN : ‖z‖^2=2) (od:Odd d) (large:11≤d) :
    1 < ‖(cyclotomic d ℂ).eval z‖ := by
  have core := cyclotomic_weight hN od.pos
  have one:1∈d.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,od.pos.ne'⟩
  rw [←Finset.mul_prod_erase d.divisors (fun k=>1-r^k) one,pow_one] at core
  have l := prod_deficit (d.divisors.erase 1)
  have t := odd_tail_sum (d.divisors.erase 1) (by
    intro i hi
    obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hi
    have dvd:=(Nat.mem_divisors.mp mem).1
    have odd:=od.of_dvd_nat dvd
    have pos:=Nat.pos_of_dvd_of_pos dvd od.pos
    have rem:=Nat.odd_iff.mp odd
    exact ⟨odd,by omega⟩)
  have hi:1<‖z‖ := by nlinarith [norm_nonneg z]
  have pw:=pow_le_pow_right₀ hi.le (odd_phi od large)
  have eig : ‖z‖^8=16 := calc
    ‖z‖^8=(‖z‖^2)^4 := pow_mul _ 2 4
    _=16 := by rw [hN];norm_num
  rw [eig] at pw
  have low : 1/4 ≤ ∏i∈d.divisors.erase 1,(1-r^i) := by linarith
  have mult := mul_le_mul low pw (by norm_num : (0:ℝ)≤16) (by linarith : 0≤∏i∈d.divisors.erase 1,(1-r^i))
  dsimp only [r] at core mult
  nlinarith
end JointGaussian

/- Two exact-order binary primes in each divisor block of the odd-five balance. -/
namespace JointGaussian
open Polynomial
open JointOddOrders (block)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3 (FiveDivisor.cyclotomic_plus_one_product)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem N_eq_sq (w:GaussianInt) : ((N w:ℕ):ℝ)=‖(w:ℂ)‖^2 := by
  have int : ((N w:ℕ):ℤ)=w.norm := GaussianInt.abs_natCast_norm w
  calc
    ((N w:ℕ):ℝ) = ((w.norm:ℤ):ℝ) := by exact_mod_cast int
    _ = Complex.normSq (w:ℂ) := GaussianInt.intCast_real_norm w
    _ = _ := Complex.normSq_eq_norm_sq _

private theorem large_G_of_norm {w:GaussianInt} {d:ℕ}
    (gt:1<‖(cyclotomic d ℂ).eval (w:ℂ)‖) : 1<G w d := by
  have eq := cyclotomic.eval_apply w d GaussianInt.toComplex
  rw [eq] at gt
  have exactN := N_eq_sq ((cyclotomic d GaussianInt).eval w)
  change ((G w d:ℕ):ℝ) = ‖GaussianInt.toComplex ((cyclotomic d GaussianInt).eval w)‖^2 at exactN
  by_contra! le
  have hr : ((G w d:ℕ):ℝ) ≤ 1 := by exact_mod_cast le
  nlinarith

private theorem large_G {w:GaussianInt} (nv:N w=2) {d:ℕ}
    (hd:0<d) (rough : ∀k∈d.divisors.erase 1,7≤k) (phi:6≤d.totient) : 1<G w d := by
  have hn := N_eq_sq w
  rw [nv] at hn
  have gt := cyclotomic_size (show ‖(w:ℂ)‖^2=2 by simpa using hn.symm) hd rough phi
  exact large_G_of_norm gt

private theorem two_of_norms {d:ℕ} (od:Odd d) (gb:1<G piG d) (ge:1<G (-piG) d) :
    ∃p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣block 4 d ∧ r∣block 4 d := by
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (n:=G piG d) (by omega)
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (n:=G (-piG) d) (by omega)
  have cop := opposite_coprime od
  have ne : p≠r := by
    rintro rfl
    have bad := Nat.dvd_gcd pd rd
    rw [cop.gcd_eq_one] at bad
    exact pp.not_dvd_one bad
  rw [←product_block od]
  exact ⟨p,r,pp,rp,ne,pd.mul_right _,rd.mul_left _⟩

theorem two_prime_factors {d:ℕ} (od:Odd d) (dl:1<d) (rough : ∀k∈d.divisors.erase 1,7≤k) :
    ∃p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣block 4 d ∧ r∣block 4 d := by
  let q:=d.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have dq : q∣d := Nat.minFac_dvd _
  have minq := rough q (Finset.mem_erase.mpr ⟨qp.ne_one,Nat.mem_divisors.mpr ⟨dq,od.pos.ne'⟩⟩)
  have phi := Nat.le_of_dvd (Nat.totient_pos.mpr od.pos) (Nat.totient_dvd_of_dvd dq)
  rw [Nat.totient_prime qp] at phi
  have k : 6≤d.totient := by omega
  have gb := large_G (w:=piG) (by decide +kernel) od.pos rough k
  have ge := large_G (w:=-piG) (by decide +kernel) od.pos rough k
  exact two_of_norms od gb ge

private theorem block_1 : block 4 1=5 := by
  simp only [JointOddOrders.block,mul_one,cyclotomic_two,eval_add,eval_X,eval_one]
  decide

private theorem prime_block {q:ℕ} (qp:q.Prime) (qo:Odd q) : block 4 q*5=4^q+1 := by
  have h := FiveDivisor.cyclotomic_plus_one_product qo 4 (by decide)
  change (∏i∈q.divisors,block 4 i)=4^q+1 at h
  rwa [qp.prod_divisors,block_1] at h

private theorem block_3 : block 4 3=13 := by
  have h:=prime_block (q:=3) (by decide) (by decide)
  change block 4 3*5=65 at h
  omega

/-- The two exceptional initial odd indices are 1 and 3, for which the binary
cyclotomic values are 5 and 13. Every later odd index has two distinct primes. -/
theorem two_prime_factors_odd {d:ℕ} (od:Odd d) (large:5≤d) :
    ∃p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣block 4 d ∧ r∣block 4 d := by
  by_cases big : 11≤d
  · have both (w:GaussianInt) (nw:N w=2) : 1<G w d := by
      have h:=N_eq_sq w
      rw [nw] at h
      apply large_G_of_norm
      apply odd_cyclotomic_size (by simpa using h.symm) od big
    exact two_of_norms od (both piG (by decide +kernel)) (both (-piG) (by decide +kernel))
  have odd:=Nat.odd_iff.mp od
  rcases (show d=5 ∨ d=7 ∨ d=9 by omega) with rfl|rfl|rfl
  · have h:=prime_block (q:=5) Nat.prime_five (by decide)
    change block 4 5*5=1025 at h
    rw [show block 4 5=205 by omega]
    exact ⟨5,41,by decide,by decide,by decide,by decide,by decide⟩
  · exact two_prime_factors od (by decide) (by decide +kernel)
  · have h := FiveDivisor.cyclotomic_plus_one_product od 4 (by decide)
    change (∏i∈(9:ℕ).divisors,block 4 i)=4^9+1 at h
    rw [show (9:ℕ).divisors={1,3,9} by decide +kernel] at h
    norm_num [block_1,block_3] at h
    rw [show block 4 9=4033 by omega]
    exact ⟨37,109,by decide,by decide,by decide,by decide,by decide⟩

theorem binary_pair_core {t e : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance (2*t) e P) (ha : 16≤2*t) (he : 7≤e) (ho : Odd e) (ht : Odd t) {d:ℕ} (mem:d∈t.divisors.erase 1) :
    ∃p r : ℕ, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣4^d+1 ∧ r∣4^d+1 ∧
      orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod r)=4*d := by
  obtain ⟨_,no3,no5,_⟩ := JointOddBlocks.core_bundle hP E ha he ho
  obtain ⟨ne,hd⟩ := Finset.mem_erase.mp mem
  have dt := (Nat.mem_divisors.mp hd).1
  have dpos := Nat.pos_of_dvd_of_pos dt ht.pos
  have od:=ht.of_dvd_nat dt
  have rough (k) (hk:k∈d.divisors.erase 1) : 7≤k := by
    obtain ⟨k1,kd⟩:=Finset.mem_erase.mp hk
    have div := (Nat.mem_divisors.mp kd).1.trans dt
    have pos:=Nat.pos_of_dvd_of_pos div ht.pos
    have odd:=Nat.odd_iff.mp (ht.of_dvd_nat div)
    have k3 : k≠3 := fun h => no3 ((h ▸ div : 3∣t).trans (dvd_mul_left t 2))
    have k5 : k≠5 := fun h => no5 ((h ▸ div : 5∣t).trans (dvd_mul_left t 2))
    omega
  obtain ⟨p,r,pp,rp,sep,pd,rd⟩ := two_prime_factors od (by omega) rough
  have prod := FiveDivisor.cyclotomic_plus_one_product od 4 (by decide)
  change (∏i∈d.divisors,block 4 i)=4^d+1 at prod
  have db : block 4 d∣4^d+1 := (Finset.dvd_prod_of_mem (block 4) (Nat.mem_divisors.mpr ⟨dvd_rfl,od.pos.ne'⟩)).trans (dvd_of_eq prod)
  have st : 4^d+1∣(4^t+1:ℕ) := by
    simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=4) (mod_of_dvd_odd dt (Nat.odd_iff.mp ht))
  have hw : (2:ℕ)^(2*t)=4^t := by rw [pow_mul]; rfl
  obtain ⟨_,_,_,_,Asq,_,_,_⟩ := facts hP (hK5 e) E
  have out {z:ℕ} (zp:z.Prime) (zi:z∣block 4 d) : orderOf (2:ZMod z)=4*d := by
    have seed := (zi.trans db).trans st
    have z2 : z≠2 := by
      rintro rfl
      have even := (by decide : 2∣4).trans (dvd_pow_self 4 ht.pos.ne')
      omega
    apply JointOddOrders.double_order
    apply (JointOddOrders.order_of_block zp zi ?_).1
    intro conflict
    rcases zp.dvd_mul.mp conflict with zt|zd
    · exact z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp zt)
    · have zt:=zd.trans dt
      have z5 : z≠5 := fun h => no5 ((h ▸ zt : 5∣t).trans (dvd_mul_left t 2))
      have sq:=OddFiveCoprime.square_of_common_prime zp z2 zt seed
      exact Asq z zp z2 (by simpa using z5) (by simpa only [hw,pow_two] using sq)
  exact ⟨p,r,pp,rp,sep,pd.trans db,rd.trans db,out pp pd,out rp rd⟩

theorem odd_five_bound_core {t e : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : OddFiveSupply.balance (2*t) e P) (ha : 16≤2*t) (he : 7≤e) (ho : Odd e) (ht : Odd t) :
    e.divisors.card+2*t.divisors.card+35≤2*t :=
  JointOddOrders.count_all_pairs hP E ha he ho ht (fun _ mem => binary_pair_core hP E ha he ho ht mem)

theorem odd_five_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 16≤padicValNat 2 n) (he : 7≤n.factorization 5) (ho : Odd (n.factorization 5)) :
    (n.factorization 5).divisors.card+2*((padicValNat 2 n)/2).divisors.card+35≤padicValNat 2 n := by
  obtain ⟨hP,_,E⟩:=setup hn hs
  let t:=(padicValNat 2 n)/2
  have hm:=(OddFiveSupply.indices hP E (by omega) ho).1
  have eqn : padicValNat 2 n=2*t := by dsimp [t]; omega
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have E' : OddFiveSupply.balance (2*t) (n.factorization 5) ((n.primeFactors.erase 2).filter (fun p=>p∉({5}:Finset ℕ))) := by
    rw [←eqn]; exact E
  have out:=odd_five_bound_core hP E' (by omega) he ho ht
  change (n.factorization 5).divisors.card+2*t.divisors.card+35≤padicValNat 2 n
  omega
theorem paired_power_bound {n p q k j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 16≤padicValNat 2 n) (he : 7≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hp:p.Prime) (hq:q.Prime) (dk:p^k∣n.factorization 5) (dj:q^j∣(padicValNat 2 n)/2) :
    k+2*j+38≤padicValNat 2 n := by
  have lim:=odd_five_bound hn hs ha he ho
  have ec:=Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) dk)
  have tc:=Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) dj)
  rw [Nat.divisors_prime_pow hp,Finset.card_map,Finset.card_range] at ec
  rw [Nat.divisors_prime_pow hq,Finset.card_map,Finset.card_range] at tc
  omega

theorem single_power_bound {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 16≤padicValNat 2 n) (he : 7≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hp:p.Prime) (dk:p^k∣n.factorization 5) : k+40≤padicValNat 2 n := by
  obtain ⟨q,hq,qd⟩:=Nat.exists_prime_and_dvd (n:=(padicValNat 2 n)/2) (by omega)
  simpa only [Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd] using paired_power_bound hn hs ha he ho hp hq dk (j:=1) (by simpa using qd)

end JointGaussian

/- The registered exponent sieve and the component-size inequality remove the small metadata bounds. -/
namespace JointGaussian
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 main

private theorem automatic_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (ho : Odd (n.factorization 5)) :
    16≤padicValNat 2 n ∧ 7≤n.factorization 5 := by
  let a:=padicValNat 2 n
  let e:=n.factorization 5
  obtain ⟨hP,_,E⟩:=setup hn hs
  have two : 2≤e := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 5).2 rfl).2.2
  have odd : e%2=1 := Nat.odd_iff.mp ho
  have high : 284≤e := by
    by_contra! low
    exact esieve hP E e (by omega) (by omega) (fun h4 => by omega) (mod_of_dvd_odd (dvd_rfl (a:=e)) odd)
  have gt : 6<a := by
    by_contra! small
    have bound : 5^e≤(2*(a+2))^(2^(a+1)) := OddFiveSize.exponent_bound hn hs
    have p : (2*(a+2))^(2^(a+1)) ≤ (16:ℕ)^128 :=
      (Nat.pow_le_pow_left (by omega : 2*(a+2)≤16) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤7 by omega)))
    exact (by decide +kernel : ¬(5:ℕ)^284 ≤ 16^128) ((Nat.pow_le_pow_right (by decide : 0<5) high).trans (bound.trans p))
  have az : 0<padicValNat 2 n := by change 0<a; omega
  have hm := (OddFiveSupply.indices hP E az ho).1
  change a%4=2 at hm
  have six := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have z3 : 3∣1+5^e := (by decide : 3∣6).trans (by simpa [Nat.add_comm,e] using six)
  obtain ⟨_,source,_,_,_,_,_,used⟩:=facts hP (hK5 _) E
  have no10 : a≠10 := by
    intro eq
    have z : 41∣2^a+1 := by rw [eq]; decide
    exact used 3 Nat.prime_three (by decide) (by decide) z3 41 (source 41 (by decide) (by decide) (by decide) z) (by decide)
  have no14 : a≠14 := by
    intro eq
    have z : 29∣2^a+1 := by rw [eq]; decide
    exact used 3 Nat.prime_three (by decide) (by decide) z3 29 (source 29 (by decide) (by decide) (by decide) z) (by decide)
  change 16≤a ∧ 7≤e
  omega

theorem doubled_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (ho : Odd (n.factorization 5)) :
    (n.factorization 5).divisors.card+2*((padicValNat 2 n)/2).divisors.card+35≤padicValNat 2 n := by
  obtain ⟨ha,he⟩ := automatic_bounds hn hs ho
  exact odd_five_bound hn hs ha he ho
theorem divisor_orders {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (ho : Odd (n.factorization 5)) :
    (∀d, 1<d → d∣n.factorization 5 → ∃p, p.Prime ∧ p∣n ∧ p∣5^(n.factorization 5)+1 ∧
        orderOf (5:ZMod p)=2*d ∧ 6*d∣p-1) ∧
    (∀d, 1<d → d∣(padicValNat 2 n)/2 → ∃p r, p.Prime ∧ r.Prime ∧ p≠r ∧ p∣n ∧ r∣n ∧
        p∣4^d+1 ∧ r∣4^d+1 ∧ orderOf (2:ZMod p)=4*d ∧ orderOf (2:ZMod r)=4*d ∧
        12*d∣p-1 ∧ 12*d∣r-1) := by
  obtain ⟨ha,he⟩ := automatic_bounds hn hs ho
  obtain ⟨hP,_,E⟩ := setup hn hs
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  have supplies {p:ℕ} (pm:p∈P) : p∣n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp pm).1)
  constructor
  · intro d dl de
    obtain ⟨p,pm,pp,dv,ord,modulus,_⟩:=JointOddOrders.all_five_orders hP E (by omega) ho de dl
    exact ⟨p,pp,supplies pm,dv,ord,modulus⟩
  · intro d dl dt
    let t:=(padicValNat 2 n)/2
    have hm:=(OddFiveSupply.indices hP E (by omega) ho).1
    have aeq : padicValNat 2 n=2*t := by dsimp [t]; omega
    have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
    have Eqn : OddFiveSupply.balance (2*t) (n.factorization 5) P := by rwa [←aeq]
    have mem : d∈t.divisors.erase 1 := Finset.mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dt,ht.pos.ne'⟩⟩
    obtain ⟨p,r,pp,rp,sep,pd,rd,op,orr⟩:=binary_pair_core hP Eqn (by omega) he ho ht mem
    obtain ⟨_,no3,_,_⟩:=JointOddBlocks.core_bundle hP Eqn (by omega) he ho
    have d3 : ¬3∣d := fun h => no3 (h.trans (dt.trans (dvd_mul_left t 2)))
    have seed : 4^d+1∣(4^t+1:ℕ) := by
      simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=4) (mod_of_dvd_odd dt (Nat.odd_iff.mp ht))
    obtain ⟨_,fromA,_,_,_,_,_,_⟩:=facts hP (hK5 _) Eqn
    have hw : (2:ℕ)^(2*t)=4^t := by rw [pow_mul]; rfl
    have extract {q:ℕ} (qp:q.Prime) (qd:q∣4^d+1) (ord:orderOf (2:ZMod q)=4*d) : q∣n ∧ 12*d∣q-1 := by
      have dv:=qd.trans seed
      have q2 : q≠2 := by
        rintro rfl
        have ev:=(by decide : 2∣4).trans (dvd_pow_self 4 ht.pos.ne')
        omega
      let : Fact q.Prime := ⟨qp⟩
      have nq : ¬q∣2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
      have z : 4*d∣q-1 := ord ▸ (ZMod.orderOf_dvd_card_sub_one (a:=(2:ZMod q)) (mt (CharP.cast_eq_zero_iff _ _ _).1 nq))
      have pos:=qp.two_le
      have gt:=Nat.le_of_dvd (by omega : 0<q-1) z
      have pm:=fromA q qp q2 (by simpa using (show q≠5 by omega)) (by rwa [hw])
      have three:=JointOddOrders.three_predecessor hP Eqn ho qp (by omega) pm
      have m := (JointOddOrders.three_coprime d3 4 (by decide)).mul_dvd_of_dvd_of_dvd three z
      exact ⟨supplies pm,by simpa only [←Nat.mul_assoc] using m⟩
    have ep:=extract pp pd op
    have er:=extract rp rd orr
    exact ⟨p,r,pp,rp,sep,ep.1,er.1,pd,rd,op,orr,ep.2,er.2⟩

end JointGaussian

#print axioms JointGaussian.two_prime_factors_odd
#print axioms JointGaussian.divisor_orders
#print axioms JointGaussian.doubled_count
