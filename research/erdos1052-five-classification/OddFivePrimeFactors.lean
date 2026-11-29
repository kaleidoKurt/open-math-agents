import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! Prime divisors of a unitary perfect number whose only repeated odd prime is five.

Suppose five is the only repeated odd prime of a unitary perfect number and its
exponent is odd. Then the number is divisible by 2^2038 * 5^601, so it has at
least 1034 decimal digits. A prime divisor exceeds 300000. Two distinct primes
from the binary component are each at least 12229, and a third prime from the
five component is at least 3607. All sieve conditions are derived from the
stated assumptions. The results are collected in namespace OddFiveGlobal.

The unitary balance, simple-prime supply lemmas and earlier exponent sieves
are from Adam M. Carter and the registered reductions. The arithmetical path
estimates build on Graham. The Aurifeuillean factor identity is used in the
submissions of Progren and RGerhardt-Pressmind. Numerical factors used in the
extended sieves come from the Cunningham Project and FactorDB. This work
combines new path estimates, exact small-prime tables and multiplicative-order
arguments. All computational claims in the proof are checked by Lean.
Adam M. Carter's registered odd-exponent sieve supplies the initial 283 cutoff.
The bound for a fixed number of components refines the product argument of
Subbarao and Warren, Canadian Mathematical Bulletin 9 (1966), 147–153.
https://doi.org/10.1080/00150517.1989.12429544
https://github.com/lefttosolve2/open-math-agents/pull/44002
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
-/


/- If five is the sole repeated odd prime and has odd exponent at least five,
the simple primes 103 and 37 occur whenever the two-adic exponent is at least ten.
They uniquely supply 13 and 19, respectively. This excludes the residue class 6
modulo 12 for the two-adic exponent. The proof uses the existing Graham-path
and geometric-tail theorems of adammcarter. The finite weights and leaf
enumerations below are explicitly checked. -/

/- Bounds on the primes supplying 13 and 19 in the odd-exponent case.
Weights use the Graham-path and geometric-tail lemmas of the two upstream reductions. -/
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

/- Classify the possible small suppliers of thirteen. -/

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

/- In a balance with an odd power of five, 103 is the unique prime supplying 13. -/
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

/- Bounds on the primes supplying 13 and 19 in the odd-exponent case.
Weights use the Graham-path and geometric-tail lemmas of the two upstream reductions. -/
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

/- The two forced suppliers give disjoint chains. -/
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

private theorem supplied {a e c : ℕ} {P : Finset ℕ} (E : balance a e P)
    (hc : c.Prime) (hmem : c ∈ P) (h2 : ¬ c ∣ 2^a+1) (h5 : ¬ c ∣ 1+5^e) :
    ∃ r ∈ P, c ∣ r+1 := by
  have d : c ∣ 2^(a+1)*5^e*∏ p ∈ P,p := (Finset.dvd_prod_of_mem id hmem).mul_left _
  rw [← E] at d
  rcases hc.dvd_mul.mp d with s|s
  · exact ((hc.dvd_mul.mp s).elim h2 h5).elim
  · exact (Prime.dvd_finsetProd_iff hc.prime _).mp s

theorem source103 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : balance a e P) (ha : 0<a) (ho : Odd e) (hmem : 103∈P) :
    ∃ r ∈ P, 823≤r ∧ 103∣r+1 := by
  have e3 := (indices hP E ha ho).2
  have a103 : ¬ 103∣2^a+1 := by
    have h := (period (by decide : (2:ℕ)^51 ≡ 1 [MOD 103]) a).add_right 1
    have hx : ∀ i : Fin 51, (2^i.val+1)%103≠0 := by decide +kernel
    exact fun d => hx ⟨a%51,Nat.mod_lt _ (by decide)⟩ (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  have e103 : ¬ 103∣1+5^e := by
    have h := (period (by decide : (5:ℕ)^102 ≡ 1 [MOD 103]) e).add_left 1
    have hx : ∀ i : Fin 102, i.val%3≠0 → (1+5^i.val)%103≠0 := by decide +kernel
    exact fun d => hx ⟨e%102,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
  obtain ⟨r,hr,hd⟩ := supplied E (by decide) hmem a103 e103
  obtain ⟨_,_,_,_,_,_,_,used⟩ := facts hP (hK5 e) E
  have hr3 := used 3 (by decide) (by decide) (by decide) (three_seed ho) r hr
  have ix : ∀ i : Fin 823, i.val.Prime → ¬ 3∣i.val+1 → ¬ 103∣i.val+1 := by decide +kernel
  refine ⟨r,hr,?_,hd⟩
  by_contra! h
  exact ix ⟨r,h⟩ (hP r hr).1 hr3 hd

end OddFiveSupply

/- The Aurifeuillean factorization argument below comes from the five-supplier
reduction by RGerhardt-Pressmind, building on aroth01, DPS0340 and npnelson.
https://github.com/lefttosolve2/open-math-agents/pull/44002 -/
namespace OddFiveFamily
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
lemma odd_index_mod_eight {a : ℕ} (hm : a%4=2)
    (seed : ∀ p, p.Prime → p ∣ 2^a+1 → p%3=2 → p=5) {d : ℕ}
    (hda : d ∣ a) (ho : d%2=1) : d%8=1 ∨ d%8=3 := by
  by_contra hgood
  have h8 : d%8=5 ∨ d%8=7 := by omega
  have hdiv : 2^(2*d)+1 ∣ 2^a+1 := by
    rw [Nat.add_comm (2^_), Nat.add_comm (2^a)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hda ho hm)
  have two3 (i : ℕ) : 2^i%3 = if i%2=0 then 1 else 2 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; split_ifs at ih ⊢ <;> omega
  have two5 (i : ℕ) : 2^i%5 = match i%4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with hi|hi|hi|hi <;>
        simp [hi,Nat.add_mod]
  set k := d/2
  have hdk : d=2*k+1 := by omega
  set L := 2^(2*k+1)+1-2^(k+1)
  set M := 2^(2*k+1)+1+2^(k+1)
  have hle : 2^(k+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLM : L*M=2^(2*d)+1 := by
    dsimp [L,M]
    rw [hdk]
    zify [show 2^(k+1) ≤ 2^(2*k+1)+1 by omega]
    have hsquare : ((2:ℤ)^(k+1))^2=2*(2:ℤ)^(2*k+1) := by
      rw [←pow_mul,←pow_succ']; congr 1; omega
    have hdouble : (2:ℤ)^(2*(2*k+1))=((2:ℤ)^(2*k+1))^2 := by rw [mul_comm,pow_mul]
    linarith [hsquare,hdouble]
  have hm3d : 2^(2*k+1)%3=2 := by rw [two3]; simp
  have hbad (x : ℕ) (hx : x ∣ 2^(2*d)+1) (hx3 : x%3=2) (hx5 : ¬5 ∣ x) : False := by
    obtain ⟨p,hp,hpx,hp3⟩ := exists_prime_mod3 x hx3
    exact hx5 (seed p hp (hpx.trans (hx.trans hdiv)) hp3 ▸ hpx)
  rcases h8 with h8 | h8
  · have h3k : 2^(k+1)%3=2 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=2 := by rw [two5, show (2*k+1)%4=1 by omega]; rfl
    have h5k : 2^(k+1)%5=3 := by rw [two5, show (k+1)%4=3 by omega]; rfl
    apply hbad M (hLM ▸ dvd_mul_left M L) <;> omega
  · have h3k : 2^(k+1)%3=1 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=3 := by rw [two5, show (2*k+1)%4=3 by omega]; rfl
    have h5k : 2^(k+1)%5=1 := by rw [two5, show (k+1)%4=0 by omega]; rfl
    apply hbad L (hLM ▸ dvd_mul_right L M) <;> omega



theorem seed_five {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (ha : 0<a) (ho : Odd e)
    {r : ℕ} (hr : r.Prime) (hd : r∣2^a+1) (hr3 : r%3=2) : r=5 := by
  by_contra h5
  obtain ⟨_,fromA,_,_,_,_,_,used⟩ := facts hP (hK5 e) E
  have d2 : 2∣2^a := dvd_pow_self 2 (by omega)
  have r2 : r≠2 := by rintro rfl; omega
  have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have d3 : 3∣1+5^e := by
    rw [add_comm]
    exact (by decide : 3∣6).trans (by simpa using d6)
  exact used 3 (by decide) (by decide) (by decide) d3 r
    (fromA r hr r2 (by simpa using h5) hd) (by omega)

theorem restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5)) :
    19767657∣n ∧ padicValNat 2 n%4=2 ∧ ¬3∣padicValNat 2 n ∧
    (∀ d, d∣padicValNat 2 n → d%2=1 → d%8=1 ∨ d%8=3) ∧
    ∃ r, r.Prime ∧ r∣n ∧ 823≤r ∧ 103∣r+1 := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  have hpos : 0<padicValNat 2 n := by omega
  obtain ⟨hm,_⟩ := OddFiveSupply.indices hp E hpos ho
  obtain ⟨h103,h37,own13,own19⟩ := OddFiveStructural.distinct_parents hp E ha he ho
  obtain ⟨child,_,_,_,_,_,fixed,_⟩ := facts hp (hK5 _) E
  have h13 := child 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have h7 := child 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := child 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have d3 : 3∣1+5^n.factorization 5 := by
    rw [add_comm]
    exact (by decide : 3∣6).trans (by simpa using d6)
  have h3 := fixed 3 (by decide) (by decide) (by decide) d3
  have hd (p : ℕ) (h : p ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5}:Finset ℕ))) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)).2.1
  have combine (x y : ℕ) (hx : x∣n) (hy : y∣n) (hc : Nat.Coprime x y) : x*y∣n :=
    hc.mul_dvd_of_dvd_of_dvd hx hy
  have d21 := combine 3 7 (hd _ h3) (hd _ h7) (by decide)
  have d273 := combine 21 13 d21 (hd _ h13) (by decide)
  have d5187 := combine 273 19 d273 (hd _ h19) (by decide)
  have d191919 := combine 5187 37 d5187 (hd _ h37) (by decide)
  have dcore := combine 191919 103 d191919 (hd _ h103) (by decide)
  have h12 := (OddFiveStructural.odd_five_divisors hn hs ha he ho).2.2
  obtain ⟨r,hr,large,edge⟩ := OddFiveSupply.source103 hp E hpos ho h103
  refine ⟨dcore,hm,by omega,?_,r,(hp r hr).1,hd _ hr,large,edge⟩
  intro d hda hodd
  exact odd_index_mod_eight hm (fun _ => seed_five hp E hpos ho) hda hodd

end OddFiveFamily

/- The binary exponent sieve for odd e uses the public modular divisors and
primality certificates in adammcarter's two fixed-625 sieves. The generalization
uses the forced suppliers 13, 37 and 103 and the occupied factor 3. -/
namespace OddFiveSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
theorem prime_773339215189 : Nat.Prime 773339215189 := by
  refine lucas_primality 773339215189 (6 : ZMod 773339215189) ?_ (fun q hq hd => ?_)
  · rw [show 773339215189 - 1 = 773339215188 from by norm_num]
    reduce_mod_char
  · have e : 773339215189 - 1 = [2 ^ 2, 3 ^ 1, 443 ^ 1, 9283 ^ 1, 15671 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (773339215189 - 1) / 2 = 386669607594 from by norm_num]
      have h2 : (6 : ZMod 773339215189) ^ 386669607594 = ((773339215188 : ℕ) : ZMod 773339215189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (773339215189 - 1) / 3 = 257779738396 from by norm_num]
      have h2 : (6 : ZMod 773339215189) ^ 257779738396 = ((155290553265 : ℕ) : ZMod 773339215189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (773339215189 - 1) / 443 = 1745686716 from by norm_num]
      have h2 : (6 : ZMod 773339215189) ^ 1745686716 = ((562775564524 : ℕ) : ZMod 773339215189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (773339215189 - 1) / 9283 = 83307036 from by norm_num]
      have h2 : (6 : ZMod 773339215189) ^ 83307036 = ((666589429477 : ℕ) : ZMod 773339215189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (773339215189 - 1) / 15671 = 49348428 from by norm_num]
      have h2 : (6 : ZMod 773339215189) ^ 49348428 = ((614176252995 : ℕ) : ZMod 773339215189) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_35273039401 : Nat.Prime 35273039401 := by
  refine lucas_primality 35273039401 (7 : ZMod 35273039401) ?_ (fun q hq hd => ?_)
  · rw [show 35273039401 - 1 = 35273039400 from by norm_num]
    reduce_mod_char
  · have e : 35273039401 - 1 = [2 ^ 3, 3 ^ 2, 5 ^ 2, 47 ^ 1, 293 ^ 1, 1423 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 2 = 17636519700 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 17636519700 = ((35273039400 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 3 = 11757679800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 11757679800 = ((1938854662 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 5 = 7054607880 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 7054607880 = ((16501366997 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 47 = 750490200 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 750490200 = ((32947296022 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 293 = 120385800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 120385800 = ((30389128695 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 1423 = 24787800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 24787800 = ((23232391361 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) ?_ (fun q hq hd => ?_)
  · rw [show 165768537521 - 1 = 165768537520 from by norm_num]
    reduce_mod_char
  · have e : 165768537521 - 1 = [2 ^ 4, 5 ^ 1, 47 ^ 1, 2887 ^ 1, 15271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2 = 82884268760 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 82884268760 = ((165768537520 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 5 = 33153707504 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 33153707504 = ((68616265392 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 47 = 3526990160 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 3526990160 = ((165734983089 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2887 = 57418960 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 57418960 = ((6910349427 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 15271 = 10855120 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 10855120 = ((78255376458 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_111349165273 : Nat.Prime 111349165273 := by
  refine lucas_primality 111349165273 (5 : ZMod 111349165273) ?_ (fun q hq hd => ?_)
  · rw [show 111349165273 - 1 = 111349165272 from by norm_num]
    reduce_mod_char
  · have e : 111349165273 - 1 = [2 ^ 3, 3 ^ 1, 47 ^ 1, 61 ^ 1, 331 ^ 1, 4889 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 2 = 55674582636 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 55674582636 = ((111349165272 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 3 = 37116388424 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 37116388424 = ((7856549744 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 47 = 2369131176 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 2369131176 = ((38427371436 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 61 = 1825396152 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 1825396152 = ((49501409043 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 331 = 336402312 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 336402312 = ((59967842494 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 4889 = 22775448 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 22775448 = ((99894084218 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_47392381 : Nat.Prime 47392381 := by
  refine lucas_primality 47392381 (6 : ZMod 47392381) ?_ (fun q hq hd => ?_)
  · rw [show 47392381 - 1 = 47392380 from by norm_num]
    reduce_mod_char
  · have e : 47392381 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 1, 7 ^ 1, 29 ^ 1, 1297 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 2 = 23696190 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 23696190 = ((47392380 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 3 = 15797460 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 15797460 = ((38384718 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 5 = 9478476 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 9478476 = ((2097136 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 7 = 6770340 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 6770340 = ((33554176 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 29 = 1634220 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 1634220 = ((5715218 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 1297 = 36540 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 36540 = ((20910961 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  refine lucas_primality 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ?_ (fun q hq hd => ?_)
  · rw [show 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1 = 3108270227561166513471139050917630250627849827446163307471742778796333223910258298060 from by norm_num]
    reduce_mod_char
  · have e : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1 = [2 ^ 2, 3 ^ 3, 5 ^ 1, 11 ^ 1, 29 ^ 1, 31 ^ 1, 41 ^ 1, 43 ^ 1, 71 ^ 1, 113 ^ 1, 127 ^ 1, 281 ^ 1, 283 ^ 1, 86171 ^ 1, 122921 ^ 1, 1681003 ^ 1, 7416361 ^ 1, 47392381 ^ 1, 35273039401 ^ 1, 111349165273 ^ 1, 165768537521 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 2 = 1554135113780583256735569525458815125313924913723081653735871389398166611955129149030 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1554135113780583256735569525458815125313924913723081653735871389398166611955129149030 = ((3108270227561166513471139050917630250627849827446163307471742778796333223910258298060 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 3 = 1036090075853722171157046350305876750209283275815387769157247592932111074636752766020 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1036090075853722171157046350305876750209283275815387769157247592932111074636752766020 = ((1624295524397438571025077178355624354533850035686145030260033517028515186367929177728 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 5 = 621654045512233302694227810183526050125569965489232661494348555759266644782051659612 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 621654045512233302694227810183526050125569965489232661494348555759266644782051659612 = ((355263815384500737043037120554460572994367294553603465379477927536216340780870184812 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 11 = 282570020687378773951921731901602750057077257040560300679249343526939383991841663460 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 282570020687378773951921731901602750057077257040560300679249343526939383991841663460 = ((1455976479777143154163911357064331242899381228710736320554868536687744121017727286987 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 29 = 107181731984867810809349622445435525883718959567109079567991130303321835307250286140 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 107181731984867810809349622445435525883718959567109079567991130303321835307250286140 = ((2355454157590972419038028462352658561968470222414610509029671607537255439999609695368 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 31 = 100266781534231177853907711319923556471866123466005267982959444477301071739040590260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 100266781534231177853907711319923556471866123466005267982959444477301071739040590260 = ((1942485816217599674589917280191030882738231027933524555643834203715927992881869450268 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 41 = 75811468964906500328564367095551957332386581157223495304188848263325200583177031660 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 75811468964906500328564367095551957332386581157223495304188848263325200583177031660 = ((3091022279103325077104154889648416831819434584881391632912097775929543921764439612463 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 43 = 72285354129329453801654396532968145363438368080143332731900994855728679625819960420 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 72285354129329453801654396532968145363438368080143332731900994855728679625819960420 = ((2821905211872529760147298395190241162770353924882902457839261308979883033757501183720 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 71 = 43778453909312204415086465505882116206026053907692440950306236321075115829721947860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 43778453909312204415086465505882116206026053907692440950306236321075115829721947860 = ((1961946002776350008396003929748440405313659656919421332373818355980752928036519693909 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 113 = 27506816173107668260806540273607347350688936526072241659041971493772860388586356620 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 27506816173107668260806540273607347350688936526072241659041971493772860388586356620 = ((397849994001403940266928261163794960799257558427878132282697081117358118312770256429 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 127 = 24474568720954067035205819298564017721479132499576089035210573061388450581970537780 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 24474568720954067035205819298564017721479132499576089035210573061388450581970537780 = ((801500478584483985962039620577319066272940101006184229390349080947243096692424504635 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 281 = 11061459884559311435840352494368790927501244937530830275700152237709370903595225260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 11061459884559311435840352494368790927501244937530830275700152237709370903595225260 = ((1953505115993934431062456738288735591580440801587320320521315720671774620371948197758 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 283 = 10983287023184333969862682158719541521653179602283262570571529253697290543852502820 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 10983287023184333969862682158719541521653179602283262570571529253697290543852502820 = ((13803492693581127574869511724554050904902212992580615968803948851101696 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 86171 = 36070954585198808340058013147319054561602509283241035934035148469860315232621860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 36070954585198808340058013147319054561602509283241035934035148469860315232621860 = ((1963940984112146566317692075822464749889420664720590685522316493922513673646660928103 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 122921 = 25286730725922881472418374817302415784348075816550168868393055529944706143866860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 25286730725922881472418374817302415784348075816550168868393055529944706143866860 = ((1499236324644780901446889108923263918629550579091605368920872583940849824244475967198 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 1681003 = 1849056918733141174329337336648197683542414753243250194956072522652448106226020 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1849056918733141174329337336648197683542414753243250194956072522652448106226020 = ((682977388302713690273557954217138355638403291580365626765324313836596246973047284682 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 7416361 = 419109887930369963580675084575525685794940379445682769146720713675660236052460 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 419109887930369963580675084575525685794940379445682769146720713675660236052460 = ((1792288446590269228231932813821105715777270557345179609756424360735486063603454752258 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_47392381).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 47392381 = 65585863423092553916443637869083434542523825241997512373808414031705501859260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 65585863423092553916443637869083434542523825241997512373808414031705501859260 = ((1701846883194901050544194396792679985062858396969335498234263051459623769585001898752 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_35273039401).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 35273039401 = 88120283376346814901774306299667953885714251025400693325178608948316334060 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 88120283376346814901774306299667953885714251025400693325178608948316334060 = ((2820640605379935365240639091781822494861035778042851928411456526971282570059960614724 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_111349165273).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 111349165273 = 27914625313449578206530818623873082176327935582710807875314486901051106220 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 27914625313449578206530818623873082176327935582710807875314486901051106220 = ((3034600809441094655453898181227006986447462106752176441768678731510720644796545097050 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_165768537521).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 165768537521 = 18750664474960470466218411145281676968266276772289020739256225526342430860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 18750664474960470466218411145281676968266276772289020739256225526342430860 = ((1110787607507755195258444811761485688573916043954421340154106035510245438456205088607 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private def witnesses : List (ℕ × ℕ) := [(17,137),(41,10169),(43,173),(59,1181),(67,269),(73,293),(97,389),(107,857),(131,269665073),(139,557),(163,653),(179,31815461),(193,773),(211,95110361),(241,15594629),(251,5021),(307,1229),(313,42569),(331,589181),(337,5393),(347,2777),(353,541028249071570661),(401,3209),(409,1637),(419,53633),(433,1733),(449,3593),(457,6196333979234679466021864314534473),(467,20302309294704931122598601105674308468575275657217112120355141633083494145900946314170113733),(491,3929),(499,1997),(521,16673),(523,8369),(547,67887077),(563,51797),(571,94600997),(577,2309),(587,2434616217281),(593,23360190343863455255753897),(617,86381),(619,284741),(641,62248793),(643,5926025872693688636842717229),(659,5273),(673,2693),(691,77323353608284863403150817040930314294291149972109317262405018115863298721488023177),(739,2957),(761,1567661),(769,1508116661),(787,14121929),(809,6473),(811,5336381),(857,51158163991710264101),(859,18970157),(881,292493),(883,9642835106981),(907,267301538121080056247956934369),(929,7433),(937,802073),(947,189401),(953,2809306768001),(971,19421)]

private theorem witnesses_valid : witnesses.all (fun (d,x) =>
    decide (x%3=2 ∧ ¬5∣x ∧ x∣2^(2*d)+1)) = true := by decide +kernel

private def hard : Finset ℕ := {3,11,19,83,89,113,137,227,233,257,281,283,379,443,569,601,827,1009}
private def exceptional : Finset ℕ := {2,683,977}
set_option maxRecDepth 10000 in
private theorem catalog : ∀ i : Fin 1014, i.val.Prime → (i.val%8=1 ∨ i.val%8=3) →
    i.val∈exceptional ∨ (witnesses.any (fun u => u.1==i.val))=true ∨ i.val∈hard := by
  decide +kernel

theorem odd_exponent_sieve {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hq : q.Prime) (hd : q∣padicValNat 2 n) (hle : q≤1013) :
    q∈({2,683,977} : Finset ℕ) := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  obtain ⟨_,hm,h3a,hindex,_⟩ := OddFiveFamily.restrictions hn hs ha he ho
  by_contra hnot
  have hq2 : q≠2 := by rintro rfl; exact hnot (by decide)
  have hodd := hq.eq_two_or_odd.resolve_left hq2
  have hi : 2^(2*q)+1 ∣ 2^padicValNat 2 n+1 := by
    rw [Nat.add_comm (2^_),Nat.add_comm (2^_)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd hodd hm)
  have tabs := catalog ⟨q,by omega⟩ hq (hindex q hd hodd)
  change q∈exceptional ∨ (witnesses.any (fun u => u.1==q))=true ∨ q∈hard at tabs
  rcases tabs with hx | hx | hx
  · exact hnot hx
  · obtain ⟨u,hu,eq⟩ := List.any_eq_true.mp hx
    have hv := decide_eq_true_eq.mp (List.all_eq_true.mp witnesses_valid u hu)
    rw [beq_iff_eq] at eq
    rw [eq] at hv
    obtain ⟨p,hp',divp,hp3⟩ := exists_prime_mod3 u.2 hv.1
    exact hv.2.1 (OddFiveFamily.seed_five hp E (by omega) ho hp' (divp.trans (hv.2.2.trans hi)) hp3 ▸ divp)
  obtain ⟨child,root,unique,disjoint,_,square,_,used⟩ := facts hp (hK5 _) E
  obtain ⟨h103,h37,_,_⟩ := OddFiveStructural.distinct_parents hp E ha he ho
  have h13 := child 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have d3 : 3∣1+5^n.factorization 5 := by
    rw [add_comm]
    exact (by decide : 3∣6).trans (by simpa using d6)
  simp only [hard, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h3a hd
  · have h2113 := root 2113 (by norm_num) (by decide) (by decide) ((by decide +kernel : 2113∣2^(2*11)+1).trans hi)
    exact (by decide : 2113≠13) (unique 7 (by norm_num) (by decide) (by decide) 2113 h2113 13 h13 (by decide) (by decide))
  · have h457 := root 457 (by norm_num) (by decide) (by decide) ((by decide +kernel : 457∣2^(2*19)+1).trans hi)
    exact disjoint 229 (by norm_num) (by decide) (by decide) ((by decide +kernel : 229∣2^(2*19)+1).trans hi) 457 h457 (by decide)
  · have h13063537 := root 13063537 (by norm_num) (by decide) (by decide) ((by decide +kernel : 13063537∣2^(2*83)+1).trans hi)
    have h6531769 := child 6531769 (by norm_num) (by decide) (by decide) 13063537 h13063537 (by decide)
    exact (by decide : 6531769≠13) (unique 7 (by norm_num) (by decide) (by decide) 6531769 h6531769 13 h13 (by decide) (by decide))
  · have h1069 := root 1069 (by norm_num) (by decide) (by decide) ((by decide +kernel : 1069∣2^(2*89)+1).trans hi)
    have h107 := child 107 (by norm_num) (by decide) (by decide) 1069 h1069 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 107 h107 (by decide)
  · have h58309 := root 58309 (by norm_num) (by decide) (by decide) ((by decide +kernel : 58309∣2^(2*113)+1).trans hi)
    exact square 7 (by norm_num) (by decide) (by decide) 58309 h58309 (by decide)
  · have h189061 := root 189061 (by norm_num) (by decide) (by decide) ((by decide +kernel : 189061∣2^(2*137)+1).trans hi)
    have h94531 := child 94531 (by norm_num) (by decide) (by decide) 189061 h189061 (by decide)
    have h23633 := child 23633 (by norm_num) (by decide) (by decide) 94531 h94531 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 23633 h23633 (by decide)
  · have h5449 := root 5449 (by norm_num) (by decide) (by decide) ((by decide +kernel : 5449∣2^(2*227)+1).trans hi)
    have h109 := child 109 (by norm_num) (by decide) (by decide) 5449 h5449 (by decide)
    have h11 := child 11 (by norm_num) (by decide) (by decide) 109 h109 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 11 h11 (by decide)
  · have h30757 := root 30757 (by norm_num) (by decide) (by decide) ((by decide +kernel : 30757∣2^(2*233)+1).trans hi)
    exact (by decide : 30757≠13) (unique 7 (by norm_num) (by decide) (by decide) 30757 h30757 13 h13 (by decide) (by decide))
  · have h28564009 := root 28564009 (by norm_num) (by decide) (by decide) ((by decide +kernel : 28564009∣2^(2*257)+1).trans hi)
    have h71 := child 71 (by norm_num) (by decide) (by decide) 28564009 h28564009 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 71 h71 (by decide)
  · have h3373 := root 3373 (by norm_num) (by decide) (by decide) ((by decide +kernel : 3373∣2^(2*281)+1).trans hi)
    exact (by decide : 3373≠13) (unique 7 (by norm_num) (by decide) (by decide) 3373 h3373 13 h13 (by decide) (by decide))
  · have h3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := root 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (by decide) ((by decide +kernel : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061∣2^(2*283)+1).trans hi)
    have h449 := child 449 (by norm_num) (by decide) (by decide) 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 h3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 449 h449 (by decide)
  · have h4549 := root 4549 (by norm_num) (by decide) (by decide) ((by decide +kernel : 4549∣2^(2*379)+1).trans hi)
    exact (by decide : 4549≠13) (unique 7 (by norm_num) (by decide) (by decide) 4549 h4549 13 h13 (by decide) (by decide))
  · have h773339215189 := root 773339215189 prime_773339215189 (by decide) (by decide) ((by decide +kernel : 773339215189∣2^(2*443)+1).trans hi)
    exact square 37 (by norm_num) (by decide) (by decide) 773339215189 h773339215189 (by decide)
  · have h170701 := root 170701 (by norm_num) (by decide) (by decide) ((by decide +kernel : 170701∣2^(2*569)+1).trans hi)
    exact (by decide : 170701≠13) (unique 7 (by norm_num) (by decide) (by decide) 170701 h170701 13 h13 (by decide) (by decide))
  · have h7213 := root 7213 (by norm_num) (by decide) (by decide) ((by decide +kernel : 7213∣2^(2*601)+1).trans hi)
    have h3607 := child 3607 (by norm_num) (by decide) (by decide) 7213 h7213 (by decide)
    have h11 := child 11 (by norm_num) (by decide) (by decide) 3607 h3607 (by decide)
    exact used 3 (by decide) (by decide) (by decide) d3 11 h11 (by decide)
  · have h148861 := root 148861 (by norm_num) (by decide) (by decide) ((by decide +kernel : 148861∣2^(2*827)+1).trans hi)
    exact square 7 (by norm_num) (by decide) (by decide) 148861 h148861 (by decide)
  · have h12109 := root 12109 (by norm_num) (by decide) (by decide) ((by decide +kernel : 12109∣2^(2*1009)+1).trans hi)
    exact (by decide : 12109≠13) (unique 7 (by norm_num) (by decide) (by decide) 12109 h12109 13 h13 (by decide) (by decide))
end OddFiveSieve

/- Complete the odd-exponent binary-index sieve. The last two numerical
divisors come from Cunningham Project Table 2LM and the corresponding FactorDB
entries. Only ordinary integer divisibility is used.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
https://factordb.com/index.php?id=1000000000012151390
https://factordb.com/index.php?id=1000000000012151978 -/
namespace OddFiveFinalSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem large_factor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hq : q.Prime) (hd : q∣padicValNat 2 n) (h2 : q≠2) : 1019≤q := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  have hm := (OddFiveSupply.indices hp E (by omega) ho).1
  have qodd := hq.eq_two_or_odd.resolve_left h2
  have hi : 2^(2*q)+1∣2^padicValNat 2 n+1 := by
    rw [Nat.add_comm (2^(2*q)),Nat.add_comm (2^padicValNat 2 n)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hd qodd hm)
  have block (c : ℕ) (hc : c∣2^(2*q)+1) (h3 : c%3=2) (h5 : ¬ 5∣c) : False := by
    obtain ⟨r,hr,rc,r3⟩ := exists_prime_mod3 c h3
    exact h5 (OddFiveFamily.seed_five hp E (by omega) ho hr (rc.trans (hc.trans hi)) r3 ▸ rc)
  by_contra! small
  have bound : q≤1013 := by
    by_contra! above
    interval_cases q <;> norm_num at hq
  have member := OddFiveSieve.odd_exponent_sieve hn hs ha he ho hq hd bound
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h|rfl|rfl
  · exact h2 h
  · exact block 4247404264818657138999305956174050798533446150193040233 (by decide +kernel) (by decide) (by decide)
  · exact block 415313933724293297909 (by decide +kernel) (by decide) (by decide)

theorem exponent_at_least_2038 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5)) :
    2038≤padicValNat 2 n := by
  let a := padicValNat 2 n
  have hm : a%4=2 := (OddFiveFamily.restrictions hn hs ha he ho).2.1
  change 10≤a at ha
  change 2038≤a
  let u:=a/2
  have hu : 1<u := by dsimp [u]; omega
  have hd := Nat.minFac_dvd u
  have prime := Nat.minFac_prime (n:=u) (by omega)
  have twice : a=2*u := by dsimp [u]; omega
  have haDiv : u.minFac∣a := hd.trans ⟨2,by omega⟩
  have h2 : u.minFac≠2 := by intro h; rw [h] at hd; omega
  have lb := large_factor hn hs ha he ho prime haDiv h2
  have ub := Nat.le_of_dvd (by omega : 0<u) hd
  omega

end OddFiveFinalSieve

/- Extend adammcarter's odd-exponent sieve, using the ordinary divisors in
the Cunningham Project Table 5+ (https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).
Each proposed integer divisor and each required primality claim is checked below.
The proof uses adammcarter's squarefree balance and uniqueness of each supplier. -/
namespace OddFive600
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a e : ℕ) (P : Finset ℕ) :=
  (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p

private theorem all_simple {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) {r : ℕ} (hr : r∈P) : r%3 ≠ 2 := by
  obtain ⟨_,_,_,_,_,_,_,occupied⟩ := facts hP (hK5 e) E
  have div := ho.nat_add_dvd_pow_add_pow 5 1
  have six : 6 ∣ 1+5^e := by simpa only [one_pow,add_comm 1] using div
  intro hmod
  exact occupied 3 Nat.prime_three (by decide) (by decide) ((by decide : 3∣6).trans six) r hr (by omega)

private theorem ruled {a e d : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : d ∣ e) {v : ℕ} (hv : v∣5^d+1)
    (hodd : v%2=1) (h3 : v%3=2) : False := by
  obtain ⟨p,hp,hpv,hp3⟩ := exists_prime_mod3 v h3
  have seed : p ∣ 1+5^e := by
    apply (hpv.trans hv).trans
    simpa only [Nat.add_comm (5^d)] using one_add_pow_dvd_of_odd_mul (z:=5) (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  have hp2 : p≠2 := by rintro rfl; omega
  have hp5 : p≠5 := by
    rintro rfl
    have h5 : 5∣5^e := dvd_pow_self 5 (Odd.pos ho).ne'
    have h1 := (Nat.dvd_add_left h5).mp seed
    norm_num at h1
  obtain ⟨_,_,_,_,_,_,simple,_⟩ := facts hP (hK5 e) E
  exact all_simple hP E ho (simple p hp hp2 (by simpa using hp5) seed) hp3

private theorem chain {a e d : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : d ∣ e) {r c : ℕ} (hr : r.Prime)
    (hr2 : r≠2) (hr5 : r≠5) (hrd : r∣5^d+1) (hc : c.Prime) (hc2 : c≠2)
    (hc5 : c≠5) (hcd : c∣r+1) (hmod : c%3=2) : False := by
  have seed : r ∣ 1+5^e := by
    apply hrd.trans
    simpa only [Nat.add_comm (5^d)] using one_add_pow_dvd_of_odd_mul (z:=5) (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  obtain ⟨child,_,_,_,_,_,simple,_⟩ := facts hP (hK5 e) E
  have hrP := simple r hr hr2 (by simpa using hr5) seed
  exact all_simple hP E ho (child c hc hc2 (by simpa using hc5) r hrP hcd) hmod

-- Primality certificates.
private theorem pr_10473667 : Nat.Prime 10473667 := by
  refine lucas_primality 10473667 (3 : ZMod 10473667) ?_ (fun q hq hd => ?_)
  · rw [show 10473667-1=10473666 from by norm_num]
    reduce_mod_char
  · have he : 10473667-1 = [2^1,3^1,7^1,17^1,14669^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/2=5236833 from by norm_num]
      have hpow : (3 : ZMod 10473667)^5236833 = ((10473666 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/3=3491222 from by norm_num]
      have hpow : (3 : ZMod 10473667)^3491222 = ((2866684 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/7=1496238 from by norm_num]
      have hpow : (3 : ZMod 10473667)^1496238 = ((125389 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/17=616098 from by norm_num]
      have hpow : (3 : ZMod 10473667)^616098 = ((668238 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/14669=714 from by norm_num]
      have hpow : (3 : ZMod 10473667)^714 = ((2069650 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_1445366047 : Nat.Prime 1445366047 := by
  refine lucas_primality 1445366047 (3 : ZMod 1445366047) ?_ (fun q hq hd => ?_)
  · rw [show 1445366047-1=1445366046 from by norm_num]
    reduce_mod_char
  · have he : 1445366047-1 = [2^1,3^1,23^1,10473667^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/2=722683023 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^722683023 = ((1445366046 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/3=481788682 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^481788682 = ((1072360315 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/23=62842002 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^62842002 = ((601368920 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_10473667).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/10473667=138 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^138 = ((119602438 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_567508524694081 : Nat.Prime 567508524694081 := by
  refine lucas_primality 567508524694081 (7 : ZMod 567508524694081) ?_ (fun q hq hd => ?_)
  · rw [show 567508524694081-1=567508524694080 from by norm_num]
    reduce_mod_char
  · have he : 567508524694081-1 = [2^6,3^1,5^1,409^1,1445366047^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/2=283754262347040 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^283754262347040 = ((567508524694080 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/3=189169508231360 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^189169508231360 = ((234473313740314 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/5=113501704938816 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^113501704938816 = ((17261262629866 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/409=1387551405120 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^1387551405120 = ((359018699241551 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_1445366047).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/1445366047=392640 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^392640 = ((91064406648553 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_53777 : Nat.Prime 53777 := by
  refine lucas_primality 53777 (3 : ZMod 53777) ?_ (fun q hq hd => ?_)
  · rw [show 53777-1=53776 from by norm_num]
    reduce_mod_char
  · have he : 53777-1 = [2^4,3361^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (53777-1)/2=26888 from by norm_num]
      have hpow : (3 : ZMod 53777)^26888 = ((53776 : ℕ) : ZMod 53777) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (53777-1)/3361=16 from by norm_num]
      have hpow : (3 : ZMod 53777)^16 = ((25121 : ℕ) : ZMod 53777) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_321801569 : Nat.Prime 321801569 := by
  refine lucas_primality 321801569 (3 : ZMod 321801569) ?_ (fun q hq hd => ?_)
  · rw [show 321801569-1=321801568 from by norm_num]
    reduce_mod_char
  · have he : 321801569-1 = [2^5,11^1,17^1,53777^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/2=160900784 from by norm_num]
      have hpow : (3 : ZMod 321801569)^160900784 = ((321801568 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/11=29254688 from by norm_num]
      have hpow : (3 : ZMod 321801569)^29254688 = ((178146712 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/17=18929504 from by norm_num]
      have hpow : (3 : ZMod 321801569)^18929504 = ((54765126 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_53777).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/53777=5984 from by norm_num]
      have hpow : (3 : ZMod 321801569)^5984 = ((166720844 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_58199 : Nat.Prime 58199 := by
  refine lucas_primality 58199 (7 : ZMod 58199) ?_ (fun q hq hd => ?_)
  · rw [show 58199-1=58198 from by norm_num]
    reduce_mod_char
  · have he : 58199-1 = [2^1,7^1,4157^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/2=29099 from by norm_num]
      have hpow : (7 : ZMod 58199)^29099 = ((58198 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/7=8314 from by norm_num]
      have hpow : (7 : ZMod 58199)^8314 = ((29890 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/4157=14 from by norm_num]
      have hpow : (7 : ZMod 58199)^14 = ((36966 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_50411 : Nat.Prime 50411 := by
  refine lucas_primality 50411 (2 : ZMod 50411) ?_ (fun q hq hd => ?_)
  · rw [show 50411-1=50410 from by norm_num]
    reduce_mod_char
  · have he : 50411-1 = [2^1,5^1,71^2].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/2=25205 from by norm_num]
      have hpow : (2 : ZMod 50411)^25205 = ((50410 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/5=10082 from by norm_num]
      have hpow : (2 : ZMod 50411)^10082 = ((22379 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/71=710 from by norm_num]
      have hpow : (2 : ZMod 50411)^710 = ((37602 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_11735479157 : Nat.Prime 11735479157 := by
  refine lucas_primality 11735479157 (2 : ZMod 11735479157) ?_ (fun q hq hd => ?_)
  · rw [show 11735479157-1=11735479156 from by norm_num]
    reduce_mod_char
  · have he : 11735479157-1 = [2^2,58199^1,50411^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/2=5867739578 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^5867739578 = ((11735479156 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_58199).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/58199=201644 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^201644 = ((11209668086 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_50411).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/50411=232796 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^232796 = ((8636593788 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_2112386248261 : Nat.Prime 2112386248261 := by
  refine lucas_primality 2112386248261 (2 : ZMod 2112386248261) ?_ (fun q hq hd => ?_)
  · rw [show 2112386248261-1=2112386248260 from by norm_num]
    reduce_mod_char
  · have he : 2112386248261-1 = [2^2,3^2,5^1,11735479157^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/2=1056193124130 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^1056193124130 = ((2112386248260 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/3=704128749420 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^704128749420 = ((549013253071 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/5=422477249652 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^422477249652 = ((901040765824 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_11735479157).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/11735479157=180 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^180 = ((629754708181 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_19858777672439210774563927 : Nat.Prime 19858777672439210774563927 := by
  refine lucas_primality 19858777672439210774563927 (3 : ZMod 19858777672439210774563927) ?_ (fun q hq hd => ?_)
  · rw [show 19858777672439210774563927-1=19858777672439210774563926 from by norm_num]
    reduce_mod_char
  · have he : 19858777672439210774563927-1 = [2^1,3^3,541^1,321801569^1,2112386248261^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/2=9929388836219605387281963 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^9929388836219605387281963 = ((19858777672439210774563926 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/3=6619592557479736924854642 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^6619592557479736924854642 = ((18045234493393039888191421 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/541=36707537287318319361486 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^36707537287318319361486 = ((18592653356675717531179942 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_321801569).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/321801569=61711251856696854 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^61711251856696854 = ((8429724943078583571808626 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_2112386248261).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/2112386248261=9401111036766 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^9401111036766 = ((11973904843418019158431384 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem candidates : ∀ i : Fin 601, 283 < i.val → i.val.Prime → i.val%6=1 →
    i.val ∈ ([307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577] : List ℕ) := by decide +kernel

/-- The first surviving prime factor above the published cutoff is at least 601. -/
theorem bound {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : q∣e) (hq : q.Prime)
    (h283 : 283<q) (hmod : q%6=1) : 601≤q := by
  by_contra! small
  have listed := candidates ⟨q,by omega⟩ h283 hq hmod
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruled hP E ho hd (v:=1229) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=90107330782710173585723984396630473536745919968792358417711960610369521) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=48989) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=99347042703101) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=8942070323) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=73219364069) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=37850067509) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=37372787) (by decide +kernel) (by decide) (by decide)
  · exact chain hP E ho hd pr_567508524694081 (by decide) (by decide) (by decide +kernel) (c:=41) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=205114040909) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=137082542813711740361) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=662755721911092119744737643749343823193619423487281) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=117220108378126490381762151218816684092066444528511689043053528260965023351980155831635995424109) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=64249516403) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=661750709145526762982572000157367120136361) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=1783427) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=2438031578522051897525216049164414381) (by decide +kernel) (by decide) (by decide)
  · exact chain hP E ho hd pr_19858777672439210774563927 (by decide) (by decide) (by decide +kernel) (c:=83) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=4544685586647174925709) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=673781) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=420694163) (by decide +kernel) (by decide) (by decide)

end OddFive600

/- Coprimality of the odd exponent and every positive cyclotomic summand.
The square-divisor obstruction is adammcarter's ancestor lemma `S_sq`.
The divisor congruence modulo six and the initial sieve were already proved by
adammcarter in the H3.R1 reduction. -/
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

theorem all_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5))
    {d : ℕ} (hd : d ∣ n.factorization 5) : (n.factorization 5).Coprime (5^d+1) := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  apply (coprime_core hP E ho).of_dvd_right
  simpa only [Nat.add_comm 1] using
    one_add_pow_dvd_of_odd_mul (z:=5) (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))

end OddFiveCoprime

/- Consequences for the exponent of the only repeated odd prime. -/
namespace OddFiveResult
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Replace the 283 cutoff in either child of the registered odd-exponent branch by 600. -/
theorem large_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5) {d : ℕ}
    (hd : d ∣ n.factorization 5) (hne : 1<d) : 601 ≤ d := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  let q:=d.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqe := hqd.trans hd
  have hqmod := cong _ hqe
  have hq2 := hq.two_le
  have h283 : 283<q := by
    by_contra! small
    exact sieve q (by omega) small hqe
  exact (OddFive600.bound hp E ho hqe hq h283 hqmod).trans (Nat.le_of_dvd (by omega) hqd)

/-- The parity factor is the complete gcd, including for even exponents. -/
theorem gcd_parity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    (n.factorization 5).gcd (5^(n.factorization 5)+1) = (n.factorization 5).gcd 2 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  let e:=n.factorization 5
  change Nat.gcd e (5^e+1) = Nat.gcd e 2
  have hmod : 5^e%4=1 := by
    have h : 5^e ≡ 1 [MOD 4] := by simpa using (show 5 ≡ 1 [MOD 4] from by decide).pow e
    exact h
  have hh : e.Coprime ((5^e+1)/2) := by
    by_contra notcop
    obtain ⟨p,hp,he,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp notcop
    have h2 : p≠2 := by rintro rfl; omega
    have hund : p∣5^e+1 := hd.trans (Nat.div_dvd_of_dvd (by omega : 2∣5^e+1))
    have h5 : p≠5 := by
      rintro rfl
      by_cases ez : e=0
      · simp [ez] at hund
      have hpow := dvd_pow_self 5 ez
      have hbad := (Nat.dvd_add_right hpow).mp hund
      norm_num at hbad
    have square := OddFiveCoprime.square_of_common_prime hp h2 he hund
    rw [pow_two,add_comm (5^e)] at square
    exact S_sq hP (hK5 e) E hp h2 (by simpa using h5) ((square.mul_left _).mul_right _)
  calc
    Nat.gcd e (5^e+1) = Nat.gcd e (2*((5^e+1)/2)) := congrArg (Nat.gcd e) (by omega)
    _ = Nat.gcd e 2 := Nat.Coprime.gcd_mul_right_cancel_right 2 hh.symm

end OddFiveResult

/- A prime in an odd-index seed has an index prime in its predecessor,
unless it already divides the first seed. For base four, the predecessor
also has a factor four. The latter uses adammcarter's square-root criterion. -/
namespace ComponentOrder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)

theorem index_prime {b u p : ℕ} (hu : Odd u) (hp : p.Prime)
    (hp2 : p≠2) (hd : p∣b^u+1) (hf : ¬p∣b+1) :
    ∃q:ℕ,q.Prime ∧ q≠2 ∧ q∣u ∧ q∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have pos : 0<u := by obtain ⟨j,h⟩ := hu; omega
  have hm := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hm
  have power : (b : ZMod p)^u = -1 := eq_neg_of_add_eq_zero_left hm
  have nz : (b:ZMod p)≠0 := by
    intro z
    rw [z,zero_pow (by omega : u≠0)] at power
    simpa using power
  have h2 : (2:ZMod p)≠0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  let m := orderOf ((b:ZMod p)^2)
  have powu : ((b:ZMod p)^2)^u=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,power]; norm_num
  have md : m∣u := orderOf_dvd_of_pow_eq_one powu
  have nontriv : m≠1 := by
    intro h
    have sq : (b:ZMod p)^2=1 := orderOf_eq_one_iff.mp h
    have fac : ((b:ZMod p)-1)*(b+1)=0 := by linear_combination sq
    rcases mul_eq_zero.mp fac with one|neg
    · have one' := sub_eq_zero.mp one
      rw [one',one_pow] at power
      apply h2
      linear_combination power
    · apply hf
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      exact neg
  have qprime := Nat.minFac_prime nontriv
  have qd := Nat.minFac_dvd m
  have qodd : m.minFac≠2 := by
    have t:=qd.trans md
    have odd := Nat.odd_iff.mp hu
    rintro h
    rw [h] at t
    omega
  exact ⟨m.minFac,qprime,qodd,qd.trans md,qd.trans (ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 nz))⟩

theorem binary_index {a p : ℕ} (hm : a%4=2) (hp : p.Prime) (hd : p∣2^a+1) :
    p=5 ∨ ∃q:ℕ,q.Prime ∧ q≠2 ∧ q∣a ∧ 4*q∣p-1 := by
  by_cases h5 : p=5
  · exact Or.inl h5
  right
  let u:=a/2
  have da : a=2*u := by dsimp [u]; omega
  have odd : Odd u := by apply Nat.odd_iff.mpr; dsimp [u]; omega
  have dp2 : 2∣2^a := dvd_pow_self 2 (by omega)
  have hp2 : p≠2 := by rintro rfl; omega
  have hf : ¬ p∣4+1 := by
    intro h
    exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)
  have ed : p∣4^u+1 := by
    have eq : (2:ℕ)^a = 4^u := by
      calc
        (2:ℕ)^a = (2^2)^u := by rw [←pow_mul,←da]
        _ = 4^u := rfl
    rwa [←eq]
  obtain ⟨q,hq,hq2,qu,qp⟩ := index_prime odd hp hp2 ed hf
  have pm := mod_four_of_dvd_one_add_pow_even hp hp2 (show Even a from ⟨u,by omega⟩)
    (by simpa only [Nat.add_comm 1] using hd)
  have oddq := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2)
  have cop : Nat.Coprime (2^2) q := (Nat.coprime_two_left.mpr oddq).pow_left 2
  exact ⟨q,hq,hq2,qu.trans ⟨2,by omega⟩,cop.mul_dvd_of_dvd_of_dvd (by omega) qp⟩

end ComponentOrder

/- Size and order of a prime divisor of the two prime-power components in
the sole-repeated-five family. The two lower bounds use the independent
exponent sieves and the unique occurrence of 3 in the unitary balance. -/
namespace OddSeedBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem three_in_five {e : ℕ} (ho : Odd e) : 3 ∣ 1 + 5^e := by
  rw [Nat.add_comm 1]
  exact (by decide : 3∣6).trans (by simpa using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1))

private theorem pred_three {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3)
    (hplus : ¬ 3 ∣ p+1) : 3 ∣ p-1 := by
  have hn : ¬ 3 ∣ p := fun d => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have := hp.two_le
  omega

theorem binary_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (hp : p.Prime) (hd : p∣2^(padicValNat 2 n)+1) (h5 : p≠5) :
    ∃q : ℕ, q.Prime ∧ q∣padicValNat 2 n ∧ 1019≤q ∧ 12*q∣p-1 ∧ 12229≤p := by
  have hm := (OddFiveFamily.restrictions hn hs ha he ho).2.1
  obtain ⟨q,hq,hq2,qa,qp⟩ := (ComponentOrder.binary_index hm hp hd).resolve_left h5
  have low := OddFiveFinalSieve.large_factor hn hs ha he ho hq qa hq2
  have pos := hp.two_le
  have pl := Nat.le_of_dvd (show 0 < p-1 by omega) qp
  obtain ⟨hpP,_,E⟩ := setup hn hs
  obtain ⟨_,fromA,_,_,_,_,_,used⟩ := facts hpP (hK5 (n.factorization 5)) E
  have pm := fromA p hp (by omega) (by simpa using h5) hd
  have three := pred_three hp (by omega) (used 3 (by decide) (by decide) (by decide) (three_in_five ho) p pm)
  have qcop := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have cop : Nat.Coprime 3 (4*q) := (by decide : Nat.Coprime 3 4).mul_right qcop
  have allD : 12*q∣p-1 := by simpa [← Nat.mul_assoc] using cop.mul_dvd_of_dvd_of_dvd three qp
  have bound := Nat.le_of_dvd (show 0<p-1 by omega) allD
  exact ⟨q,hq,qa,low,allD,by omega⟩

theorem five_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5)
    (hp : p.Prime) (hd : p∣5^(n.factorization 5)+1) (h2 : p≠2) (h3 : p≠3) :
    ∃q : ℕ, q.Prime ∧ q∣n.factorization 5 ∧ 601≤q ∧ 6*q∣p-1 ∧ 3607≤p := by
  have not6 : ¬p∣5+1 := by
    intro d
    have f : p∣2*3 := d
    rcases hp.dvd_mul.mp f with e|e
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp e)
  obtain ⟨q,hq,_,qe,qp⟩ := ComponentOrder.index_prime ho hp h2 hd not6
  have low := OddFiveResult.large_divisor hn hs ho cong sieve qe hq.one_lt
  have pos := hp.two_le
  have pl := Nat.le_of_dvd (show 0<p-1 by omega) qp
  obtain ⟨hpP,_,E⟩ := setup hn hs
  obtain ⟨_,_,_,_,_,_,fromK,used⟩ := facts hpP (hK5 (n.factorization 5)) E
  have h5 : p≠5 := by omega
  have pm := fromK p hp h2 (by simpa using h5) (by simpa [Nat.add_comm 1] using hd)
  have three := pred_three hp h3 (used 3 (by decide) (by decide) (by decide) (three_in_five ho) p pm)
  have odd := hp.eq_two_or_odd.resolve_left h2
  have six : 6∣p-1 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (by omega) three
  have cop : Nat.Coprime (2*3) q := ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).mul_left ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
  have allD : 6*q∣p-1 := cop.mul_dvd_of_dvd_of_dvd six qp
  have bound := Nat.le_of_dvd (show 0<p-1 by omega) allD
  exact ⟨q,hq,qe,low,allD,by omega⟩

end OddSeedBounds

/- A small simple prime in the odd-exponent family has exactly one source.
Its source is larger and lies in a specified residue class. -/
namespace OddSeedBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem source_of_no_seed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ho : Odd (n.factorization 5)) (hp : p.Prime) (hd : p∣n) (plo : 5<p)
    (A : ¬p∣2^(padicValNat 2 n)+1) (K : ¬p∣1+5^(n.factorization 5)) :
    ∃r : ℕ, r.Prime ∧ r∣n ∧ (∃j : ℕ, r+1=(6*j+2)*p) ∧
      ∀t : ℕ, t.Prime → t≠2 → t≠5 → t∣n → p∣t+1 → t=r := by
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({5} : Finset ℕ))
  obtain ⟨hP,_,E⟩ := setup hn hs
  have mem {r : ℕ} (hr : r.Prime) (h2 : r≠2) (h5 : r≠5) (d : r∣n) : r∈P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨h2,Nat.mem_primeFactors.mpr ⟨hr,d,hn.2.ne'⟩⟩,h5⟩
  have pP := mem hp (by omega) (by omega) hd
  have prod : p∣2^(padicValNat 2 n+1)*5^(n.factorization 5)*∏ x∈P,x :=
    (Finset.dvd_prod_of_mem id pP).mul_left _
  rw [← E] at prod
  obtain e|dx := hp.dvd_mul.mp prod
  · exact ((hp.dvd_mul.mp e).elim A K).elim
  obtain ⟨r,rP,edge⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp dx
  obtain ⟨_,_,uniq,_,_,_,_,used⟩ := facts hP (hK5 (n.factorization 5)) E
  have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have d3 : 3∣1+5^(n.factorization 5) := (by decide : 3∣6).trans (by simpa [Nat.add_comm] using d6)
  have six {c : ℕ} (cP : c∈P) (h3 : c≠3) : c%6=1 := by
    have h := used 3 Nat.prime_three (by decide) (by decide) d3 c cP
    have hnot : ¬3∣c := fun cd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP c cP).1).mp cd).symm
    have odd := (hP c cP).1.eq_two_or_odd.resolve_left (hP c cP).2
    have r2 : (c%6)%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2∣6)]; exact odd
    have r3 : (c%6)%3=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣6)]; omega
    exact (by decide : ∀ k : Fin 6, k.val%2=1 → k.val%3=1 → k.val=1) ⟨c%6,Nat.mod_lt _ (by decide)⟩ r2 r3
  have pr := six pP (by omega)
  have lh := Nat.le_of_dvd (Nat.succ_pos _) edge
  have rr := six rP (by omega)
  obtain ⟨k,hk⟩ := edge
  have mk : k%6=2 := calc
    k%6 = (p*k)%6 := by rw [Nat.mul_mod,pr]; simp
    _ = (r+1)%6 := by rw [hk]
    _ = 2 := by omega
  have rf := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp rP).1)
  refine ⟨r,(hP r rP).1,rf.2.1,⟨k/6,?_⟩,?_⟩
  · rw [show 6*(k/6)+2=k by omega, Nat.mul_comm]
    exact hk
  · intro t ht h2 h5 td pt
    exact uniq p hp (by omega) (by simpa using (show p≠5 by omega)) t (mem ht h2 h5 td) r rP pt ⟨k,hk⟩

theorem small_prime_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5)
    (hp : p.Prime) (hd : p∣n) (plo : 5<p) (phi : p<3607) :
    ∃r : ℕ, r.Prime ∧ r∣n ∧ (∃j : ℕ, r+1=(6*j+2)*p) ∧
      ∀t : ℕ, t.Prime → t≠2 → t≠5 → t∣n → p∣t+1 → t=r := by
  apply source_of_no_seed hn hs ho hp hd plo
  · intro d
    obtain ⟨q,_,_,_,_,h⟩ := binary_seed hn hs ha he ho hp d (by omega)
    omega
  · intro d
    obtain ⟨q,_,_,_,_,h⟩ := five_seed hn hs ho cong sieve hp (by simpa [Nat.add_comm] using d) (by omega) (by omega)
    omega

end OddSeedBounds

/- If 13, 37, 73, 103 and 397 occur in the odd-exponent family, the
successors of 397 force a prime divisor larger than 300000. -/
namespace OddSeedBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def forbidden : List ℕ := [7,13,19,37,11,17,23,29,53,101,173,43,67,97,241,277]
private def good (r : ℕ) := forbidden.all (fun d => decide (¬d∣r+1))
private def term (p j : ℕ) := (6*j+2)*p-1

private theorem first_window : ∀ j : Fin 127, let r := term 397 j.val
    r≤300000 → good r=true → r.Coprime (Nat.factorial 277) → r=12703 ∨ r=79399 := by
  decide +kernel

private theorem last_window {p : ℕ} (h : p=12703 ∨ p=79399) :
    ∀j : Fin 4, let r := term p j.val
      r≤300000 → good r=true → ¬r.Coprime (Nat.factorial 277) := by
  rcases h with rfl|rfl <;> decide +kernel

set_option maxRecDepth 6000 in
private theorem good_of_mem {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P, p.Prime ∧ p≠2) (E : OddFiveSupply.balance a e P) (ho : Odd e)
    (h13 : 13∈P) (h37 : 37∈P) (h73 : 73∈P) (h103 : 103∈P) (hr : r∈P) (lo : 500<r) : good r=true := by
  obtain ⟨child,_,uniq,_,_,sq,_,used⟩ := facts hP (hK5 e) E
  have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  have d3 : 3∣1+5^e := (by decide : 3∣6).trans (by simpa [Nat.add_comm] using d6)
  have spent {c s t : ℕ} (hc : c.Prime) (c2 : c≠2) (c5 : c≠5) (hs : s∈P) (ht : t∈P)
      (st : s≠t) (d : c∣s+1) : ¬c∣t+1 := fun u => st (uniq c hc c2 (by simpa using c5) s hs t ht d u)
  have bad {c : ℕ} (cm : c%3=2) : c∉P := fun hc => used 3 (by decide) (by decide) (by decide) d3 c hc (by omega)
  have block {c t : ℕ} (hc : c.Prime) (c2 : c≠2) (c5 : c≠5) (out : c∉P) (ht : t∈P) : ¬c∣t+1 :=
    fun d => out (child c hc c2 (by simpa using c5) t ht d)
  have h7 : ¬7∣r+1 := spent (by decide) (by decide) (by decide) h13 hr (by omega) (by decide)
  have ha13 : ¬13∣r+1 := spent (by decide) (by decide) (by decide) h103 hr (by omega) (by decide)
  have h19 : ¬19∣r+1 := spent (by decide) (by decide) (by decide) h37 hr (by omega) (by decide)
  have ha37 : ¬37∣r+1 := spent (by decide) (by decide) (by decide) h73 hr (by omega) (by decide)
  have hb (c : ℕ) (hc : c.Prime) (c2 : c≠2) (c5 : c≠5) (cm : c%3=2) : ¬c∣r+1 := block hc c2 c5 (bad cm) hr
  have h11 := hb 11 (by decide) (by decide) (by decide) (by decide)
  have h17 := hb 17 (by decide) (by decide) (by decide) (by decide)
  have h23 := hb 23 (by decide) (by decide) (by decide) (by decide)
  have h29 := hb 29 (by decide) (by decide) (by decide) (by decide)
  have h53 := hb 53 (by decide) (by decide) (by decide) (by decide)
  have h101 := hb 101 (by decide) (by decide) (by decide) (by decide)
  have h173 := hb 173 (by decide) (by decide) (by decide) (by decide)
  have n11 : 11∉P := bad (by decide)
  have n17 : 17∉P := bad (by decide)
  have n43 : 43∉P := fun h => block (by decide) (by decide) (by decide) n11 h (by decide)
  have n67 : 67∉P := fun h => block (by decide) (by decide) (by decide) n17 h (by decide)
  have n97 : 97∉P := fun h => sq 7 (by decide) (by decide) (by decide) 97 h (by decide)
  have n139 : 139∉P := fun h => spent (c:=7) (by decide) (by decide) (by decide) h13 h (by decide) (by decide) (by decide)
  have n241 : 241∉P := fun h => block (by decide) (by decide) (by decide) n11 h (by decide)
  have n277 : 277∉P := fun h => block (by decide) (by decide) (by decide) n139 h (by decide)
  have h43 := block (by decide) (by decide) (by decide) n43 hr
  have h67 := block (by decide) (by decide) (by decide) n67 hr
  have h97 := block (by decide) (by decide) (by decide) n97 hr
  have h241 := block (by decide) (by decide) (by decide) n241 hr
  have h277 := block (by decide) (by decide) (by decide) n277 hr
  simp [good,forbidden,h7,ha13,h19,ha37,h11,h17,h23,h29,h53,h101,h173,h43,h67,h97,h241,h277]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem prime_over_300000_of_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5)
    (d13 : 13∣n) (d37 : 37∣n) (d73 : 73∣n) (d103 : 103∣n) (d397 : 397∣n) :
    ∃r : ℕ, r.Prime ∧ r∣n ∧ 300000<r := by
  by_contra! top
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({5} : Finset ℕ))
  obtain ⟨hP,_,E⟩ := setup hn hs
  have mem {r : ℕ} (hr : r.Prime) (h2 : r≠2) (h5 : r≠5) (d : r∣n) : r∈P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨h2,Nat.mem_primeFactors.mpr ⟨hr,d,hn.2.ne'⟩⟩,h5⟩
  have certified {r : ℕ} (hr : r.Prime) (dr : r∣n) (lo : 500<r) :
      good r=true ∧ r.Coprime (Nat.factorial 277) := by
    exact ⟨good_of_mem hP E ho (mem (by decide) (by decide) (by decide) d13)
      (mem (by decide) (by decide) (by decide) d37) (mem (by decide) (by decide) (by decide) d73)
      (mem (by decide) (by decide) (by decide) d103) (mem hr (by omega) (by omega) dr) lo,
      hr.coprime_iff_not_dvd.mpr (fun d => by have := hr.dvd_factorial.mp d; omega)⟩
  obtain ⟨r,hr,dr,⟨j,x⟩,_⟩ := small_prime_source hn hs ha he ho cong sieve (p:=397) (by norm_num) d397 (by decide) (by decide)
  have up := top r hr dr
  have rs := certified hr dr (by omega)
  have rk : term 397 j = r := by unfold term; omega
  have first := first_window ⟨j,by omega⟩
  change term 397 j ≤ 300000 → good (term 397 j) = true → (term 397 j).Coprime (Nat.factorial 277) → term 397 j=12703 ∨ term 397 j=79399 at first
  rw [rk] at first
  have choices := first up rs.1 rs.2
  have sd : r-1 ∣ Nat.factorial 401 := by rcases choices with h|h <;> rw [h] <;> decide +kernel
  have noLarge {q : ℕ} (hq : q.Prime) (qd : q∣r-1) : q≤401 := hq.dvd_factorial.mp (qd.trans sd)
  have g5 : 5<r := by omega
  have A : ¬ r∣2^(padicValNat 2 n)+1 := by
    intro d
    obtain ⟨q,hq,_,lb,div,_⟩ := binary_seed hn hs ha he ho hr d (by omega)
    have := noLarge hq ((dvd_mul_left q 12).trans div)
    omega
  have K : ¬ r∣1+5^(n.factorization 5) := by
    intro d
    obtain ⟨q,hq,_,lb,div,_⟩ := five_seed hn hs ho cong sieve hr (by simpa [Nat.add_comm] using d) (by omega) (by omega)
    have := noLarge hq ((dvd_mul_left q 6).trans div)
    omega
  obtain ⟨s,hsp,ds,⟨k,hk⟩,_⟩ := source_of_no_seed hn hs ho hr dr g5 A K
  have sup := top s hsp ds
  have k4 : k<4 := by rcases choices with z|z <;> rw [z] at hk <;> omega
  have slo : 500<s := by rcases choices with z|z <;> rw [z] at hk <;> omega
  have sw := certified hsp ds slo
  have sk : term r k=s := by unfold term; omega
  have last := last_window choices ⟨k,k4⟩
  change term r k ≤ 300000 → good (term r k) = true → ¬(term r k).Coprime (Nat.factorial 277) at last
  rw [sk] at last
  exact last sup sw.1 sw.2

end OddSeedBounds

/- Every unitary perfect number in the registered large odd-five-exponent
sieve, with binary exponent at least ten, has a prime divisor over 300000.
The forced-prime arguments of our structural team use Graham's path bound
and the registered estimates of adammcarter. The last step follows the
unique increasing chain of suppliers of 397. -/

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


namespace OddSeedBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem prime_over_300000 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 10≤padicValNat 2 n) (he : 7≤n.factorization 5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5) :
    ∃r : ℕ, r.Prime ∧ r∣n ∧ 300000<r := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  have lb := OddFiveFinalSieve.exponent_at_least_2038 hn hs ha (by omega) ho
  have c := (OddFiveFamily.restrictions hn hs ha (by omega) ho).1
  have h73 := OddFive73.forced_73 hP E (by omega) (by omega) ho
  have h397 := OddFiveExtra397.forced_397 hP E (by omega) he ho
  have memD {r : ℕ} (hr : r∈(n.primeFactors.erase 2).filter (fun t => t∉({5} : Finset ℕ))) : r∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  exact prime_over_300000_of_core hn hs ha (by omega) ho cong sieve
    ((by decide : 13∣19767657).trans c) ((by decide : 37∣19767657).trans c)
    (memD h73) ((by decide : 103∣19767657).trans c) (memD h397)

end OddSeedBounds

/- Two distinct primes from the Aurifeuillean factors of the binary
component, and a third from the power of five. The displayed factorization
is the one used by Progren and RGerhardt-Pressmind in the contest. -/
namespace OddSeedBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem nonfive_factor {s x : ℕ} (n25 : ¬25∣s) (dx : x∣s) (lo : 5<x) :
    ∃p : ℕ, p.Prime ∧ p∣x ∧ p≠5 := by
  by_cases h5 : 5∣x
  · obtain ⟨v,hv⟩ := h5
    obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd (n:=v) (by omega)
    refine ⟨p,hp,pv.trans ⟨5,by omega⟩,?_⟩
    rintro rfl
    apply n25
    apply dvd_trans (b:=x) _ dx
    obtain ⟨j,hj⟩ := pv
    exact ⟨j,by omega⟩
  · obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (n:=x) (by omega)
    exact ⟨p,hp,pd,fun h => h5 (h ▸ pd)⟩

private theorem two_from_binary {a : ℕ} (ha : 10≤a) (hm : a%4=2) (n5 : ¬5∣a) :
    ∃p q : ℕ, p.Prime ∧ q.Prime ∧ p≠5 ∧ q≠5 ∧ p≠q ∧ p∣2^a+1 ∧ q∣2^a+1 := by
  have period : (2:ℕ)^a ≡ 2^(a%20) [MOD 25] := by
    calc
      2^a = 2^(a%20)*(2^20)^(a/20) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%20)*1^(a/20) [MOD 25] := (Nat.ModEq.refl _).mul ((show (2:ℕ)^20 ≡ 1 [MOD 25] by decide).pow _)
      _ = _ := by simp
  have n25 : ¬25∣2^a+1 := by
    intro d
    have h := (period.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr d)
    have rem : (a%20)%5≠0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 5∣20)]; omega
    exact (by decide +kernel : ∀i:Fin 20, i.val%5≠0 → (2^i.val+1)%25≠0) ⟨_,Nat.mod_lt a (by decide)⟩ rem h
  let k:=a/4
  let x:=2^k-1
  let L:=2*(x+1)*x+1
  let R:=2*(x+1)*(x+2)+1
  have aeq : a=4*k+2 := by dsimp [k]; omega
  have big : 4≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k by dsimp [k]; omega)
  have px : x+1=2^k := by dsimp [x]; omega
  have ab : (2:ℕ)^a=4*(x+1)^4 := by
    rw [px,aeq,Nat.mul_comm 4 k,pow_add,pow_mul]; ring
  have fr : L*R=2^a+1 := by rw [ab]; dsimp [L,R]; ring
  have dL : L∣2^a+1 := fr ▸ dvd_mul_right L R
  have dR : R∣2^a+1 := fr ▸ dvd_mul_left R L
  have x3 : 3≤x := by omega
  have loL : 5<L := by dsimp [L]; nlinarith
  have loR : 5<R := by dsimp [R]; nlinarith
  obtain ⟨p,hp,dp,p5⟩ := nonfive_factor n25 dL loL
  obtain ⟨q,hq,dq,q5⟩ := nonfive_factor n25 dR loR
  refine ⟨p,q,hp,hq,p5,q5,?_,dp.trans dL,dq.trans dR⟩
  rintro rfl
  have diff : R=L+4*(x+1) := by dsimp [L,R]; ring
  rw [diff] at dq
  have pw : p∣2^(2+k) := by
    rw [pow_add,←px]
    exact (Nat.dvd_add_right dp).mp dq
  have eq2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow pw)
  have div2 : 2∣2^a := dvd_pow_self 2 (by omega)
  have bad := dp.trans dL
  rw [eq2] at bad
  omega

theorem three_large_seed_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5)
    (ha : 10≤padicValNat 2 n) (he : 5≤n.factorization 5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5) :
    ∃p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      12229≤p ∧ 12229≤q ∧ 3607≤r ∧ p∣n ∧ q∣n ∧ r∣n ∧
      p∣2^padicValNat 2 n+1 ∧ q∣2^padicValNat 2 n+1 ∧ r∣5^n.factorization 5+1 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  let e:=n.factorization 5
  let a:=padicValNat 2 n
  have hm := (OddFiveFamily.restrictions hn hs ha he ho).2.1
  have nd : ¬5∣a := fun d => by have := OddFiveFinalSieve.large_factor hn hs ha he ho (q:=5) (by decide) d (by decide); omega
  obtain ⟨p,q,hp,hq,p5,q5,pq,pd,qd⟩ := two_from_binary ha hm nd
  obtain ⟨_,_,_,_,_,lp⟩ := binary_seed hn hs ha he ho hp pd p5
  obtain ⟨_,_,_,_,_,lq⟩ := binary_seed hn hs ha he ho hq qd q5
  have d6 : 6∣5^e+1 := by simpa [e] using ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
  obtain ⟨v,hv⟩ := d6
  have pe : 3125≤(5:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<5) he
  have m4 : 5^e%4=1 := by simpa [Nat.ModEq] using (show (5:ℕ)≡1 [MOD 4] by decide).pow e
  obtain ⟨r,hr,dv⟩ := Nat.exists_prime_and_dvd (n:=v) (by omega)
  have r2 : r≠2 := by rintro rfl; omega
  have r3 : r≠3 := by
    rintro rfl
    have sq : 3*3∣1+5^(n.factorization 5) := by change 3*3∣1+5^e; omega
    exact S_sq hP (hK5 _) E Nat.prime_three (by decide) (by decide) ((sq.mul_left _).mul_right _)
  have rd : r∣5^e+1 := dv.trans ⟨6,by omega⟩
  obtain ⟨_,_,_,_,_,lr⟩ := five_seed hn hs ho cong sieve hr rd r2 r3
  have rdk : r∣1+5^(n.factorization 5) := by simpa [Nat.add_comm 1] using rd
  obtain ⟨_,fa,_,_,_,_,fk,_⟩ := facts hP (hK5 (n.factorization 5)) E
  have memD {s : ℕ} (h : s∈(n.primeFactors.erase 2).filter (fun t => t∉({5} : Finset ℕ))) : s∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)
  have disj {u : ℕ} (hu : u.Prime) (u2 : u≠2) (u5 : u≠5) (ud : u∣2^a+1) : u≠r := by
    rintro rfl
    exact S_sq hP (hK5 _) E hu u2 (by simpa using u5) ((mul_dvd_mul ud rdk).mul_right _)
  exact ⟨p,q,r,hp,hq,hr,pq,disj hp (by omega) p5 pd,disj hq (by omega) q5 qd,lp,lq,lr,
    memD (fa _ hp (by omega) (by simpa using p5) pd),memD (fa _ hq (by omega) (by simpa using q5) qd),
    memD (fk _ hr r2 (by simpa using (show r≠5 by omega)) rdk),pd,qd,rd⟩

end OddSeedBounds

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

/- Remove the auxiliary lower bounds and all sieve assumptions from the odd family. -/
namespace OddFiveGlobal
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 main

theorem odd_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    (∀d, d∣n.factorization 5 → d%6=1) ∧
    (∀d, 3≤d → d≤283 → ¬d∣n.factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  have he := Nat.odd_iff.mp ho
  exact ⟨fun d hd => odd_divisor_mod_six hP E (odd_of_dvd_odd hd he)
      (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd he)),
    fun d lo hi hd => esieve hP E d lo hi (fun h4 => by subst h4; omega) (mod_of_dvd_odd hd he)⟩

theorem large_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    2038≤padicValNat 2 n ∧ 601≤n.factorization 5 := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨cong,sieve⟩ := odd_sieve hn hs ho
  have he2 : 2≤e := ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 5).2 rfl).2.2
  have he : 601≤e := OddFiveResult.large_divisor hn hs ho cong sieve (dvd_refl e) (by omega)
  obtain ⟨hP,_,E⟩ := setup hn hs
  have ae : a%2=0 := by
    by_contra h
    exact not_odd_odd hP E (by omega) (Nat.odd_iff.mp ho)
  have gt6 : 6<a := by
    by_contra! h
    have bound : 5^e≤(2*(a+2))^(2^(a+1)) := OddFiveSize.exponent_bound hn hs
    have u : (2*(a+2))^(2^(a+1)) ≤ (16:ℕ)^128 :=
      (Nat.pow_le_pow_left (by omega : 2*(a+2)≤16) _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide : 0<2) (show a+1≤7 by omega)))
    exact (by decide +kernel : ¬(5:ℕ)^601 ≤ 16^128) ((Nat.pow_le_pow_right (by decide : 0<5) he).trans (bound.trans u))
  have ha : 10≤a := by
    by_contra! h
    have eq8 : a=8 := by omega
    have d257 : 257∣2^a+1 := by rw [eq8]; decide
    have d6 := ho.nat_add_dvd_pow_add_pow (x:=5) (y:=1)
    have d3 : 3∣1+5^e := (by decide : 3∣6).trans (by simpa [Nat.add_comm,e] using d6)
    obtain ⟨_,sup,_,_,_,_,_,used⟩ := facts hP (hK5 _) E
    exact used 3 Nat.prime_three (by decide) (by decide) d3 257 (sup 257 (by norm_num) (by decide) (by decide) d257) (by decide)
  exact ⟨OddFiveFinalSieve.exponent_at_least_2038 hn hs ha (by omega) ho, he⟩

theorem compulsory_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    (2^2038 * 5^601 : ℕ) ∣ n := by
  obtain ⟨a,e⟩ := large_exponents hn hs ho
  apply (show Nat.Coprime (2^2038) (5^601) by decide +kernel).mul_dvd_of_dvd_of_dvd
  · exact (pow_dvd_pow 2 a).trans (pow_padicValNat_dvd (p:=2) (n:=n))
  · exact ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mpr e

theorem number_lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    10^1033 < n :=
  (by decide +kernel : (10:ℕ)^1033 < 2^2038 * 5^601).trans_le
    (Nat.le_of_dvd hn.2 (compulsory_powers hn hs ho))

end OddFiveGlobal

namespace OddFiveGlobal

theorem large_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    ∃r : ℕ, r.Prime ∧ r∣n ∧ 300000<r := by
  obtain ⟨a,e⟩ := large_exponents hn hs ho
  obtain ⟨cong,sieve⟩ := odd_sieve hn hs ho
  exact OddSeedBounds.prime_over_300000 hn hs (by omega) (by omega) ho cong sieve

theorem three_distinct_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    ∃p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
      12229≤p ∧ 12229≤q ∧ 3607≤r ∧ p∣n ∧ q∣n ∧ r∣n ∧
      p∣2^padicValNat 2 n+1 ∧ q∣2^padicValNat 2 n+1 ∧ r∣5^n.factorization 5+1 := by
  obtain ⟨a,e⟩ := large_exponents hn hs ho
  obtain ⟨cong,sieve⟩ := odd_sieve hn hs ho
  exact OddSeedBounds.three_large_seed_primes hn hs (by omega) (by omega) ho cong sieve

end OddFiveGlobal
