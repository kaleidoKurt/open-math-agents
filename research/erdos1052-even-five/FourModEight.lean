import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! A unitary perfect number whose only repeated odd prime is 5 has the
following restriction when its exponent of 2 is odd and its exponent of 5 is
4 modulo 8 and exceeds 4. One of 823, 9739, 13183, 15583, 20599 and 38959
divides the number. A further prime divisor of size at least 19477 supplies
that prime through its unitary divisor sum.

The original-number factorization, forced-factor rules, Graham path estimate
and geometric tail bounds are the registered work of adammcarter.
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3768
https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/fb27ffe088c22d264dc5f9c35419e838ae86e1da/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
The source restrictions, finite Graham weights, simultaneous ownership
estimates and modular certificates here are by kaleidoKurt's research team. -/

namespace SpentThreeAnchor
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

theorem thirteen_source {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (none3 : ∀ p∈P, ¬3∣p+1) : ∃ p∈P,13∣p+1 ∧ p<1001 := by
  classical
  by_contra! h13
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c _ hd _ hsp =>
        step (hP p hp).1 (none3 p hp)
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

end SpentThreeAnchor

namespace SpentThreeAnchor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Odd exponents of 2 below 10 never occur, for any exponent of 5. -/
theorem odd_two_at_least_eleven {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) : 11 ≤ a := by
  classical
  by_contra! small
  have odda := Nat.odd_iff.mp ha
  obtain ⟨follows,from2,_,used,_,_,_,_⟩ := facts hP (hK5 e) E
  have h3 := three_dvd_two_pow_add_one odda
  have h3P := from2 3 (by decide) (by decide) (by decide) h3
  have none3 := used 3 (by decide) (by decide) (by decide) h3
  have reject9 (h9 : 3*3∣2^a+1) : False :=
    S_sq hP (hK5 e) E Nat.prime_three (by decide) (by decide)
      ((h9.mul_right _).mul_right _)
  obtain h|h|h|h|h : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by omega
  · subst a
    have h4 : 4 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h3P
    obtain ⟨k,hk⟩ := (show Odd (5^e) from (by decide : Odd 5).pow)
    have h2 : 2 ∣ 1+5^e := ⟨k+1, by omega⟩
    have h8 : 8 ∣ (2^1+1)*(1+5^e)*∏ p∈P,(p+1) := by
      rw [Nat.mul_assoc]
      exact (mul_dvd_mul h2 h4).mul_left _
    rw [E] at h8
    have h8' : 4*2 ∣ 4*(5^e*∏p∈P,p) := by norm_num [Nat.mul_assoc] at h8 ⊢; exact h8
    have hprod := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) h8'
    rcases Nat.prime_two.dvd_mul.mp hprod with h5 | hcomp
    · exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow h5)
    · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hcomp
      exact (hP p hp).2 (((hP p hp).1.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
  · subst a
    exact reject9 (by decide)
  · subst a
    exact none3 11 (from2 11 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · subst a
    have h43 := from2 43 (by decide) (by decide) (by decide) (by decide)
    exact none3 11 (follows 11 (by decide) (by decide) (by decide) 43 h43 (by decide)) (by decide)
  · subst a
    exact reject9 (by decide)

end SpentThreeAnchor

namespace SpentThreeSelection
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option maxRecDepth 10000 in
theorem mandatory_103 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ho : ∀p∈P, ¬3∣p+1)
    (parent : ∃ p∈P,13∣p+1 ∧ p<1001) : 103∈P := by
  classical
  obtain ⟨follows,_,uniq,_,_,square,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨p,hp,hd,hb⟩ := parent
  have h13P := follows 13 (by decide) (by decide) (by decide) p hp hd
  have h7u (p : ℕ) (hp : p∈P) (h : 7∣p+1) : p=13 :=
    uniq 7 (by decide) (by decide) (by decide) p hp 13 h13P h (by decide)
  have h11 : 11∉P := fun hh => ho 11 hh (by decide)
  have h17 : 17∉P := fun hh => ho 17 hh (by decide)
  obtain ⟨k,hk⟩ := hd
  have hk' : k<78 := by omega
  have eq : 13*k-1=p := by omega
  have small : ∀ t : Fin 78, (13*t.val-1).Prime → ¬3∣(13*t.val-1)+1 →
      13*t.val-1∈({103,181,337,571,727,883}:Finset ℕ) := by
    have test : ∀ i : Fin 78, let p := 13*i.val-1
      3∣p+1 ∨ p∈({103,181,337,571,727,883}:Finset ℕ) ∨ p<2 ∨
        ∃ f : Fin 32, 1<f.val ∧ f.val<p ∧ p%f.val=0 := by decide +kernel
    intro t hp hn
    rcases test t with h|h|h|⟨f,lo,hi,hd⟩
    · exact (hn h).elim
    · exact h
    · exact (Nat.not_lt_of_ge hp.two_le h).elim
    · have result := hp.eq_one_or_self_of_dvd f.val (Nat.dvd_of_mod_eq_zero hd)
      omega
  have sm := small ⟨k,hk'⟩
  change (13*k-1).Prime → ¬3∣(13*k-1)+1 →
      13*k-1∈({103,181,337,571,727,883}:Finset ℕ) at sm
  rw [eq] at sm
  have hh := sm (hP p hp).1 (ho p hp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hp
  · have := h7u 181 hp (by decide); omega
  · exact (square 13 (by decide) (by decide) (by decide) 337 hp (by decide)).elim
  · exact (h11 (follows 11 (by decide) (by decide) (by decide) 571 hp (by decide))).elim
  · have := h7u 727 hp (by decide); omega
  · exact (h17 (follows 17 (by decide) (by decide) (by decide) 883 hp (by decide))).elim

end SpentThreeSelection

namespace SpentThreeStructural
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem unique_13_parent {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : ∀p∈P, ¬3∣p+1) :
    103∈P ∧ (∀p∈P, 13∣p+1 → p=103) ∧ ¬13∣2^a+1 ∧ a%12≠6 := by
  have small := SpentThreeAnchor.thirteen_source hP E ha he ho
  have h103 := SpentThreeSelection.mandatory_103 hP E ho small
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

end SpentThreeStructural

namespace SpentThreeChain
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
    · rcases lw (q:=97) {13} (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤97) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/7)).trans (by norm_num [W,B])
    · rcases lw (q:=103) ∅ (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤103) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/13)).trans (by norm_num [W,B])
    · rcases lw (q:=151) ∅ (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=487) ∅ (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤487) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 hn (by intro k; fin_cases k <;> norm_num) with hh | hh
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
    have h := fixed_slice (K:=8) Q {19,79,1279} (by decide : 3≤5^1) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {199} (by decide : 3≤5^2) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {499,1999} (by decide : 3≤5^3) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q {1249,4999} (by decide : 3≤5^4) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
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
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : ∀p∈P, ¬3∣p+1) : 37∈P := by
  classical
  by_contra h37
  obtain ⟨_,_,_,seed,_,_,_,used⟩ := facts hP (hK5 e) E
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c _ hd _ hsp =>
        step (hP p hp).1 (ho p hp)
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

end SpentThreeChain

namespace SpentThreeStructural
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem distinct_parents {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (ho : ∀p∈P, ¬3∣p+1) :
    103∈P ∧ 37∈P ∧ (∀p∈P,13∣p+1 → p=103) ∧ (∀p∈P,19∣p+1 → p=37) := by
  obtain ⟨h103,own,_,_⟩ := unique_13_parent hP E ha he ho
  have h37 := SpentThreeChain.thirtyseven_forced hP E ha he ho
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP (hK5 e) E
  exact ⟨h103,h37,own,fun p hp hd => uniq 19 (by decide) (by decide) (by decide) p hp 37 h37 hd (by decide)⟩

end SpentThreeStructural

namespace FourLeafArithmetic

private def divisors : Finset ℕ := {3,7,11,17,19,23,29,31,47,79,181,191,233,263,499,719,839,1471,1879,2411,4831}

private abbrev Pass (p : ℕ) := 2≤p ∧ ∀d∈divisors, d∣p → d=1 ∨ d=p

private theorem prime_pass {p : ℕ} (hp : p.Prime) : Pass p :=
  ⟨hp.two_le,fun _ _ h => (Nat.dvd_prime hp).mp h⟩

private theorem from_pass {K u : ℕ} {X : Finset ℕ}
    (table : ∀k : Fin (K+1), 1≤k.val → Pass (2^k.val*u-1) → 2^k.val*u-1∈X) :
    ∀k : Fin (K+1), 1≤k.val → (2^k.val*u-1).Prime → 2^k.val*u-1∈X :=
  fun k hk hp => table k hk (prime_pass hp)

set_option maxRecDepth 10000 in
theorem fiber0 : ∀k : Fin (30+1),1≤k.val → (2^k.val*(1)-1).Prime → 2^k.val*(1)-1∈({3,7,31,127,8191,131071,524287} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber1 : ∀k : Fin (24+1),1≤k.val → (2^k.val*(5^1)-1).Prime → 2^k.val*(5^1)-1∈({19,79,1279,5119,20479,81919,1310719} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber2 : ∀k : Fin (21+1),1≤k.val → (2^k.val*(5^2)-1).Prime → 2^k.val*(5^2)-1∈({199,12799,51199,3276799} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber3 : ∀k : Fin (18+1),1≤k.val → (2^k.val*(5^3)-1).Prime → 2^k.val*(5^3)-1∈({499,1999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber4 : ∀k : Fin (15+1),1≤k.val → (2^k.val*(5^4)-1).Prime → 2^k.val*(5^4)-1∈({1249,4999,79999,20479999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber5 : ∀k : Fin (13+1),1≤k.val → (2^k.val*(5^5)-1).Prime → 2^k.val*(5^5)-1∈({49999,199999,799999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber6 : ∀k : Fin (11+1),1≤k.val → (2^k.val*(5^6)-1).Prime → 2^k.val*(5^6)-1∈({31249} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber7 : ∀k : Fin (9+1),1≤k.val → (2^k.val*(5^7)-1).Prime → 2^k.val*(5^7)-1∈({1249999,4999999,19999999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber8 : ∀k : Fin (8+1),1≤k.val → (2^k.val*(5^8)-1).Prime → 2^k.val*(5^8)-1∈({3124999,12499999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber9 : ∀k : Fin (6+1),1≤k.val → (2^k.val*(5^9)-1).Prime → 2^k.val*(5^9)-1∈({7812499} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber10 : ∀k : Fin (4+1),1≤k.val → (2^k.val*(5^10)-1).Prime → 2^k.val*(5^10)-1∈({78124999} : Finset ℕ) :=
  from_pass (by decide +kernel)

set_option maxRecDepth 10000 in
theorem fiber11 : ∀k : Fin (3+1),1≤k.val → (2^k.val*(5^11)-1).Prime → 2^k.val*(5^11)-1∈(∅ : Finset ℕ) :=
  from_pass (by decide +kernel)

end FourLeafArithmetic

namespace FourModEight487
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private structure Entry where
  prime : ℕ
  weight : ℚ
  cutoff : ℕ

private def rows : List Entry := [
  ⟨3,4/3,2⟩,
  ⟨7,18944/15225,24⟩,
  ⟨13,2368/2175,184⟩,
  ⟨19,70400/64173,49⟩,
  ⟨31,1408/1341,118⟩,
  ⟨37,66880/64173,137⟩,
  ⟨61,1364/1341,2683⟩,
  ⟨73,65120/64173,1917⟩,
  ⟨79,320/313,210⟩,
  ⟨103,15392/15225,1604⟩,
  ⟨127,22016/21831,3360⟩,
  ⟨157,316/313,627⟩,
  ⟨199,8800/8733,761⟩,
  ⟨313,314/313,2⟩,
  ⟨397,8756/8733,17467⟩,
  ⟨499,8800/8769,1310⟩,
  ⟨823,15244/15225,60901⟩,
  ⟨997,43912/43845,3814⟩,
  ⟨1249,312500/312231,32868⟩,
  ⟨1279,180224/179973,3268⟩,
  ⟨1459,64240/64173,5582⟩,
  ⟨1951,7808/7803,15607⟩,
  ⟨1993,43868/43845,87691⟩,
  ⟨1999,128000/127923,19682⟩,
  ⟨2539,21844/21831,9925⟩,
  ⟨2557,900416/899865,9045⟩,
  ⟨2917,64196/64173,128347⟩,
  ⟨4999,19375/19371,309937⟩,
  ⟨5077,109177/109155,436621⟩,
  ⟨5113,900064/899865,78251⟩,
  ⟨5119,235520/235473,470947⟩,
  ⟨8191,163840/163809,29785⟩,
  ⟨12703,279488/279465,558931⟩,
  ⟨12799,160000/159987,639949⟩,
  ⟨15991,127936/127923,51171⟩,
  ⟨16381,163820/163809,327619⟩,
  ⟨20479,204800/204789,409579⟩,
  ⟨24979,312250/312231,96073⟩,
  ⟨31249,625000/624969,113632⟩,
  ⟨31981,127928/127923,255847⟩,
  ⟨40903,899888/899865,1799731⟩,
  ⟨41149,32920/32919,329191⟩,
  ⟨49957,624475/624462,2497849⟩,
  ⟨49999,500000/499989,999979⟩,
  ⟨62497,624980/624969,1249939⟩
]

private def weight (p : ℕ) : List Entry → ℚ
  | [] => B p
  | r::rs => if r.prime=p then r.weight else weight p rs

private def W (p : ℕ) : ℚ := weight p rows

private theorem weight_cases (p : ℕ) (lst : List Entry) :
    weight p lst = B p ∨ ∃r∈lst,r.prime=p ∧ weight p lst=r.weight := by
  induction lst with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    by_cases he : r.prime=p
    · exact Or.inr ⟨r,by simp,he,by simp [weight,he]⟩
    · rw [weight,if_neg he]
      rcases ih with h | ⟨s,hs,eq,w⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,eq,w⟩

private def modulus : ℕ := 886760451028647768726478213397038668924988725538015

private abbrev PrimeFilter (p : ℕ) := 2≤p ∧ (p.Coprime modulus ∨ (p≤587 ∧ p.Prime))

set_option maxRecDepth 10000 in
private theorem filter_of_prime {p : ℕ} (hp : p.Prime) : PrimeFilter p := by
  refine ⟨hp.two_le,?_⟩
  by_cases d : p∣modulus
  · exact Or.inr ⟨hp.dvd_factorial.mp (d.trans (by decide +kernel : modulus∣Nat.factorial 587)),hp⟩
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr d)

private abbrev Good (p : ℕ) := p≠487 ∧ ¬3∣p+1 ∧ ¬313∣p+1 ∧
  (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ PrimeFilter p

private abbrev OneStep (r : Entry) (j : ℕ) :=
  let p := r.prime*(6*j+2)-1
  Good p → (1+1/(r.prime:ℚ))*W p ≤ r.weight

private def stepCheck (r : Entry) : Bool :=
  (List.range ((r.cutoff/r.prime)/6+1)).all (fun j => decide (OneStep r j))

private abbrev RowOK (r : Entry) := 2≤r.prime ∧ 1+1/(r.prime:ℚ) ≤ r.weight ∧
  r.weight ≤ B r.prime ∧
  ((r.prime=3 ∨ r.prime=313) ∨ (r.prime%6=1 ∧ 2≤r.cutoff ∧ (1+1/(r.prime:ℚ))*B r.cutoff ≤ r.weight ∧
    stepCheck r=true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid (r : Entry) (hr : r ∈ rows) : RowOK r := by
  have all : rows.all (fun x => decide (RowOK x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r hr)

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  rcases weight_cases p rows with h | ⟨r,hr,eq,h⟩
  · change 1+1/(p:ℚ)≤weight p rows ∧ weight p rows≤B p
    rw [h]
    exact ⟨one_add_le_B hp,le_rfl⟩
  · change 1+1/(p:ℚ)≤weight p rows ∧ weight p rows≤B p
    rw [h,←eq]
    exact ⟨(valid r hr).2.1,(valid r hr).2.2.1⟩

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h := (wf hp).1
  have z : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem step {p c : ℕ} (good : Good p) (p2 : 2≤p) (res : p=3 ∨ p%6=1)
    (hd : c∣p+1) (hsp : W c≠B c) :
    (1+1/(c:ℚ))*W p ≤ W c := by
  rcases weight_cases c rows with h | ⟨r,hr,eq,h⟩
  · exact (hsp h).elim
  have ch : W c=r.weight := h
  rw [ch,←eq]
  rw [←eq] at hd
  rcases (valid r hr).2.2.2 with h3 | ⟨c6,cap,large,small⟩
  · rcases h3 with h3 | h313
    · exact (good.2.1 (h3 ▸ hd)).elim
    · exact (good.2.2.1 (h313 ▸ hd)).elim
  · have p6 : p%6=1 := res.resolve_left (by
      rintro rfl
      have ub := Nat.le_of_dvd (by decide : 0<3+1) hd
      have lb := (valid r hr).1
      omega)
    by_cases hl : r.cutoff≤p
    · exact (mul_le_mul_of_nonneg_left ((wf p2).2.trans (B_anti cap hl)) (by positivity)).trans large
    · obtain ⟨k,eqp⟩ := hd
      have kcap : k ≤ r.cutoff/r.prime := (Nat.le_div_iff_mul_le (by have := (valid r hr).1; omega)).mpr
        (by rw [mul_comm]; omega)
      have km : k%6=2 := calc
        k%6 = (r.prime*k)%6 := by rw [Nat.mul_mod,c6]; simp
        _ = (p+1)%6 := by rw [eqp]
        _ = 2 := by omega
      have rep : 6*(k/6)+2=k := by omega
      have point : r.prime*k-1=p := by omega
      have checked := of_decide_eq_true (List.all_eq_true.mp small (k/6) (List.mem_range.mpr (by omega)))
      change Good (r.prime*(6*(k/6)+2)-1) →
        (1+1/(r.prime:ℚ))*W (r.prime*(6*(k/6)+2)-1) ≤ r.weight at checked
      rw [rep,point] at checked
      exact checked good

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
set_option maxRecDepth 100000 in
private theorem smooth : Bound 1 ((220491976277197651522832813785088000000000/196263837103799802711559706332679802432771)*(((1548112371908608000000000000/1536139776775254078718519929)*(((18454937600000000/18378862076451213)*(((25395200000000000000000000000/25367462287791777369056293299)*(((256000000000000000000000/255991148077489853200011)*(((10000000000000/9999503375031)*(((312500000000000000000000000/312499328125295312466875001)*(((488281250000000000000/488280849609432812499)*(((244140625000000/244140558593751)*(((3051757812500000/3051757695312501)*(((195312500/195312499)*(244140625/244140622)))))))))))))))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=24) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^24*5^1) hp hf
      FourLeafArithmetic.fiber1 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=21) Q {199,12799,51199,3276799} (by decide : 3≤2^21*5^2) hp hf
      FourLeafArithmetic.fiber2 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=18) Q {499,1999} (by decide : 3≤2^18*5^3) hp hf
      FourLeafArithmetic.fiber3 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=15) Q {1249,4999,79999,20479999} (by decide : 3≤2^15*5^4) hp hf
      FourLeafArithmetic.fiber4 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {49999,199999,799999} (by decide : 3≤2^13*5^5) hp hf
      FourLeafArithmetic.fiber5 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=11) Q {31249} (by decide : 3≤2^11*5^6) hp hf
      FourLeafArithmetic.fiber6 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=9) Q {1249999,4999999,19999999} (by decide : 3≤2^9*5^7) hp hf
      FourLeafArithmetic.fiber7 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {3124999,12499999} (by decide : 3≤2^8*5^8) hp hf
      FourLeafArithmetic.fiber8 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {7812499} (by decide : 3≤2^6*5^9) hp hf
      FourLeafArithmetic.fiber9 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {78124999} (by decide : 3≤2^4*5^10) hp hf
      FourLeafArithmetic.fiber10 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q ∅ (by decide : 3≤2^3*5^11) hp hf
      FourLeafArithmetic.fiber11 (by decide)
    exact h.trans (by decide +kernel)
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 12 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem forced {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 16≤a) (he : 7≤e) (used : ∀p∈P, ¬3∣p+1) (hval : e%8=4) : 487∈P := by
  classical
  by_contra absent
  obtain ⟨follows,_,uniq,_,_,_,from5,used5⟩ := facts hP (hK5 e) E
  have h313 : 313∣1+5^e := (by decide : 313∣1+5^4).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) hval)
  have h313P := from5 313 (by decide) (by decide) (by decide) h313
  have h157 := follows 157 (by decide) (by decide) (by decide) 313 h313P (by decide)
  obtain ⟨h103,_,own13,own19⟩ := SpentThreeStructural.distinct_parents hP E (by omega) (by omega) used
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have residue (p : ℕ) (hp : p∈P) : p=3 ∨ p%6=1 := by
    by_cases eq : p=3
    · exact Or.inl eq
    · have pr := (hP p hp).1
      have po := Nat.odd_iff.mp (pr.odd_of_ne_two (hP p hp).2)
      have np : ¬3∣p := fun d => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
      have ns := used p hp
      have p3 : p%3=1 := by
        rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with x|x|x
        · exact (np (Nat.dvd_of_mod_eq_zero x)).elim
        · exact x
        · exact (ns (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,x]))).elim
      have code : ∀i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
      exact Or.inr (code ⟨p%6,Nat.mod_lt _ (by decide)⟩
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)])
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣6)]))
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨fun h => absent (h ▸ hp), used p hp, used5 313 (by decide) (by decide) (by decide) h313 p hp,
      fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
      own13 p hp,own19 p hp,
      fun hd => uniq 79 (by decide) (by decide) (by decide) p hp 157 h157 hd (by decide),
      fun hd => uniq 157 (by decide) (by decide) (by decide) p hp 313 h313P hd (by decide),
      filter_of_prime (hP p hp).1⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) (hP p hp).1.two_le (residue p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := fixed_slice (K:=30) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^30*1)
    (fun p hh => (hP p (hmP p hh)).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hP p (hmP p hh)).1.two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) FourLeafArithmetic.fiber0 (by decide)
  have hmBound : ∏p∈M,W p ≤ 709924900947015768179001689513132032/404045394412436964047604053605902075 := hM.trans (by decide +kernel)
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hmBound hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num)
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
  norm_num at z

end FourModEight487

namespace FourModEight487
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option maxRecDepth 10000 in
theorem odd_two_at_least_seventeen {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) : 17 ≤ a := by
  by_contra! ha'
  have lo := SpentThreeAnchor.odd_two_at_least_eleven hP E ha
  have odda := Nat.odd_iff.mp ha
  obtain ⟨follows,from2,_,used,_,_,_,_⟩ := facts hP (hK5 e) E
  have h3 := three_dvd_two_pow_add_one odda
  have none3 := used 3 (by decide) (by decide) (by decide) h3
  obtain h|h|h : a=11 ∨ a=13 ∨ a=15 := by omega
  · subst a
    exact none3 683 (from2 683 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · subst a
    have hp := from2 2731 (by norm_num) (by decide) (by decide) (by decide)
    exact none3 683 (follows 683 (by norm_num) (by decide) (by decide) 2731 hp (by decide)) (by decide)
  · subst a
    exact S_sq hP (hK5 e) E Nat.prime_three (by decide) (by decide)
      ((((by decide : 3*3∣2^15+1)).mul_right _).mul_right _)

end FourModEight487

namespace FourSourceBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private structure Entry where
  prime : ℕ
  weight : ℚ
  cutoff : ℕ

private def rows : List Entry := [
  ⟨3,4/3,2⟩,
  ⟨7,12800128/10299897,24⟩,
  ⟨13,11200112/10299897,207⟩,
  ⟨19,107200/97719,49⟩,
  ⟨31,51200512/48699513,110⟩,
  ⟨37,101840/97719,137⟩,
  ⟨61,49600496/48699513,966⟩,
  ⟨73,99160/97719,1937⟩,
  ⟨79,320/313,210⟩,
  ⟨103,10400104/10299897,100000⟩,
  ⟨127,22016/21831,3360⟩,
  ⟨157,316/313,627⟩,
  ⟨199,160000/158787,770⟩,
  ⟨313,314/313,2⟩,
  ⟨397,159200/158787,24430⟩,
  ⟨487,48800488/48699513,100000⟩,
  ⟨499,592000/589923,1323⟩,
  ⟨823,15244/15225,60901⟩,
  ⟨997,590816/589923,3921⟩,
  ⟨1249,312500/312231,32868⟩,
  ⟨1279,1638400/1636119,3270⟩,
  ⟨1459,97820/97719,5750⟩,
  ⟨1951,7808/7803,15607⟩,
  ⟨1993,590224/589923,235971⟩,
  ⟨1999,128000/127923,19682⟩,
  ⟨2503,641024/640731,34636⟩,
  ⟨2539,21844/21831,9925⟩,
  ⟨2557,1637120/1636119,9066⟩,
  ⟨2917,97753/97719,390877⟩,
  ⟨3049,780800/780483,25591⟩,
  ⟨4999,19375/19371,309937⟩,
  ⟨5077,109177/109155,436621⟩,
  ⟨5113,1636480/1636119,79812⟩,
  ⟨5119,235520/235473,470947⟩,
  ⟨8191,262144/262095,30836⟩,
  ⟨12703,158800/158787,635149⟩,
  ⟨12799,160000/159987,639949⟩,
  ⟨15991,127936/127923,51171⟩,
  ⟨16381,262112/262095,524191⟩,
  ⟨20023,640768/640731,256294⟩,
  ⟨20479,204800/204789,409579⟩,
  ⟨24391,780544/780483,53828⟩,
  ⟨24979,312250/312231,96073⟩,
  ⟨31249,625000/624969,113632⟩,
  ⟨31981,127928/127923,255847⟩,
  ⟨40903,1636160/1636119,3272239⟩,
  ⟨41149,4115000/4114887,633061⟩,
  ⟨48781,780512/780483,120076⟩,
  ⟨49957,624475/624462,2497849⟩,
  ⟨49999,500000/499989,999979⟩,
  ⟨51199,8192000/8191719,135402⟩,
  ⟨62497,624980/624969,1249939⟩,
  ⟨65839,658400/658389,1316779⟩,
  ⟨97561,780496/780483,312195⟩,
  ⟨102397,8191840/8191719,399598⟩,
  ⟨131071,2097152/2097135,4194271⟩,
  ⟨147481,589928/589923,1179847⟩,
  ⟨160183,640736/640731,1281463⟩,
  ⟨195121,780488/780483,1560967⟩,
  ⟨204793,8191760/8191719,16383439⟩,
  ⟨215857,2158580/2158569,4317139⟩,
  ⟨327619,262096/262095,2620951⟩,
  ⟨329191,4114900/4114887,16459549⟩
]

private def weight (p : ℕ) : List Entry → ℚ
  | [] => B p
  | r::rs => if r.prime=p then r.weight else weight p rs

private def W (p : ℕ) : ℚ := weight p rows

private theorem weight_cases (p : ℕ) (lst : List Entry) :
    weight p lst = B p ∨ ∃r∈lst,r.prime=p ∧ weight p lst=r.weight := by
  induction lst with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    by_cases he : r.prime=p
    · exact Or.inr ⟨r,by simp,he,by simp [weight,he]⟩
    · rw [weight,if_neg he]
      rcases ih with h | ⟨s,hs,eq,w⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,eq,w⟩

private def modulus : ℕ := 12651392798651664434380575549701392581527890727474832844667848880665

private abbrev PrimeFilter (p : ℕ) := 2≤p ∧ (p.Coprime modulus ∨ (p≤1039 ∧ p.Prime))

set_option maxRecDepth 10000 in
private theorem filter_of_prime {p : ℕ} (hp : p.Prime) : PrimeFilter p := by
  refine ⟨hp.two_le,?_⟩
  by_cases d : p∣modulus
  · exact Or.inr ⟨hp.dvd_factorial.mp (d.trans (by decide +kernel : modulus∣Nat.factorial 1039)),hp⟩
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr d)

private abbrev Good (p : ℕ) := ¬3∣p+1 ∧ ¬313∣p+1 ∧ ¬11∣p+1 ∧
  (103∣p+1 → 100000≤p) ∧ (487∣p+1 → 100000≤p) ∧
  (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (61∣p+1 → p=487) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧ PrimeFilter p

private abbrev OneStep (r : Entry) (j : ℕ) :=
  let p := r.prime*(6*j+2)-1
  Good p → (1+1/(r.prime:ℚ))*W p ≤ r.weight

private def stepCheck (r : Entry) : Bool :=
  (List.range ((r.cutoff/r.prime)/6+1)).all (fun j => decide (OneStep r j))

private abbrev RowOK (r : Entry) := 2≤r.prime ∧ 1+1/(r.prime:ℚ) ≤ r.weight ∧
  r.weight ≤ B r.prime ∧
  ((r.prime=3 ∨ r.prime=313) ∨ (r.prime%6=1 ∧ 2≤r.cutoff ∧ (1+1/(r.prime:ℚ))*B r.cutoff ≤ r.weight ∧
    stepCheck r=true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid (r : Entry) (hr : r ∈ rows) : RowOK r := by
  have all : rows.all (fun x => decide (RowOK x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r hr)

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  rcases weight_cases p rows with h | ⟨r,hr,eq,h⟩
  · change 1+1/(p:ℚ)≤weight p rows ∧ weight p rows≤B p
    rw [h]
    exact ⟨one_add_le_B hp,le_rfl⟩
  · change 1+1/(p:ℚ)≤weight p rows ∧ weight p rows≤B p
    rw [h,←eq]
    exact ⟨(valid r hr).2.1,(valid r hr).2.2.1⟩

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h := (wf hp).1
  have z : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem step {p c : ℕ} (good : Good p) (p2 : 2≤p) (res : p=3 ∨ p%6=1)
    (hd : c∣p+1) (hsp : W c≠B c) :
    (1+1/(c:ℚ))*W p ≤ W c := by
  rcases weight_cases c rows with h | ⟨r,hr,eq,h⟩
  · exact (hsp h).elim
  have ch : W c=r.weight := h
  rw [ch,←eq]
  rw [←eq] at hd
  rcases (valid r hr).2.2.2 with h3 | ⟨c6,cap,large,small⟩
  · rcases h3 with h3 | h313
    · exact (good.1 (h3 ▸ hd)).elim
    · exact (good.2.1 (h313 ▸ hd)).elim
  · have p6 : p%6=1 := res.resolve_left (by
      rintro rfl
      have ub := Nat.le_of_dvd (by decide : 0<3+1) hd
      have lb := (valid r hr).1
      omega)
    by_cases hl : r.cutoff≤p
    · exact (mul_le_mul_of_nonneg_left ((wf p2).2.trans (B_anti cap hl)) (by positivity)).trans large
    · obtain ⟨k,eqp⟩ := hd
      have kcap : k ≤ r.cutoff/r.prime := (Nat.le_div_iff_mul_le (by have := (valid r hr).1; omega)).mpr
        (by rw [mul_comm]; omega)
      have km : k%6=2 := calc
        k%6 = (r.prime*k)%6 := by rw [Nat.mul_mod,c6]; simp
        _ = (p+1)%6 := by rw [eqp]
        _ = 2 := by omega
      have rep : 6*(k/6)+2=k := by omega
      have point : r.prime*k-1=p := by omega
      have checked := of_decide_eq_true (List.all_eq_true.mp small (k/6) (List.mem_range.mpr (by omega)))
      change Good (r.prime*(6*(k/6)+2)-1) →
        (1+1/(r.prime:ℚ))*W (r.prime*(6*(k/6)+2)-1) ≤ r.weight at checked
      rw [rep,point] at checked
      exact checked good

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
set_option maxRecDepth 100000 in
private theorem smooth : Bound 1 ((3052264960862033605791280686694400000000000/2716905224760028025016695343917390446188339)*(((9007199254740992000000000000000/8937874746942428668940736036111)*(((1241513984000000000/1236413895852016071)*(((25395200000000000000000000000/25367462287791777369056293299)*(((256000000000000000000000/255991148077489853200011)*(((10000000000000/9999503375031)*(((312500000000000000000000000/312499328125295312466875001)*(((488281250000000000000/488280849609432812499)*(((244140625000000/244140558593751)*(((3051757812500000/3051757695312501)*(((195312500/195312499)*(244140625/244140622)))))))))))))))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=24) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^24*5^1) hp hf
      FourLeafArithmetic.fiber1 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=21) Q {199,12799,51199,3276799} (by decide : 3≤2^21*5^2) hp hf
      FourLeafArithmetic.fiber2 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=18) Q {499,1999} (by decide : 3≤2^18*5^3) hp hf
      FourLeafArithmetic.fiber3 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=15) Q {1249,4999,79999,20479999} (by decide : 3≤2^15*5^4) hp hf
      FourLeafArithmetic.fiber4 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {49999,199999,799999} (by decide : 3≤2^13*5^5) hp hf
      FourLeafArithmetic.fiber5 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=11) Q {31249} (by decide : 3≤2^11*5^6) hp hf
      FourLeafArithmetic.fiber6 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=9) Q {1249999,4999999,19999999} (by decide : 3≤2^9*5^7) hp hf
      FourLeafArithmetic.fiber7 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {3124999,12499999} (by decide : 3≤2^8*5^8) hp hf
      FourLeafArithmetic.fiber8 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {7812499} (by decide : 3≤2^6*5^9) hp hf
      FourLeafArithmetic.fiber9 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {78124999} (by decide : 3≤2^4*5^10) hp hf
      FourLeafArithmetic.fiber10 (by decide)
    exact h.trans (by decide +kernel)
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q ∅ (by decide : 3≤2^3*5^11) hp hf
      FourLeafArithmetic.fiber11 (by decide)
    exact h.trans (by decide +kernel)
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 12 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bounded {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 17≤a) (he : 12≤e) (used : ∀p∈P, ¬3∣p+1) (hval : e%8=4) :
    ∃p∈P, p<100000 ∧ (103∣p+1 ∨ 487∣p+1) := by
  classical
  by_contra absent
  have h487 := FourModEight487.forced hP E (by omega) (by omega) used hval
  have limit (p : ℕ) (hp : p∈P) (hd : 103∣p+1 ∨ 487∣p+1) : 100000≤p := by
    by_contra! sm
    exact absent ⟨p,hp,sm,hd⟩
  obtain ⟨follows,_,uniq,_,_,_,from5,used5⟩ := facts hP (hK5 e) E
  have h313 : 313∣1+5^e := (by decide : 313∣1+5^4).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) hval)
  have h313P := from5 313 (by decide) (by decide) (by decide) h313
  have h157 := follows 157 (by decide) (by decide) (by decide) 313 h313P (by decide)
  obtain ⟨h103,_,own13,own19⟩ := SpentThreeStructural.distinct_parents hP E (by omega) (by omega) used
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have residue (p : ℕ) (hp : p∈P) : p=3 ∨ p%6=1 := by
    by_cases eq : p=3
    · exact Or.inl eq
    · have pr := (hP p hp).1
      have po := Nat.odd_iff.mp (pr.odd_of_ne_two (hP p hp).2)
      have np : ¬3∣p := fun d => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
      have ns := used p hp
      have p3 : p%3=1 := by
        rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with x|x|x
        · exact (np (Nat.dvd_of_mod_eq_zero x)).elim
        · exact x
        · exact (ns (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,x]))).elim
      have code : ∀i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
      exact Or.inr (code ⟨p%6,Nat.mod_lt _ (by decide)⟩
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)])
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣6)]))
  have good (p : ℕ) (hp : p∈P) : Good p :=
    ⟨used p hp, used5 313 (by decide) (by decide) (by decide) h313 p hp,
      fun hd => used 11 (follows 11 (by decide) (by decide) (by decide) p hp hd) (by decide),
      fun hd => limit p hp (.inl hd), fun hd => limit p hp (.inr hd),
      fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
      own13 p hp,own19 p hp,
      fun hd => uniq 61 (by decide) (by decide) (by decide) p hp 487 h487 hd (by decide),
      fun hd => uniq 79 (by decide) (by decide) (by decide) p hp 157 h157 hd (by decide),
      fun hd => uniq 157 (by decide) (by decide) (by decide) p hp 313 h313P hd (by decide),
      filter_of_prime (hP p hp).1⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
    (fun p hp => wf (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) (hP p hp).1.two_le (residue p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := fixed_slice (K:=30) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^30*1)
    (fun p hh => (hP p (hmP p hh)).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hP p (hmP p hh)).1.two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) FourLeafArithmetic.fiber0 (by decide)
  have hmBound : ∏p∈M,W p ≤ 4465464606292456089405432743719767829964128256/2541239793926728908694075727228815495887521925 := hM.trans (by decide +kernel)
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hmBound hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num)
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 131073/131072 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^17) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 244140626/244140625 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num at z

end FourSourceBound

namespace FourSourceBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def ten : Finset ℕ := {823,7621,9739,13183,15583,20599,26161,36037,38959,40993}
private def candidates : List ℕ := [823,2677,7621,9739,10093,10711,11329,13183,14419,15583,16273,17509,18127,20599,22453,23071,23689,26161,27271,27397,29251,31723,32341,33577,36037,38959,39139,40993,41611,44701,45319,47791,48409,50263,50647,53353,53569,55207,56443,57679,63241,65257,65713,66949,67567,70039,70657,76837,78691,79309,79867,81163,84871,85711,87961,93523,94477,97231,97849,98467]
private def blocked : Finset ℕ := {11,17,23,29,41,47,59,67,71,97,101,109,137,163,191,197,227,239,307,373}
private def filterMod : ℕ := 1195229717710196329999146438460530107574555187296753755
private abbrev PrimeCheck (p : ℕ) := p.Coprime filterMod ∨ (p≤283 ∧ p.Prime)

set_option maxRecDepth 10000 in
private theorem checkPrime {p : ℕ} (hp : p.Prime) : PrimeCheck p := by
  by_cases d : p∣filterMod
  · exact Or.inr ⟨hp.dvd_factorial.mp (d.trans (by decide +kernel : filterMod∣Nat.factorial 283)),hp⟩
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr d)

private theorem six {p : ℕ} (hp : p.Prime) (oddp : p≠2) (hn3 : ¬3∣p+1) (ne : p≠3) :
    p%6=1 := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two oddp)
  have np : ¬3∣p := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm
  have p3 : p%3=1 := by
    rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with x|x|x
    · exact (np (Nat.dvd_of_mod_eq_zero x)).elim
    · exact x
    · exact (hn3 (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,x]))).elim
  have check : ∀i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  exact check ⟨p%6,Nat.mod_lt _ (by decide)⟩
    (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)])
    (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣6)])

private theorem walk {c p : ℕ} (hc : 0<c) (cm : c%6=1) (pm : p%6=1)
    (hp : p.Prime) (hd : c∣p+1) (sm : p<100000)
    (checked : ∀i : Fin (100000/c/6+1),PrimeCheck (c*(6*i.val+2)-1) →
      c*(6*i.val+2)-1 ∈ candidates) : p∈candidates := by
  obtain ⟨k,hk⟩ := hd
  have kcap : k≤100000/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; omega)
  have km : k%6=2 := calc
    k%6 = (c*k)%6 := by rw [Nat.mul_mod,cm]; simp
    _ = (p+1)%6 := by rw [hk]
    _ = 2 := by omega
  have e : c*(6*(k/6)+2)-1=p := by rw [show 6*(k/6)+2=k by omega]; omega
  have r := checked ⟨k/6,by omega⟩
  change PrimeCheck (c*(6*(k/6)+2)-1) → c*(6*(k/6)+2)-1∈candidates at r
  rw [e] at r
  exact r (checkPrime hp)

private abbrev Compatible (p : ℕ) :=
  (∀ d∈blocked, ¬d∣p+1) ∧ ¬7*7∣p+1 ∧ ¬103*103∣p+1 ∧
  (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (61∣p+1 → p=487) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313)

set_option maxRecDepth 10000 in
private theorem sift {p : ℕ} (hp : p∈candidates) (hc : Compatible p) : p∈ten := by
  have h : candidates.all (fun q => decide (Compatible q → q∈ten)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp h p hp)) hc

set_option maxRecDepth 10000 in
theorem ten_forced {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 17≤a) (he : 12≤e) (used : ∀p∈P, ¬3∣p+1) (hval : e%8=4) :
    ∃p∈P,p∈ten := by
  classical
  obtain ⟨p,hp,sm,hd⟩ := bounded hP E ha he used hval
  have q6 := six (hP p hp).1 (hP p hp).2 (used p hp) (by
    intro ph
    rw [ph] at hd
    exact (by decide : ¬(103∣3+1 ∨ 487∣3+1)) hd)
  have candidate : p∈candidates := by
    rcases hd with h | h
    · exact walk (by decide : 0<103) (by decide) q6 (hP p hp).1 h sm (by decide +kernel)
    · exact walk (by decide : 0<487) (by decide) q6 (hP p hp).1 h sm (by decide +kernel)
  obtain ⟨follows,_,uniq,_,_,square,from5,used5⟩ := facts hP (hK5 e) E
  have h487 := FourModEight487.forced hP E (by omega) (by omega) used hval
  have h313 : 313∣1+5^e := (by decide : 313∣1+5^4).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) hval)
  have h313P := from5 313 (by decide) (by decide) (by decide) h313
  have h157 := follows 157 (by decide) (by decide) (by decide) 313 h313P (by decide)
  obtain ⟨h103,h37,own13,own19⟩ := SpentThreeStructural.distinct_parents hP E (by omega) (by omega) used
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have own7 (x : ℕ) (hx : x∈P) (dx : 7∣x+1) := uniq 7 (by decide) (by decide) (by decide) x hx 13 h13 dx (by decide)
  have b11 : 11∉P := fun h => used 11 h (by decide)
  have b17 : 17∉P := fun h => used 17 h (by decide)
  have b23 : 23∉P := fun h => used 23 h (by decide)
  have b29 : 29∉P := fun h => used 29 h (by decide)
  have b41 : 41∉P := fun h => used 41 h (by decide)
  have b47 : 47∉P := fun h => used 47 h (by decide)
  have b59 : 59∉P := fun h => used 59 h (by decide)
  have b67 : 67∉P := fun h => b17 (follows 17 (by norm_num) (by decide) (by decide) 67 h (by decide))
  have b71 : 71∉P := fun h => used 71 h (by decide)
  have b97 : 97∉P := fun h => square 7 (by decide) (by decide) (by decide) 97 h (by decide)
  have b101 : 101∉P := fun h => used 101 h (by decide)
  have b109 : 109∉P := fun h => b11 (follows 11 (by norm_num) (by decide) (by decide) 109 h (by decide))
  have b137 : 137∉P := fun h => used 137 h (by decide)
  have b163 : 163∉P := fun h => b41 (follows 41 (by norm_num) (by decide) (by decide) 163 h (by decide))
  have b191 : 191∉P := fun h => used 191 h (by decide)
  have b197 : 197∉P := fun h => used 197 h (by decide)
  have b227 : 227∉P := fun h => used 227 h (by decide)
  have b239 : 239∉P := fun h => used 239 h (by decide)
  have b307 : 307∉P := fun h => (by decide : 307≠13) (own7 307 h (by decide))
  have b373 : 373∉P := fun h => b11 (follows 11 (by norm_num) (by decide) (by decide) 373 h (by decide))
  have forbid (d : ℕ) (hd : d∈blocked) : d∉P := by
    simp only [blocked,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have specs : ∀d∈blocked,d.Prime ∧ d≠2 ∧ d∉({5}:Finset ℕ) := by decide +kernel
  have good : Compatible p :=
    ⟨fun d hd dv => forbid d hd (follows d (specs d hd).1 (specs d hd).2.1 (specs d hd).2.2 p hp dv),
     square 7 (by decide) (by decide) (by decide) p hp,
     square 103 (by decide) (by decide) (by decide) p hp,
     own7 p hp,own13 p hp,own19 p hp,
     fun h => uniq 61 (by decide) (by decide) (by decide) p hp 487 h487 h (by decide),
     fun h => uniq 79 (by decide) (by decide) (by decide) p hp 157 h157 h (by decide),
     fun h => uniq 157 (by decide) (by decide) (by decide) p hp 313 h313P h (by decide)⟩
  exact ⟨p,hp,sift candidate good⟩

end FourSourceBound

namespace FourSparse
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

private structure Entry where
  prime : ℕ
  weight : ℚ
  cutoff : ℕ

private def rows (v : Fin 4) : List Entry := if v.val=0 then [
  ⟨3,4/3,2⟩,
  ⟨7,2368/1905,24⟩,
  ⟨13,2072/1905,202⟩,
  ⟨19,412/381,75⟩,
  ⟨31,256/243,99⟩,
  ⟨37,1957/1905,7621⟩,
  ⟨61,248/243,487⟩,
  ⟨79,320/313,210⟩,
  ⟨103,1924/1905,7621⟩,
  ⟨127,1280/1269,2539⟩,
  ⟨157,316/313,627⟩,
  ⟨313,314/313,2⟩,
  ⟨7621,3811/3810,15241⟩
] else if v.val=1 then [
  ⟨3,4/3,2⟩,
  ⟨7,512/411,24⟩,
  ⟨13,448/411,166⟩,
  ⟨19,9740/9009,75⟩,
  ⟨31,9472/9009,109⟩,
  ⟨37,9253/9009,36037⟩,
  ⟨61,9176/9009,950⟩,
  ⟨79,320/313,210⟩,
  ⟨103,416/411,823⟩,
  ⟨127,1280/1269,2539⟩,
  ⟨157,316/313,627⟩,
  ⟨313,314/313,2⟩,
  ⟨487,9028/9009,36037⟩,
  ⟨36037,18019/18018,72073⟩
] else if v.val=2 then [
  ⟨3,4/3,2⟩,
  ⟨7,1120768/901845,24⟩,
  ⟨13,140096/128835,207⟩,
  ⟨19,800/729,49⟩,
  ⟨31,5120/4869,109⟩,
  ⟨37,760/729,134⟩,
  ⟨61,4960/4869,887⟩,
  ⟨73,740/729,1459⟩,
  ⟨79,320/313,210⟩,
  ⟨103,910624/901845,78423⟩,
  ⟨127,1280/1269,2539⟩,
  ⟨157,316/313,627⟩,
  ⟨199,181280/180369,78423⟩,
  ⟨313,314/313,2⟩,
  ⟨487,4880/4869,9739⟩,
  ⟨1249,12500/12489,24979⟩,
  ⟨40993,901868/901845,1803691⟩
] else [
  ⟨3,4/3,2⟩,
  ⟨7,2032/1635,24⟩,
  ⟨13,1778/1635,206⟩,
  ⟨19,70400/64173,49⟩,
  ⟨31,5120/4869,109⟩,
  ⟨37,66880/64173,137⟩,
  ⟨61,4960/4869,887⟩,
  ⟨73,65120/64173,1917⟩,
  ⟨79,320/313,210⟩,
  ⟨103,1651/1635,26161⟩,
  ⟨127,1648/1635,26161⟩,
  ⟨157,316/313,627⟩,
  ⟨199,6400/6351,749⟩,
  ⟨313,314/313,2⟩,
  ⟨397,6368/6351,12703⟩,
  ⟨487,4880/4869,9739⟩,
  ⟨499,8800/8769,1310⟩,
  ⟨997,43912/43845,3814⟩,
  ⟨1249,12500/12489,24979⟩,
  ⟨1279,20480/20451,3148⟩,
  ⟨1459,64240/64173,5582⟩,
  ⟨1993,43868/43845,87691⟩,
  ⟨1999,1600/1599,15991⟩,
  ⟨2557,20464/20451,8182⟩,
  ⟨2917,64196/64173,128347⟩,
  ⟨4999,290000/289941,579883⟩,
  ⟨5113,20456/20451,40903⟩,
  ⟨5119,235520/235473,470947⟩,
  ⟨8191,163840/163809,29785⟩,
  ⟨12799,160000/159987,639949⟩,
  ⟨16381,163820/163809,327619⟩,
  ⟨26161,13081/13080,52321⟩
]

private def anchor (v : Fin 4) : ℕ := if v.val=0 then 7621 else if v.val=1 then 36037 else if v.val=2 then 40993 else 26161
private def lhs (v : Fin 4) : ℕ := if v.val=0 then 37 else if v.val=1 then 37 else if v.val=2 then 103 else 103
private def rhs (v : Fin 4) : ℕ := if v.val=0 then 103 else if v.val=1 then 487 else if v.val=2 then 199 else 127
private def mCap (v : Fin 4) : ℚ := if v.val=0 then 23451536104222243927689009299456/13312188992345790527979585903225 else if v.val=1 then 187612288833777951421512074395648/106479653650820920130389995451185 else if v.val=2 then 44398194622393506558020533065089024/25255146554894256429123400641787215 else 4145534375396367200244593657380864/2359802930657837109333079603865985
private def zCap1 (v : Fin 4) : ℚ := if v.val=0 then 2490387188406136099894722560000000/2247949276342811875295062313370453 else if v.val=1 then 58874687415232440808190771200000000/53154265172106016232370646669696617 else if v.val=2 then 4835703278458516698824704000000000/4301194284655931383438583796448977 else 1252795319756804838197913714688000000000/1115060407895454447325425114049958218527
private def zCap2 (v : Fin 4) : ℚ := if v.val=0 then 703687441776640000000000/696514055358332625004899 else if v.val=1 then 703687441776640000000000/696514055358332625004899 else if v.val=2 then 1275644594452692992000000000/1268985289403304012520289169 else 1125899906842624000000000000/1117144592041639603107903363
private def zCap3 (v : Fin 4) : ℚ := if v.val=0 then 4096000000000/4075536135249 else if v.val=1 then 4096000000000/4075536135249 else if v.val=2 then 4096000000000/4075536135249 else 230686720000000/229730388282369
private def zCap4 (v : Fin 4) : ℚ := if v.val=0 then 409600000000000000000000/408770762779395099622539 else if v.val=1 then 409600000000000000000000/408770762779395099622539 else if v.val=2 then 131072000000000000000000000/130900975803893984594509989 else 15204352000000000000000000000/15187498929794648174196406851
private def zCap5 (v : Fin 4) : ℚ := if v.val=0 then 12800000000000000000000/12799327006772486675001 else if v.val=1 then 12800000000000000000000/12799327006772486675001 else if v.val=2 then 12800000000000000000000/12799327006772486675001 else 12800000000000000000000/12799327006772486675001
private def zCap6 (v : Fin 4) : ℚ := if v.val=0 then 31250000000/31247998047 else if v.val=1 then 31250000000/31247998047 else if v.val=2 then 31250000000/31247998047 else 31250000000/31247998047
private def zCap7 (v : Fin 4) : ℚ := if v.val=0 then 312500000000000000000000000/312499328125295312466875001 else if v.val=1 then 312500000000000000000000000/312499328125295312466875001 else if v.val=2 then 312500000000000000000000000/312499328125295312466875001 else 312500000000000000000000000/312499328125295312466875001
private def zCap8 (v : Fin 4) : ℚ := if v.val=0 then 488281250000000000000/488280849609432812499 else if v.val=1 then 488281250000000000000/488280849609432812499 else if v.val=2 then 488281250000000000000/488280849609432812499 else 488281250000000000000/488280849609432812499
private def zCap9 (v : Fin 4) : ℚ := if v.val=0 then 244140625000000/244140558593751 else if v.val=1 then 244140625000000/244140558593751 else if v.val=2 then 244140625000000/244140558593751 else 244140625000000/244140558593751
private def zCap10 (v : Fin 4) : ℚ := if v.val=0 then 3051757812500000/3051757695312501 else if v.val=1 then 3051757812500000/3051757695312501 else if v.val=2 then 3051757812500000/3051757695312501 else 3051757812500000/3051757695312501
private def zCap11 (v : Fin 4) : ℚ := if v.val=0 then 195312500/195312499 else if v.val=1 then 195312500/195312499 else if v.val=2 then 195312500/195312499 else 195312500/195312499

private def weight (p : ℕ) : List Entry → ℚ
  | [] => B p
  | r::rs => if r.prime=p then r.weight else weight p rs

private def W (v : Fin 4) (p : ℕ) : ℚ := weight p (rows v)

private theorem weight_cases (p : ℕ) (lst : List Entry) :
    weight p lst = B p ∨ ∃r∈lst,r.prime=p ∧ weight p lst=r.weight := by
  induction lst with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    by_cases he : r.prime=p
    · exact Or.inr ⟨r,by simp,he,by simp [weight,he]⟩
    · rw [weight,if_neg he]
      rcases ih with h | ⟨s,hs,eq,w⟩
      · exact Or.inl h
      · exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,eq,w⟩

private def modulus : ℕ := 1878099705448717421319881605314736795

private abbrev PrimeFilter (p : ℕ) := 2≤p ∧ (p.Coprime modulus ∨ (p≤587 ∧ p.Prime))

set_option maxRecDepth 10000 in
private theorem filter_of_prime {p : ℕ} (hp : p.Prime) : PrimeFilter p := by
  refine ⟨hp.two_le,?_⟩
  by_cases d : p∣modulus
  · exact Or.inr ⟨hp.dvd_factorial.mp (d.trans (by decide +kernel : modulus∣Nat.factorial 587)),hp⟩
  · exact Or.inl (hp.coprime_iff_not_dvd.mpr d)

private abbrev Good (v : Fin 4) (p : ℕ) := ¬3∣p+1 ∧ ¬313∣p+1 ∧
  (7∣p+1 → p=13) ∧ (13∣p+1 → p=103) ∧ (19∣p+1 → p=37) ∧
  (31∣p+1 → p=61) ∧ (61∣p+1 → p=487) ∧ (79∣p+1 → p=157) ∧ (157∣p+1 → p=313) ∧
  (lhs v ∣ p+1 → p=anchor v) ∧ (rhs v ∣ p+1 → p=anchor v) ∧ PrimeFilter p

variable {v : Fin 4}

private abbrev OneStep (v : Fin 4) (r : Entry) (j : ℕ) :=
  let p := r.prime*(6*j+2)-1
  (Good v) p → (1+1/(r.prime:ℚ))*(W v) p ≤ r.weight

private def stepCheck (v : Fin 4) (r : Entry) : Bool :=
  (List.range ((r.cutoff/r.prime)/6+1)).all (fun j => decide (OneStep v r j))

private abbrev RowOK (v : Fin 4) (r : Entry) := 2≤r.prime ∧ 1+1/(r.prime:ℚ) ≤ r.weight ∧
  r.weight ≤ B r.prime ∧
  ((r.prime=3 ∨ r.prime=313) ∨ (r.prime%6=1 ∧ 2≤r.cutoff ∧ (1+1/(r.prime:ℚ))*B r.cutoff ≤ r.weight ∧
    stepCheck v r=true))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem valid (r : Entry) (hr : r ∈ (rows v)) : RowOK v r := by
  have all : (rows v).all (fun x => decide (RowOK v x)) = true := by fin_cases v <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all r hr)

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤(W v) p ∧ (W v) p≤B p := by
  rcases weight_cases p (rows v) with h | ⟨r,hr,eq,h⟩
  · change 1+1/(p:ℚ)≤weight p (rows v) ∧ weight p (rows v)≤B p
    rw [h]
    exact ⟨one_add_le_B hp,le_rfl⟩
  · change 1+1/(p:ℚ)≤weight p (rows v) ∧ weight p (rows v)≤B p
    rw [h,←eq]
    exact ⟨(valid r hr).2.1,(valid r hr).2.2.1⟩

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤(W v) p := by
  have h := (wf (v:=v) hp).1
  have z : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem step {p c : ℕ} (good : (Good v) p) (p2 : 2≤p) (res : p=3 ∨ p%6=1)
    (hd : c∣p+1) (hsp : (W v) c≠B c) :
    (1+1/(c:ℚ))*(W v) p ≤ (W v) c := by
  rcases weight_cases c (rows v) with h | ⟨r,hr,eq,h⟩
  · exact (hsp h).elim
  have ch : (W v) c=r.weight := h
  rw [ch,←eq]
  rw [←eq] at hd
  rcases (valid r hr).2.2.2 with h3 | ⟨c6,cap,large,small⟩
  · rcases h3 with h3 | h313
    · exact (good.1 (h3 ▸ hd)).elim
    · exact (good.2.1 (h313 ▸ hd)).elim
  · have p6 : p%6=1 := res.resolve_left (by
      rintro rfl
      have ub := Nat.le_of_dvd (by decide : 0<3+1) hd
      have lb := (valid r hr).1
      omega)
    by_cases hl : r.cutoff≤p
    · exact (mul_le_mul_of_nonneg_left ((wf (v:=v) p2).2.trans (B_anti cap hl)) (by positivity)).trans large
    · obtain ⟨k,eqp⟩ := hd
      have kcap : k ≤ r.cutoff/r.prime := (Nat.le_div_iff_mul_le (by have := (valid r hr).1; omega)).mpr
        (by rw [mul_comm]; omega)
      have km : k%6=2 := calc
        k%6 = (r.prime*k)%6 := by rw [Nat.mul_mod,c6]; simp
        _ = (p+1)%6 := by rw [eqp]
        _ = 2 := by omega
      have rep : 6*(k/6)+2=k := by omega
      have point : r.prime*k-1=p := by omega
      have checked := of_decide_eq_true (List.all_eq_true.mp small (k/6) (List.mem_range.mpr (by omega)))
      change (Good v) (r.prime*(6*(k/6)+2)-1) →
        (1+1/(r.prime:ℚ))*(W v) (r.prime*(6*(k/6)+2)-1) ≤ r.weight at checked
      rw [rep,point] at checked
      exact checked good

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤2^K*u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,(W v) p ≤ (∏ p∈X,(W v) p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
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
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=(W v)) hsub
    (fun p hs => nonneg (v:=v) (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (v:=v) (hx2 p hp')).1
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
  have wt : (∏ p∈T,(W v) p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (v:=v) (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (v:=v) (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (v:=v) (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (v:=v) (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, (W v) p)*(∏ p ∈ Q with ¬ KP p ≤ K,(W v) p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (v : Fin 4) (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,(W v) p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,(W v) p ≤ A)
    (rest : Bound v (i+1) C) : Bound v i (A*C) := by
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
    (Finset.prod_nonneg fun p hh => nonneg (v:=v) (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,(W v) p)*(∏p ∈ Q with ¬J p=i,(W v) p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem smooth : Bound v 1 ((zCap1 v)*(((zCap2 v)*(((zCap3 v)*(((zCap4 v)*(((zCap5 v)*(((zCap6 v)*(((zCap7 v)*(((zCap8 v)*(((zCap9 v)*(((zCap10 v)*(((zCap11 v)*(244140625/244140622)))))))))))))))))))))) := by
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=24) Q {19,79,1279,5119,20479,81919,1310719} (by decide : 3≤2^24*5^1) hp hf
      FourLeafArithmetic.fiber1 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=21) Q {199,12799,51199,3276799} (by decide : 3≤2^21*5^2) hp hf
      FourLeafArithmetic.fiber2 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=18) Q {499,1999} (by decide : 3≤2^18*5^3) hp hf
      FourLeafArithmetic.fiber3 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=15) Q {1249,4999,79999,20479999} (by decide : 3≤2^15*5^4) hp hf
      FourLeafArithmetic.fiber4 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=13) Q {49999,199999,799999} (by decide : 3≤2^13*5^5) hp hf
      FourLeafArithmetic.fiber5 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=11) Q {31249} (by decide : 3≤2^11*5^6) hp hf
      FourLeafArithmetic.fiber6 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=9) Q {1249999,4999999,19999999} (by decide : 3≤2^9*5^7) hp hf
      FourLeafArithmetic.fiber7 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=8) Q {3124999,12499999} (by decide : 3≤2^8*5^8) hp hf
      FourLeafArithmetic.fiber8 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=6) Q {7812499} (by decide : 3≤2^6*5^9) hp hf
      FourLeafArithmetic.fiber9 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=4) Q {78124999} (by decide : 3≤2^4*5^10) hp hf
      FourLeafArithmetic.fiber10 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  apply merge (by fin_cases v <;> decide +kernel)
  · intro Q hp hf
    have h := fixed_slice (v:=v) (K:=3) Q ∅ (by decide : 3≤2^3*5^11) hp hf
      FourLeafArithmetic.fiber11 (by decide)
    exact h.trans (by fin_cases v <;> decide +kernel)
  intro Q hp hf
  have wt : (∏ p∈Q,(W v) p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (v:=v) (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (v:=v) (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 12 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_pivot (v : Fin 4) {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 17≤a) (he : 12≤e) (used : ∀p∈P, ¬3∣p+1) (hval : e%8=4) : anchor v∉P := by
  classical
  intro pivot
  have h487 := FourModEight487.forced hP E (by omega) (by omega) used hval
  obtain ⟨follows,_,uniq,_,_,_,from5,used5⟩ := facts hP (hK5 e) E
  have h313 : 313∣1+5^e := (by decide : 313∣1+5^4).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) hval)
  have h313P := from5 313 (by decide) (by decide) (by decide) h313
  have h157 := follows 157 (by decide) (by decide) (by decide) 313 h313P (by decide)
  obtain ⟨h103,_,own13,own19⟩ := SpentThreeStructural.distinct_parents hP E (by omega) (by omega) used
  have h13 := follows 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  have residue (p : ℕ) (hp : p∈P) : p=3 ∨ p%6=1 := by
    by_cases eq : p=3
    · exact Or.inl eq
    · have pr := (hP p hp).1
      have po := Nat.odd_iff.mp (pr.odd_of_ne_two (hP p hp).2)
      have np : ¬3∣p := fun d => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d).symm
      have ns := used p hp
      have p3 : p%3=1 := by
        rcases (show p%3=0 ∨ p%3=1 ∨ p%3=2 by omega) with x|x|x
        · exact (np (Nat.dvd_of_mod_eq_zero x)).elim
        · exact x
        · exact (ns (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,x]))).elim
      have code : ∀i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
      exact Or.inr (code ⟨p%6,Nat.mod_lt _ (by decide)⟩
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)])
        (by dsimp; rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣6)]))
  have h61 := follows 61 (by decide) (by decide) (by decide) 487 h487 (by decide)
  have leftFacts : (lhs v).Prime ∧ lhs v ≠ 2 ∧ lhs v ∉ ({5}:Finset ℕ) ∧ lhs v ∣ anchor v + 1 := by
    fin_cases v <;> decide +kernel
  have rightFacts : (rhs v).Prime ∧ rhs v ≠ 2 ∧ rhs v ∉ ({5}:Finset ℕ) ∧ rhs v ∣ anchor v + 1 := by
    fin_cases v <;> decide +kernel
  have good (p : ℕ) (hp : p∈P) : Good v p :=
    ⟨used p hp, used5 313 (by decide) (by decide) (by decide) h313 p hp,
      fun hd => uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide),
      own13 p hp,own19 p hp,
      fun hd => uniq 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide),
      fun hd => uniq 61 (by decide) (by decide) (by decide) p hp 487 h487 hd (by decide),
      fun hd => uniq 79 (by decide) (by decide) (by decide) p hp 157 h157 hd (by decide),
      fun hd => uniq 157 (by decide) (by decide) (by decide) p hp 313 h313P hd (by decide),
      fun hd => uniq (lhs v) leftFacts.1 leftFacts.2.1 leftFacts.2.2.1 p hp (anchor v) pivot hd leftFacts.2.2.2,
      fun hd => uniq (rhs v) rightFacts.1 rightFacts.2.1 rightFacts.2.2.1 p hp (anchor v) pivot hd rightFacts.2.2.2,
      filter_of_prime (hP p hp).1⟩
  have hpos (p : ℕ) (hp : p∈P) : 0<(W v) p := by
    have := (wf (v:=v) (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E (W v)
    (fun p hp => wf (v:=v) (hP p hp).1.two_le) (fun p hp _ _ hd _ hsp => step (good p hp) (hP p hp).1.two_le (residue p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := fixed_slice (v:=v) (K:=30) M {3,7,31,127,8191,131071,524287} (by decide : 3≤2^30*1)
    (fun p hh => (hP p (hmP p hh)).1) (by
      intro p hh
      obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hh).2
      refine ⟨k,?_,by simpa using hk⟩
      have hpr := (hP p (hmP p hh)).1.two_le
      by_contra! h
      have : k=0 := by omega
      rw [this,pow_zero] at hk
      omega) FourLeafArithmetic.fiber0 (by decide)
  have hmBound : ∏p∈M,(W v) p ≤ mCap v := hM.trans (by fin_cases v <;> decide +kernel)
  have hZ := smooth (v:=v) Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hmBound hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by fin_cases v <;> decide +kernel)
  change (∏ p ∈ L with ∃ k, p+1=2^k, (W v) p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, (W v) p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 131073/131072 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^17) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 244140626/244140625 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  have check : ¬ (2:ℚ) ≤ ((131073/131072)*(244140626/244140625)) * (mCap v * ((zCap1 v)*(((zCap2 v)*(((zCap3 v)*(((zCap4 v)*(((zCap5 v)*(((zCap6 v)*(((zCap7 v)*(((zCap8 v)*(((zCap9 v)*(((zCap10 v)*(((zCap11 v)*(244140625/244140622))))))))))))))))))))))) := by
    fin_cases v <;> decide +kernel
  exact check z

def six : Finset ℕ := {823,9739,13183,15583,20599,38959}

theorem six_forced {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 17≤a) (he : 12≤e) (used : ∀p∈P, ¬3∣p+1) (hval : e%8=4) :
    ∃p∈P,p∈six := by
  obtain ⟨p,hp,ht⟩ := FourSourceBound.ten_forced hP E ha he used hval
  have split : ∀x∈FourSourceBound.ten,x∈six ∨ ∃v : Fin 4,x=anchor v := by decide +kernel
  rcases split p ht with h | ⟨v,h⟩
  · exact ⟨p,hp,h⟩
  · exact (reject_pivot v hP E ha he used hval (h ▸ hp)).elim

end FourSparse

namespace FourSparse
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem period {b t m : ℕ} (h : b^t ≡ 1 [MOD m]) (k : ℕ) :
    b^k ≡ b^(k%t) [MOD m] := by
  calc
    b^k = b^(k%t)*(b^t)^(k/t) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b^(k%t)*1^(k/t) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

private theorem forbid {p b k r t u : ℕ} (pp : 1<p) (hu : 0<u)
    (root : b^t ≡ r [MOD p]) (per : r^u ≡ 1 [MOD p])
    (minus : (p-1)^2 ≡ 1 [MOD p]) (F : ℕ→Prop) (cond : F (k%u))
    (v : ∀i : Fin u,F i.val → ¬r^i.val ≡ (p-1)^(t%2) [MOD p]) :
    ¬ p∣b^k+1 := by
  intro hd
  have one : b^k+1 ≡ (p-1)+1 [MOD p] := by
    rw [show p-1+1=p by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).symm
  have h := Nat.ModEq.add_right_cancel' 1 one
  have h' : (b^t)^k ≡ (p-1)^t [MOD p] := by
    rw [←pow_mul, Nat.mul_comm t k, pow_mul]
    exact h.pow t
  have eq := ((period per k).symm.trans ((root.pow k).symm.trans h')).trans (period minus t)
  exact v ⟨k%u,Nat.mod_lt _ hu⟩ cond eq

private theorem nonthree {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : a%2=1) : a%3≠0 := by
  intro h3
  have ha6 : a%6=3 := by omega
  have d := (period (by decide : (2:ℕ)^6≡1 [MOD 9]) a).add_right 1
  rw [ha6] at d
  have h9 : 3*3 ∣ 2^a+1 := Nat.modEq_zero_iff_dvd.mp (d.trans (by decide))
  exact S_sq hP (hK5 e) E Nat.prime_three (by decide) (by decide) ((h9.mul_right _).mul_right _)

set_option maxRecDepth 10000 in
theorem six_seed_free {a e p : ℕ} (ha : a%2=1) (at3 : a%3≠0) (he : e%8=4) (hp : p∈six) :
    (¬p∣2^a+1) ∧ (¬p∣1+5^e) := by
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · exact forbid (p:=823) (b:=2) (k:=a) (r:=1) (t:=411) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun _ => True) trivial (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=823) (b:=5) (k:=e) (r:=822) (t:=137) (u:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)
  · constructor
    · exact forbid (p:=9739) (b:=2) (k:=a) (r:=2768) (t:=1082) (u:=3) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i≠0) at3 (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=9739) (b:=5) (k:=e) (r:=1) (t:=4869) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)
  · constructor
    · exact forbid (p:=13183) (b:=2) (k:=a) (r:=1) (t:=6591) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun _ => True) trivial (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=13183) (b:=5) (k:=e) (r:=13182) (t:=6591) (u:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)
  · constructor
    · exact forbid (p:=15583) (b:=2) (k:=a) (r:=1) (t:=1113) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun _ => True) trivial (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=15583) (b:=5) (k:=e) (r:=15582) (t:=7791) (u:=2) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)
  · constructor
    · exact forbid (p:=20599) (b:=2) (k:=a) (r:=1) (t:=10299) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun _ => True) trivial (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=20599) (b:=5) (k:=e) (r:=1) (t:=10299) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)
  · constructor
    · exact forbid (p:=38959) (b:=2) (k:=a) (r:=1) (t:=6493) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun _ => True) trivial (by decide +kernel)
    · simpa only [Nat.add_comm 1] using forbid (p:=38959) (b:=5) (k:=e) (r:=1) (t:=19479) (u:=1) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (fun i => i=0) (by omega) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem next_supplier {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p)
    (ha : 17≤a) (he : 12≤e) (hodd : Odd a) (hval : e%8=4) :
    ∃p∈six, p∈P ∧ ∃r∈P, 19477≤r ∧ p∣r+1 := by
  have odda := Nat.odd_iff.mp hodd
  obtain ⟨_,_,_,used,_,_,_,_⟩ := facts hP (hK5 e) E
  have none3 := used 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one odda)
  obtain ⟨p,hp,ht⟩ := six_forced hP E ha he none3 hval
  obtain ⟨p2,p5⟩ := six_seed_free odda (nonthree hP E odda) hval ht
  have d : p ∣ 2^(a+1)*5^e*∏ q∈P,q := (Finset.dvd_prod_of_mem id hp).mul_left _
  rw [←E] at d
  have pp := (hP p hp).1
  rcases pp.dvd_mul.mp d with seeds | product
  · exact ((pp.dvd_mul.mp seeds).elim p2 p5).elim
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp product
  refine ⟨p,ht,hp,r,hr,?_,hd⟩
  obtain ⟨k,hk⟩ := hd
  have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two (hP p hp).2)
  have oddr := Nat.odd_iff.mp ((hP r hr).1.odd_of_ne_two (hP r hr).2)
  have k2 : 2≤k := by
    by_contra! no
    obtain h|h : k=0 ∨ k=1 := by omega
    · rw [h,Nat.mul_zero] at hk; omega
    · rw [h,Nat.mul_one] at hk; omega
  have choices : ∀c∈six,c=823 ∨ 9739≤c := by decide +kernel
  rcases choices p ht with h | h
  · subst p
    by_contra! sm
    have kk : k<24 := by omega
    have eq : 823*k-1=r := by omega
    have test : ∀i : Fin 24,(823*i.val-1).Prime → ¬3∣(823*i.val-1)+1 → False := by
      have cert : ∀i : Fin 24, let x:=823*i.val-1
        x<2 ∨ 3∣x+1 ∨ ∃f : Fin 151,1<f.val ∧ f.val<x ∧ x%f.val=0 := by decide +kernel
      intro i pri three
      rcases cert i with h|h|⟨f,fl,fh,fd⟩
      · exact (Nat.not_lt_of_ge pri.two_le) h
      · exact three h
      · have z := pri.eq_one_or_self_of_dvd f.val (Nat.dvd_of_mod_eq_zero fd)
        omega
    have z := test ⟨k,kk⟩
    change (823*k-1).Prime → ¬3∣(823*k-1)+1 → False at z
    rw [eq] at z
    exact z (hP r hr).1 (none3 r hr)
  · have lb := Nat.mul_le_mul h k2
    omega

theorem n_six_and_next {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (hodd : Odd (padicValNat 2 n))
    (hval : n.factorization 5%8=4) (hne : n.factorization 5≠4) :
    ∃p∈six,p∣n ∧ ∃r,r.Prime ∧ r∣n ∧ 19477≤r ∧ p∣r+1 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  have a17 := FourModEight487.odd_two_at_least_seventeen hP E hodd
  obtain ⟨p,ht,hp,r,hr,lb,hd⟩ := next_supplier hP E a17 (by omega) hodd hval
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({5}:Finset ℕ))
  have div (q : ℕ) (hq : q∈P) : q∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  exact ⟨p,ht,div _ hp,r,(hP r hr).1,div _ hr,lb,hd⟩

end FourSparse
