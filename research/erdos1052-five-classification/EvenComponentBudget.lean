import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-! # Exact component budgets for the even five-power family

Let n be unitary perfect, with 5 its only repeated odd prime. Set
a = v₂(n) and e = v₅(n). Assume e > 2 and e = 2 modulo 4.
TwoSeed.of_unitaryPerfect partitions the actual simple odd prime divisors
into F and G according to their paths to a divisor of 2^a+1 or 1+5^e.
For s = Σ[p∈F] v₅(p+1), A = Σ[p∈G] v₂(p+1), and M = 3(s+1), it proves

   (1+2^(-a)) ∏[p∈F] (1+1/p) = 5^(s+1)/2^A
   (1+5^(-e)) ∏[p∈G] (1+1/p) = 2^(A+1)/5^(s+1)
   4 ≤ s
   5^e ≤ ((M+1)·2^(M+1))^(2^M).

TwoSeed.family_boundedness_iff gives the equivalence of uniform bounds
for e and for s. TwoSeed.uniform_boundedness_iff also applies under an
additional condition on n, including a specified supplier of three.

The registered balances, prime-source exclusions, and Graham path
estimates are due to Adam M. Carter (@adammcarter). The imported
registered even-exponent reduction is by PianothShaveck. The supplier
estimate below uses Graham's method and Carter's geometric estimates.
MacChan1203 independently identified the binary-exponent congruence.
The finite-support argument adapts the component bound of Subbarao and
Warren and the prior odd-five work of @kaleidoKurt. The new use here
bounds the size of the five-rooted component by its own binary units.
-/

namespace OddFiveSupply
abbrev balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p
end OddFiveSupply

/- A bounded supplier of 3 when the five-component consumes 13. The marked
weight at 3 increases the Graham bound by 7906/7904. The geometric-tail and
Graham path estimates are due to adammcarter. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(7906/7904) else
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
    (ha : 10 ≤ a) (he : 5 ≤ e) (large3 : ∀ p∈P, 3∣p+1 → 7905≤p) : ∃ p∈P,13∣p+1 ∧ p<1001 := by
  classical
  by_contra! h13
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c hc hd least hsp => by
        by_cases d3 : 3∣p+1
        · have cle := least 3 (by decide) (by decide) (by decide) d3
          have c2 := (hP c hc).1.two_le
          have cn := (hP c hc).2
          have ce : c=3 := by omega
          subst c
          have hab := (wf (hP p hp).1.two_le).2.trans (B_anti (by decide : 2≤7905) (large3 p hp d3))
          exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/3)).trans (by norm_num [W,B])
        · exact step (hP p hp).1 d3 (h13 p hp) hd hsp)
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


theorem small_three {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (ha : 10≤a) (he : 5≤e) (ev : e%4=2) :
    ∃q∈P, 3∣q+1 ∧ q≤7904 := by
  by_contra! h
  have h13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) ev)
  obtain ⟨_,_,_,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨p,hp,hd,_⟩ := thirteen_source hP E ha he h
  exact used 13 (by decide) (by decide) (by decide) h13 p hp hd

end EvenMarkedThirteen

/- The sole-repeated-five family with five-exponent two modulo four
has two-exponent two modulo four once the latter is at least ten.
The low two-adic class exclusions used here were established by adammcarter. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem big_binary {a q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hqsmall : q≤7904)
    (ha : 4096∣a) : ¬q∣2^a+1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  have nz : (2:ZMod q)≠0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp div)
  have hn := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hn
  have power : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hn
  obtain ⟨k,u,ou,qu⟩ := Nat.exists_eq_two_pow_mul_odd (show q-1≠0 by have := hq.two_le; omega)
  have d := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) (show 2^k∣q-1 from ⟨u,qu⟩)
  have small : k≤12 := by
    by_contra! big
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤k by omega)
    norm_num at z
    omega
  have pda : 2^k∣a := (pow_dvd_pow 2 small).trans ha
  obtain ⟨v,av⟩ := pda
  have eq : a*u=(q-1)*v := by rw [av,qu]; ac_rfl
  have hz := calc
    (-1:ZMod q) = (-1:ZMod q)^u := ou.neg_one_pow.symm
    _ = (2:ZMod q)^(a*u) := by rw [pow_mul,power]
    _ = 1 := by rw [eq,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  apply nz
  linear_combination -hz

private theorem binary_supplier {a e p : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : (2^a+1)*(1+5^e)*∏r∈P,(r+1)=2^(a+1)*5^e*∏r∈P,r)
    (ha : 4∣a) (apos : 0<a) (hp : p∈P) (pd : 3∣p+1) : p∣2^a+1 := by
  obtain ⟨k,ak⟩ := ha
  have h3 : 2^a ≡ 1 [MOD 3] := by
    rw [ak,pow_mul]; simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 3] by decide).pow k
  have h5 : 2^a ≡ 1 [MOD 5] := by
    rw [ak,pow_mul]; simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow k
  change 2^a%3=1 at h3
  change 2^a%5=1 at h5
  obtain ⟨r,rpr,rd,rm⟩ := exists_prime_mod3 (2^a+1) (by omega)
  have ev : 2∣2^a := dvd_pow_self 2 apos.ne'
  have r2 : r≠2 := by rintro rfl; omega
  have r5 : r≠5 := by rintro rfl; omega
  obtain ⟨_,aRoot,unique,_,_,_,_,_⟩ := facts hP (hK5 e) E
  have rP := aRoot r rpr r2 (by simpa using r5) rd
  have eq := unique 3 (by decide) (by decide) (by decide) p hp r rP pd (by omega)
  exact eq ▸ rd

private theorem double_dvd {a d : ℕ} (hd : 0<d) (da : d∣a)
    (hm : a%(d+d)≠d) : (d+d)∣a := by
  obtain ⟨u,rfl⟩ := da
  rcases Nat.even_or_odd u with ⟨v,hv⟩|⟨v,hv⟩
  · exact ⟨v,by rw [hv]; ring⟩
  · exfalso
    apply hm
    rw [hv,show d*(2*v+1) = d+(d+d)*v by ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 5≤n.factorization 5) (ev : n.factorization 5%4=2) (ha : 10≤padicValNat 2 n) :
    padicValNat 2 n%4=2 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨q,qP,qd,ql⟩ := small_three hP E ha he ev
  have neOdd : ¬ padicValNat 2 n%2=1 := by
    intro odd
    have sup := three_dvd_two_pow_add_one (m:=padicValNat 2 n) odd
    obtain ⟨_,_,_,used,_,_,_,_⟩ := facts hP (hK5 (n.factorization 5)) E
    exact used 3 (by decide) (by decide) (by decide) sup q qP qd
  by_contra! notTwo
  have four : 4∣padicValNat 2 n := by omega
  have bd := binary_supplier hP E four (by omega) qP qd
  obtain ⟨_,_,_,_,_,_,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,_⟩ :=
    H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have h2 := c2 (by decide)
  have h3 := c3 (by decide) (by decide) (by decide)
  have h11 := c11 (by decide)
  have d8 : 8∣padicValNat 2 n := double_dvd (by decide) four h2
  have d16 : 16∣padicValNat 2 n := double_dvd (by decide) d8 h3
  have d32 : 32∣padicValNat 2 n := double_dvd (by decide) d16 c4
  have d64 : 64∣padicValNat 2 n := double_dvd (by decide) d32 c5
  have d128 : 128∣padicValNat 2 n := double_dvd (by decide) d64 c6
  have d256 : 256∣padicValNat 2 n := double_dvd (by decide) d128 c7
  have d512 : 512∣padicValNat 2 n := double_dvd (by decide) d256 c8
  have d1024 : 1024∣padicValNat 2 n := double_dvd (by decide) d512 c9
  have d2048 : 2048∣padicValNat 2 n := double_dvd (by decide) d1024 c10
  have d4096 : 4096∣padicValNat 2 n := double_dvd (by decide) d2048 h11
  exact big_binary (hP q qP).1 (hP q qP).2 ql d4096 bd

end EvenMarkedThirteen

/- The five small odd exponents of two are excluded directly by squarefreeness. -/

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

/- Complete the small-exponent cases for the even-five Graham estimate. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem all_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : 2<n.factorization 5)
    (ev : n.factorization 5%4=2) : padicValNat 2 n%4=2 := by
  let a := padicValNat 2 n
  by_cases hi : 10≤a
  · exact two_mod_four hn hs (by omega) ev hi
  obtain ⟨hP,_,E⟩ := setup hn hs
  have even : a%2=0 := by
    by_contra h
    have := SpentThreeAnchor.odd_two_at_least_eleven hP E (Nat.odd_iff.mpr (show a%2=1 by omega))
    change 11≤a at this
    omega
  have pos : 0<a := by
    simpa [a,Nat.factorization_def _ Nat.prime_two] using
      Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨_,_,_,_,_,_,v2,v3,_⟩ := H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have not4 : a%8≠4 := v2 (by decide)
  have not8 : a%16≠8 := v3 (by decide) (by decide) (by decide)
  change a%4=2
  omega

end EvenMarkedThirteen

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

end OddFiveSize

/- Process simple primes in descending order, assigning each to the seed
that contains its unique uncancelled occurrence. -/
namespace TwoSeed
def up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
def down (F : Finset ℕ) : ℕ := ∏p∈F,p

theorem split (P : Finset ℕ) (hP : ∀p∈P,p.Prime ∧ p≠2) (U V K : ℕ)
    (E : U*V*up P=K*down P) :
    ∃ F G : Finset ℕ, ∃ X Y : ℕ, Disjoint F G ∧ F∪G=P ∧ U*up F=X*down F ∧
      V*up G=Y*down G ∧ X*Y=K := by
  classical
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    exact ⟨∅,∅,U,V,by simp,by simp,by simp [up,down],by simp [up,down],by simpa [up,down] using E⟩
  | insert p T hi ih =>
    have pn : p∉T := fun h => (Nat.lt_irrefl p) (hi p h)
    have tp := fun r (hr : r∈T) => hP r (Finset.mem_insert_of_mem hr)
    have pp := hP p (Finset.mem_insert_self p T)
    have po := Nat.odd_iff.mp (pp.1.odd_of_ne_two pp.2)
    have nod : ¬p∣up T := by
      intro h
      obtain ⟨t,ht,d⟩ := (Prime.dvd_finsetProd_iff pp.1.prime _).mp h
      have o := Nat.odd_iff.mp ((tp t ht).1.odd_of_ne_two (tp t ht).2)
      have lt := hi t ht
      have le := Nat.le_of_dvd (Nat.succ_pos t) d
      omega
    simp only [up,down,Finset.prod_insert pn] at E
    change U*V*((p+1)*up T)=K*(p*down T) at E
    have dv : p∣U*V*((p+1)*up T) := E ▸ (dvd_mul_right p (down T)).mul_left K
    have uv : p∣U*V := (pp.1.dvd_mul.mp dv).resolve_right fun h =>
      (pp.1.dvd_mul.mp h).elim (fun w => pp.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp w)) nod
    have advance (C D : ℕ) (eq : C*D*((p+1)*up T)=K*(p*down T)) (d : p∣C) :
        ∃ F G : Finset ℕ, ∃ X Y : ℕ, Disjoint F G ∧ F∪G=insert p T ∧ C*up F=X*down F ∧
          D*up G=Y*down G ∧ X*Y=K := by
      obtain ⟨c,rfl⟩ := d
      have newEq : (c*(p+1))*D*up T=K*down T := by
        apply Nat.eq_of_mul_eq_mul_left pp.1.pos
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eq
      obtain ⟨F,G,X,Y,dis,un,cf,dg,xy⟩ := ih tp _ _ newEq
      have f : p∉F := fun h => pn (un ▸ Finset.mem_union_left G h)
      have g : p∉G := fun h => pn (un ▸ Finset.mem_union_right F h)
      refine ⟨insert p F,G,X,Y,Finset.disjoint_insert_left.mpr ⟨g,dis⟩,by simp [un],?_,dg,xy⟩
      simp only [up,down,Finset.prod_insert f]
      change (p*c)*((p+1)*up F)=X*(p*down F)
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using congrArg (p*·) cf
    rcases pp.1.dvd_mul.mp uv with du|dv
    · exact advance U V E du
    · obtain ⟨G,F,Y,X,d,u,g,f,k⟩ := advance V U (by simpa only [Nat.mul_comm V U] using E) dv
      exact ⟨F,G,X,Y,d.symm,by simpa [Finset.union_comm] using u,f,g,by simpa [Nat.mul_comm] using k⟩
end TwoSeed

/- Exact two-seed balances, before any search or abundance estimate. -/
namespace TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
private theorem pow_period {b k m : ℕ} (h : b^k ≡ 1 [MOD m]) (a : ℕ) :
    b^a ≡ b^(a%k) [MOD m] := by
  calc
    _ = b^(a%k)*(b^k)^(a/k) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ b^(a%k)*1^(a/k) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

private theorem no_five {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2) : ¬5∣a := by
  intro five
  have lift := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) (e:=a) (by omega)
  have d41 : 41∣2^a+1 := (by decide : 41∣1+2^10).trans (by simpa [Nat.add_comm] using lift)
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,A,uniq,_,_,_,K,_⟩ := facts hP (hK5 e) E
  have p41 := A 41 (by decide) (by decide) (by decide) d41
  have p13 := K 13 (by decide) (by decide) (by decide) d13
  exact (by decide : 41≠13) (uniq 7 (by decide) (by decide) (by decide) 41 p41 13 p13 (by decide) (by decide))

def units (c : ℕ) (F : Finset ℕ) : ℕ := ∑p∈F,(p+1).factorization c

theorem once {p x : ℕ} (pr : p.Prime) (pos : 0<x) (d : p∣x) (sq : ¬p^2∣x) :
    x.factorization p=1 := by
  have low := (pr.pow_dvd_iff_le_factorization pos.ne' (k:=1)).mp (by simpa using d)
  have high : ¬2≤x.factorization p := fun h => sq ((pr.pow_dvd_iff_le_factorization pos.ne').mpr h)
  omega

theorem seed_units {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2) :
    (2^a+1).factorization 5=1 ∧ (1+5^e).factorization 2=1 := by
  have a5 := no_five hP E hm ev
  have h5 := pow_period (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide) a
  rw [hm] at h5
  change 2^a%5=4 at h5
  have h25 := pow_period (show (2:ℕ)^20 ≡ 1 [MOD 25] by decide) a
  change 2^a%25 = 2^(a%20)%25 at h25
  have cs : a%20=2 ∨ a%20=6 ∨ a%20=14 ∨ a%20=18 := by omega
  have ns : ¬25∣2^a+1 := by
    rcases cs with h|h|h|h <;> rw [h] at h25 <;> norm_num at h25 <;> omega
  have p4 := (show 5 ≡ 1 [MOD 4] by decide).pow e
  simp only [one_pow] at p4
  change 5^e%4=1 at p4
  exact ⟨once (by decide) (by positivity) (by omega) ns,once (by decide) (by positivity) (by omega) (by norm_num;omega)⟩

theorem smooth {X a e : ℕ} (h : X∣2^a*5^e) : ∃i j : ℕ, X=2^i*5^j := by
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hv
  exact ⟨i,j,rfl⟩

theorem v2 (i j : ℕ) : (2^i*5^j).factorization 2=i := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two]
  have v : ¬2∣5^j := fun d => (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow d)
  rw [Nat.factorization_eq_zero_of_not_dvd v]
  omega

theorem v5 (i j : ℕ) : (2^i*5^j).factorization 5=j := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow_self (by decide : Nat.Prime 5)]
  have v : ¬5∣2^i := fun d => (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)
  rw [Nat.factorization_eq_zero_of_not_dvd v]
  omega

theorem value {F : Finset ℕ} {c U X : ℕ} (hF : ∀p∈F,p.Prime ∧ p≠c)
    (pr : c.Prime) (upos : 0<U) (xpos : 0<X) (E : U*up F=X*down F) :
    X.factorization c=U.factorization c+units c F := by
  have hp : ∀p∈F,0<p := fun p h => (hF p h).1.pos
  have dn : 0<down F := Finset.prod_pos hp
  have un : 0<up F := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have nh : ¬c∣down F := by
    intro d
    obtain ⟨p,pm,pd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    exact (hF p pm).2 ((Nat.prime_dvd_prime_iff_eq pr (hF p pm).1).mp pd).symm
  have eq := congrArg (fun z : ℕ => z.factorization c) E
  simp only [Nat.factorization_mul upos.ne' un.ne',Nat.factorization_mul xpos.ne' dn.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nh,Nat.add_zero] at eq
  rw [←eq]
  congr 1
  exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)

structure Parts (a e : ℕ) (P F G : Finset ℕ) : Prop where
  dis : Disjoint F G
  cover : F∪G=P
  two : (2^a+1)*up F*2^(units 2 G)=2^a*5^(units 5 F+1)*down F
  five : (1+5^e)*up G*5^(units 5 F+1)=5^e*2^(units 2 G+1)*down G
  left : ∃i j : ℕ, (2^a+1)*up F=2^i*5^j*down F
  right : ∃i j : ℕ, (1+5^e)*up G=2^i*5^j*down G

theorem partition {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (ha : a%4=2) (he : e%4=2) :
    ∃F G, Parts a e P F G := by
  obtain ⟨F,G,X,Y,dis,un,fx,gy,xy⟩ := split P hP _ _ _ E
  have dx : X∣2^(a+1)*5^e := xy ▸ dvd_mul_right X Y
  have dy : Y∣2^(a+1)*5^e := xy ▸ dvd_mul_left Y X
  obtain ⟨i,j,rfl⟩ := smooth dx
  obtain ⟨k,l,rfl⟩ := smooth dy
  have combined : 2^(i+k)*5^(j+l)=2^(a+1)*5^e := by simpa [pow_add,mul_mul_mul_comm] using xy
  have sum2 := congrArg (fun z : ℕ => z.factorization 2) combined
  have sum5 := congrArg (fun z : ℕ => z.factorization 5) combined
  simp only [v2] at sum2
  simp only [v5] at sum5
  have hF (p : ℕ) (hp : p∈F) : p∈P := un ▸ Finset.mem_union_left G hp
  have hG (p : ℕ) (hp : p∈G) : p∈P := un ▸ Finset.mem_union_right F hp
  obtain ⟨bin,fiv⟩ := seed_units hP E ha he
  have jv := value (fun p h => ⟨(hP p (hF p h)).1,fun (eq : p=5) => h5 (eq ▸ hF p h)⟩)
    (by decide : Nat.Prime 5) (by positivity) (by positivity) fx
  have kv := value (fun p h => hP p (hG p h)) Nat.prime_two (by positivity) (by positivity) gy
  rw [v5,bin] at jv
  rw [v2,fiv] at kv
  refine ⟨F,G,dis,un,?_,?_,⟨i,j,fx⟩,⟨k,l,gy⟩⟩
  · rw [fx,show units 5 F+1=j by omega,show a=i+units 2 G by omega,pow_add]
    ring
  · rw [gy,show units 5 F+1=j by omega,show units 2 G+1=k by omega,←sum5,pow_add]
    ring
end TwoSeed

/- Assignments are characterized by their prime-divisibility paths.
The number of binary units in one component bounds its support. -/
namespace TwoSeed

theorem pos_down {F : Finset ℕ} (h : ∀p∈F,0<p) : 0<down F := Finset.prod_pos h
theorem down_le (F : Finset ℕ) : down F≤up F :=
  Finset.prod_le_prod' (fun p _ => Nat.le_succ p)

theorem belongs {F : Finset ℕ} {U c : ℕ} (hP : ∀p∈F,p.Prime ∧ p≠2)
    (ord : ∃i j : ℕ,U*up F=2^i*5^j*down F) (pr : c.Prime) (c2 : c≠2) (c5 : c≠5) :
    c∣U*up F ↔ c∈F := by
  obtain ⟨i,j,hi⟩ := ord
  rw [hi]
  constructor
  · intro hh
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp
      ((pr.dvd_mul.mp hh).resolve_left fun dd => (pr.dvd_mul.mp dd).elim
        (fun d => c2 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d)))
        (fun d => c5 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d))))
    exact (Nat.prime_dvd_prime_iff_eq pr (hP p hp).1).mp dp ▸ hp
  · exact fun h => (Finset.dvd_prod_of_mem id h).mul_left _

theorem ancestor {F : Finset ℕ} {U p : ℕ} (ps : ∀r∈F,r.Prime ∧ r≠2)
    (ord : ∃i j : ℕ,U*up F=2^i*5^j*down F) (h5 : 5∉F) (hp : p∈F) :
    ∃r∈F,r∣U ∧ Relation.ReflTransGen (fun c s : ℕ => c∣s+1 ∧ c<s ∧ s∈F) p r := by
  classical
  let m := F.max' ⟨p,hp⟩
  have result (k : ℕ) : ∀t∈F,m-t=k → ∃r∈F,r∣U ∧
      Relation.ReflTransGen (fun c s : ℕ => c∣s+1 ∧ c<s ∧ s∈F) t r := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t ht tk
      by_cases seed : t∣U
      · exact ⟨t,ht,seed,.refl⟩
      have tp := ps t ht
      have d := (belongs ps ord tp.1 tp.2 (fun eq => h5 (eq ▸ ht))).mpr ht
      obtain ⟨s,hs,edge⟩ := (Prime.dvd_finsetProd_iff tp.1.prime _).mp ((tp.1.dvd_mul.mp d).resolve_left seed)
      have ts : t<s := by
        have le := Nat.le_of_dvd (Nat.succ_pos s) edge
        have to' := Nat.odd_iff.mp (tp.1.odd_of_ne_two tp.2)
        have so := Nat.odd_iff.mp ((ps s hs).1.odd_of_ne_two (ps s hs).2)
        have neq : t≠s := by
          rintro rfl
          exact tp.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl t)).mp edge)
        omega
      have ls : s ≤ m := Finset.le_max' F s hs
      obtain ⟨r,hr,rr,path⟩ := ih (m-s) (by omega) s hs rfl
      exact ⟨r,hr,rr,path.head ⟨edge,ts,hs⟩⟩
  exact result _ p hp rfl

theorem card_units {G : Finset ℕ} (hG : ∀p∈G,p.Prime ∧ p≠2) : G.card≤units 2 G := by
  calc
    _ = ∑_p∈G,1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p hp => (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1)
      (Nat.succ_ne_zero p)).mp (by
        have odd := Nat.odd_iff.mp ((hG p hp).1.odd_of_ne_two (hG p hp).2)
        simp only [pow_one];omega))

theorem log_limit {a e : ℕ} {P F G : Finset ℕ} (hF : ∀p∈F,0<p) (sp : Parts a e P F G) :
    2^(units 2 G)<5^(units 5 F+1) ∧ units 2 G<3*(units 5 F+1) := by
  have hd := pos_down hF
  have u : 2^a*down F<(2^a+1)*up F :=
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hd).trans_le (Nat.mul_le_mul_left _ (down_le F))
  have v := Nat.mul_lt_mul_of_pos_right u (pow_pos (by decide : 0<2) (units 2 G))
  rw [sp.two] at v
  have h : 2^(units 2 G)<5^(units 5 F+1) := by
    apply lt_of_not_ge
    intro g
    have vh := Nat.mul_le_mul_left (2^a*down F) g
    rw [mul_right_comm (2^a) (5^(units 5 F+1)) (down F)] at v
    omega
  refine ⟨h,?_⟩
  by_contra! g
  have hl := Nat.pow_le_pow_right (by decide : 0<2) g
  rw [pow_mul] at hl
  have hh := Nat.pow_le_pow_left (by decide : 5≤2^3) (units 5 F+1)
  omega

theorem bound {a e : ℕ} {P F G : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (sp : Parts a e P F G) :
    5^e ≤ ((3*(units 5 F+1)+1)*2^(3*(units 5 F+1)+1))^(2^(3*(units 5 F+1))) := by
  classical
  let s := units 5 F
  let A := units 2 G
  let M := 3*(s+1)
  have hg (p : ℕ) (h : p∈G) := hP p (sp.cover ▸ Finset.mem_union_right F h)
  have hf (p : ℕ) (h : p∈F) := (hP p (sp.cover ▸ Finset.mem_union_left G h)).1.pos
  have hA : A<M := (log_limit hf sp).2
  have hcnt : G.card≤A := card_units hg
  let L := 5^e::G.toList
  let T := L.mergeSort (fun x y => decide (x≤y))
  have hp : T.Perm L := List.mergeSort_perm _ _
  have sort : T.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have pos : ∀x∈T,0<x := by
    intro x hx
    have hh := hp.mem_iff.mp hx
    simp only [L,List.mem_cons,Finset.mem_toList] at hh
    rcases hh with rfl|hh
    · positivity
    · exact (hg x hh).1.pos
  have len : T.length≤M+1 := by simp only [hp.length_eq,L,List.length_cons,Finset.length_toList];omega
  have eqn : 5^(s+1)*OddFiveSize.up T=2^(A+1)*T.prod := by
    rw [OddFiveSize.up,(hp.map _).prod_eq,hp.prod_eq]
    simp only [L,List.map_cons,List.prod_cons,Finset.prod_map_toList,Finset.prod_toList]
    simpa only [s,A,up,down,Nat.add_comm 1,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using sp.five
  have h := OddFiveSize.component_bound T pos sort (by positivity) len eqn (5^e)
    (hp.mem_iff.mpr (by simp [L]))
  exact h.trans (le_trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left (M+1) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : A+1≤M+1))) _)
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide : 0<2) (by omega))))
end TwoSeed

/- The two multiplicative abundancy identities for the rooted components. -/
namespace TwoSeed
def wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
def mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p

theorem mass_eq {F : Finset ℕ} (pos : ∀p∈F,0<p) :
    mass F=(up F : ℚ)/(down F:ℚ) := by
  unfold mass up down
  push_cast
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold wt
  field_simp

theorem identities {a e : ℕ} {P F G : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (sp : Parts a e P F G) :
    (1+1/(2:ℚ)^a)*mass F=5^(units 5 F+1)/2^(units 2 G) ∧
    (1+1/(5:ℚ)^e)*mass G=2^(units 2 G+1)/5^(units 5 F+1) := by
  have hf (p : ℕ) (h : p∈F) := (hP p (sp.cover ▸ Finset.mem_union_left G h)).1.pos
  have hg (p : ℕ) (h : p∈G) := (hP p (sp.cover ▸ Finset.mem_union_right F h)).1.pos
  have df : (down F:ℚ)≠0 := by exact_mod_cast (pos_down hf).ne'
  have dg : (down G:ℚ)≠0 := by exact_mod_cast (pos_down hg).ne'
  have two := congrArg (fun n : ℕ => (n:ℚ)) sp.two
  have five := congrArg (fun n : ℕ => (n:ℚ)) sp.five
  push_cast at two five
  rw [mass_eq hf,mass_eq hg]
  constructor
  · field_simp
    linear_combination two
  · field_simp
    linear_combination five

theorem wt_one (p : ℕ) : 1≤wt p := by unfold wt; apply le_add_of_nonneg_right; positivity

theorem submass {F G : Finset ℕ} (h : F⊆G) : mass F ≤ mass G := by
  unfold mass
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun p _ => (wt_one p).trans' (by norm_num)) fun p _ _ => wt_one p

theorem groups {a e : ℕ} {P F G : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (sp : Parts a e P F G) (ev : e%4=2) : ({7,13}:Finset ℕ)⊆G := by
  have hg (p : ℕ) (hp : p∈G) := hP p (sp.cover ▸ Finset.mem_union_right F hp)
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul ev)
  have m13 := (belongs hg sp.right (by decide : Nat.Prime 13) (by decide) (by decide)).mp (d13.mul_right _)
  have d7 : 7∣up G := (by decide : (7:ℕ)∣13+1).trans (Finset.dvd_prod_of_mem (fun p => p+1) m13)
  have m7 := (belongs hg sp.right (by decide : Nat.Prime 7) (by decide) (by decide)).mp (d7.mul_left _)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  exact hp.elim (fun h => h ▸ m7) (fun h => h ▸ m13)
end TwoSeed

/- Four binary-side five-unit counts are excluded by the exact component
balances and the obligatory branch from 13 to 7. -/
namespace TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private def H : Finset ℕ := {7,13}
private theorem weightH : mass H=16/13 := by norm_num [mass,H,wt,Finset.prod_insert]
private theorem unitsH : units 2 H=4 := by decide +kernel

private theorem small_options {s A : ℕ} (hs : s≤3) (ha : 4≤A)
    (h1 : 16*5^(s+1)<2^(A+1)*13) (h2 : 2^A<5^(s+1)) :
    (s=1 ∧ A=4) ∨ (s=3 ∧ A=9) := by
  have cut := Nat.pow_le_pow_right (by decide : 0<5) (by omega : s+1≤4)
  have al : A≤9 := by
    by_contra! high
    have z := Nat.pow_le_pow_right (by decide : 0<2) high
    norm_num at cut z
    omega
  interval_cases s <;> interval_cases A <;> norm_num at *

theorem four_le {a e : ℕ} {P F G : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (sp : Parts a e P F G) (ev : e%4=2) (el : 2<e) :
    4≤units 5 F := by
  classical
  let s := units 5 F
  let A := units 2 G
  have hg (p : ℕ) (h : p∈G) := hP p (sp.cover ▸ Finset.mem_union_right F h)
  have hf (p : ℕ) (h : p∈F) := (hP p (sp.cover ▸ Finset.mem_union_left G h)).1.pos
  let T := G \ H
  have hH : H⊆G := groups hP sp ev
  have th (p : ℕ) (h : p∈T) : p∈G := (Finset.mem_sdiff.mp h).1
  have mv : mass T*mass H=mass G := Finset.prod_sdiff hH
  have uv : units 2 T+units 2 H=A := Finset.sum_sdiff hH
  rw [weightH] at mv
  rw [unitsH] at uv
  have tc := card_units (fun p hp => hg p (th p hp))
  have id5 := (identities hP sp).2
  change (1+1/(5:ℚ)^e)*mass G=2^(A+1)/5^(s+1) at id5
  have base := submass hH
  rw [weightH] at base
  have mag : 1<(1+1/(5:ℚ)^e) := lt_add_of_pos_right _ (by positivity)
  have lo : (16:ℚ)/13 < 2^(A+1)/5^(s+1) := by
    rw [←id5]
    exact base.trans_lt (by nlinarith only [mag,base,mul_pos (sub_pos.mpr mag) (show 0 < mass G by linarith)])
  have ln : 16*5^(s+1)<2^(A+1)*13 := by
    exact_mod_cast (div_lt_div_iff₀ (by norm_num : (0:ℚ)<13) (by positivity : (0:ℚ)<5^(s+1))).mp lo
  have upper : (1+1/(5:ℚ)^e) ≤ 126/125 := by
    have z := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) (by omega : 3≤e)
    norm_num at z
    have zz := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<125) z
    linarith only [zz]
  by_contra! bad
  have sc : s≤3 := by omega
  rcases small_options sc (by omega) ln (log_limit hf sp).1 with ⟨ss,aa⟩|⟨ss,aa⟩
  · have tm : T=∅ := Finset.card_eq_zero.mp (by omega)
    have eq : mass G=16/13 := by simpa [tm,mass] using mv.symm
    rw [ss,aa,eq] at id5
    norm_num at id5
    simp only [one_div] at upper
    linarith only [id5,upper]
  · have no3 : 3∉G := by
      intro three
      have hh : insert 3 H⊆G := Finset.insert_subset three hH
      have b := submass hh
      have m3 : mass (insert 3 H)=64/39 := by norm_num [mass,H,wt,Finset.prod_insert]
      rw [m3] at b
      rw [ss,aa] at id5
      norm_num at id5
      simp only [one_div] at mag
      nlinarith only [id5,mag,b,mul_pos (sub_pos.mpr mag) (show 0 < mass G by linarith)]
    have large {p : ℕ} (hp : p∈T) : 19≤p := by
      have hpr := (hg p (th p hp)).1
      have h2 := (hg p (th p hp)).2
      have h3 : p≠3 := fun eq => no3 (eq ▸ th p hp)
      have h5p : p≠5 := fun eq => h5 (eq ▸ (sp.cover ▸ Finset.mem_union_right F (th p hp)))
      obtain ⟨_,hn⟩ := Finset.mem_sdiff.mp hp
      change p∉H at hn
      simp only [H,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
      have n3 : ¬3∣p+1 := fun d => no3 ((belongs hg sp.right (by decide) (by decide) (by decide)).mp
        ((d.trans (Finset.dvd_prod_of_mem (fun t => t+1) (th p hp))).mul_left _))
      by_contra! low
      interval_cases p <;> norm_num at *
    have maxi : mass T ≤ (20/19)^5 := by
      apply prod_le_pow_of_card (by norm_num)
      · intro p hp
        refine ⟨(wt_one p).trans' (by norm_num),?_⟩
        have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<19)
          (show (19:ℚ)≤p by exact_mod_cast large hp)
        unfold wt
        linarith only [h]
      · omega
    rw [ss,aa,←mv] at id5
    norm_num at id5
    have total_bound := mul_le_mul upper (mul_le_mul_of_nonneg_right maxi (by norm_num : (0:ℚ)≤16/13))
      (mul_nonneg (Finset.prod_nonneg (s:=T) fun p _ => (wt_one p).trans' (by norm_num : (0:ℚ)≤1)) (by norm_num : (0:ℚ)≤16/13))
      (by norm_num : (0:ℚ)≤126/125)
    change (1+1/(5:ℚ)^e)*(mass T*(16/13)) ≤ _ at total_bound
    norm_num at total_bound
    linarith only [id5,total_bound]

end TwoSeed

/- Exact component budgets and an effective one-parameter exponent bound
for the even five-power family of unitary perfect numbers. -/
namespace TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def ordinary (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
def hasAncestor (S : Finset ℕ) (B : ℕ) (p : ℕ) : Prop :=
  ∃r∈S,r∣B ∧ Relation.ReflTransGen (fun c s : ℕ => c∣s+1 ∧ c<s ∧ s∈S) p r

theorem totals {a e : ℕ} {P F G : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (ha : a%4=2) (he : e%4=2)
    (sp : Parts a e P F G) : units 2 F+units 2 G=a ∧ 1+units 5 F+units 5 G=e := by
  have hs := seed_units hP E ha he
  have vp2 := value hP Nat.prime_two (by positivity : 0<(2^a+1)*(1+5^e))
    (by positivity : 0<2^(a+1)*5^e) E
  have fp (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠5 := ⟨(hP p hp).1,fun h => h5 (h ▸ hp)⟩
  have vp5 := value fp (by decide : Nat.Prime 5) (by positivity : 0<(2^a+1)*(1+5^e))
    (by positivity : 0<2^(a+1)*5^e) E
  have ev : 2∣2^a := dvd_pow_self 2 (by omega)
  have fv : 5∣5^e := dvd_pow_self 5 (by omega)
  have oa : ¬2∣2^a+1 := by omega
  have ob : ¬5∣1+5^e := by omega
  rw [v2,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd oa,hs.2] at vp2
  rw [v5,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    hs.1,Nat.factorization_eq_zero_of_not_dvd ob] at vp5
  have un (c : ℕ) : units c P=units c F+units c G := by
    rw [←sp.cover]; exact Finset.sum_union sp.dis
  rw [un] at vp2 vp5
  omega

structure Budget (n : ℕ) (F G : Finset ℕ) : Prop where
  partition : Parts (padicValNat 2 n) (n.factorization 5) (ordinary n) F G
  binary_ancestors : ∀p∈F, hasAncestor F (2^(padicValNat 2 n)+1) p
  five_ancestors : ∀p∈G, hasAncestor G (1+5^(n.factorization 5)) p
  two_total : units 2 F+units 2 G=padicValNat 2 n
  five_total : 1+units 5 F+units 5 G=n.factorization 5
  binary_identity : (1+1/(2:ℚ)^(padicValNat 2 n))*mass F=5^(units 5 F+1)/2^(units 2 G)
  five_identity : (1+1/(5:ℚ)^(n.factorization 5))*mass G=2^(units 2 G+1)/5^(units 5 F+1)
  binary_five_units : 4≤units 5 F
  five_exponent_bound : 5^(n.factorization 5) ≤
    ((3*(units 5 F+1)+1)*2^(3*(units 5 F+1)+1))^(2^(3*(units 5 F+1)))

theorem of_unitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (ev : n.factorization 5%4=2) : ∃F G, Budget n F G := by
  obtain ⟨hP,hn5,E⟩ := setup hn hs
  have hm := EvenMarkedThirteen.all_two_mod_four hn hs el ev
  obtain ⟨F,G,sp⟩ := partition hP hn5 E hm ev
  have hf (p : ℕ) (h : p∈F) := sp.cover ▸ Finset.mem_union_left G h
  have hg (p : ℕ) (h : p∈G) := sp.cover ▸ Finset.mem_union_right F h
  have tot := totals hP hn5 E hm ev sp
  have ids := identities hP sp
  exact ⟨F,G,sp,fun p hp => ancestor (fun r h => hP r (hf r h)) sp.left (fun h => hn5 (hf 5 h)) hp,
    fun p hp => ancestor (fun r h => hP r (hg r h)) sp.right (fun h => hn5 (hg 5 h)) hp,
    tot.1,tot.2,ids.1,ids.2,four_le hP hn5 sp ev el,bound hP sp⟩

end TwoSeed

namespace TwoSeed
/-- The entire even-exponent family considered by the component identities. -/
def Family (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) ∧
  2<n.factorization 5 ∧ n.factorization 5%4=2

/-- Uniformity can also be restricted to any additional condition on n,
for example a fixed supplier of three. -/
theorem uniform_boundedness_iff (C : ℕ → Prop) :
    (∃ E : ℕ, ∀n, Family n → C n → n.factorization 5≤E) ↔
    (∃ S : ℕ, ∀n, Family n → C n → ∀F G, Budget n F G → units 5 F≤S) := by
  constructor
  · rintro ⟨E,he⟩
    refine ⟨E,fun n hn hc F G b => ?_⟩
    have h := b.five_total
    have l := he n hn hc
    omega
  · rintro ⟨S,hS⟩
    let M := 3*(S+1)
    refine ⟨((M+1)*2^(M+1))^(2^M),?_⟩
    intro n hn hc
    obtain ⟨perfect,simple,large,residue⟩ := hn
    obtain ⟨F,G,b⟩ := of_unitaryPerfect perfect simple large residue
    have yes := hS n ⟨perfect,simple,large,residue⟩ hc F G b
    let t := 3*(units 5 F+1)
    have le : t ≤ M := by dsimp only [t,M];omega
    have base : (t+1)*2^(t+1)≤(M+1)*2^(M+1) := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
    have growth (k : ℕ) : k<5^k := by
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ];omega
    exact (growth _).le.trans (b.five_exponent_bound.trans ((Nat.pow_le_pow_left base _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide : 0<2) le))))

end TwoSeed

namespace TwoSeed
theorem family_boundedness_iff :
    (∃ E : ℕ, ∀n, Family n → n.factorization 5≤E) ↔
    (∃ S : ℕ, ∀n, Family n → ∀F G, Budget n F G → units 5 F≤S) := by
  simpa using uniform_boundedness_iff (fun _ => True)
end TwoSeed
