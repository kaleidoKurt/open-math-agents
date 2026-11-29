import Mathlib

/-! Seed congruence and three-free unary successor chains after the unique factor 5 is consumed. -/
namespace OMA.ElevenSeedUnary

/-- Every odd prime factor of this seed is 1 modulo 32. An eighth root of minus one
constructs a square root of 2, then a sixteenth root of minus one. -/
theorem seed_mod32 {a q : ℕ} (pr : q.Prime) (odd : q≠2) (eight : 8∣a)
    (seed : q∣2^a+1) : q%32=1 := by
  let : Fact q.Prime := ⟨pr⟩
  obtain ⟨t,rfl⟩ := eight
  have E : (2:ZMod q)^(8*t) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(8*t)+1) q).mpr seed
  have neg : (2:ZMod q)^(8*t) = -1 := eq_neg_of_add_eq_zero_left E
  let x : ZMod q := 2^t
  have x8 : x^8 = -1 := by simpa [x,←pow_mul,mul_comm] using neg
  let y : ZMod q := x^2-x^6
  have y2 : y^2=2 := calc
    _ = x^4-2*x^8+x^8*x^4 := by unfold y; ring
    _ = 2 := by rw [x8]; ring
  let u := y^t
  have u16 : u^16 = -1 := calc
    _ = (y^2)^(8*t) := by unfold u; rw [←pow_mul,←pow_mul]; congr 1; omega
    _ = -1 := by rw [y2,neg]
  have minus : (-1:ZMod q) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two (by simpa only [ZMod.ringChar_zmod_n] using odd)
  have u32 : u^32=1 := by rw [show (32:ℕ)=16*2 by decide,pow_mul,u16]; norm_num
  have ord : orderOf u = 32 := orderOf_eq_prime_pow (p:=2) (n:=4) (by simpa [u16] using minus) u32
  have nz : u≠0 := by intro h; simp [h] at u32
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  have := pr.two_le
  omega

/-- These are the only residue restrictions used for a vertex. -/
structure Allowed (p : ℕ) : Prop where
  three : p%3=1
  five_ne_zero : p%5≠0
  five_ne_four : p%5≠4

theorem allowed_of_prime {p : ℕ} (pr : p.Prime) (large : 5<p)
    (no3 : ¬3∣p+1) (no5 : ¬5∣p+1) : Allowed p := by
  have not3 : ¬3∣p := fun d => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega)
  have not5 : ¬5∣p := fun d => (by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp d; omega)
  exact ⟨by omega,by omega,by omega⟩

structure Edge (r k q : ℕ) : Prop where
  pos : 0<k
  shape : q+1=2^k*r

private theorem pow15 (k : ℕ) : 2^k ≡ 2^(k%4) [MOD 15] := calc
  _ = (2^4)^(k/4)*2^(k%4) := by rw [←pow_mul,←pow_add]; congr 1; omega
  _ ≡ 1^(k/4)*2^(k%4) [MOD 15] :=
    ((by decide : 2^4 ≡ 1 [MOD 15]).pow (k/4)).mul_right _
  _ = _ := by simp

theorem transition {r k q : ℕ} (hr : Allowed r) (hq : Allowed q) (e : Edge r k q) :
    (r%5=1 ∧ k%4=1 ∧ q%5=1) ∨ (r%5=1 ∧ k%4=3 ∧ q%5=2) ∨
    (r%5=2 ∧ k%4=1 ∧ q%5=3) ∨ (r%5=3 ∧ k%4=3 ∧ q%5=3) := by
  have eq : (q+1)%15=(2^(k%4)*(r%15))%15 := by
    rw [e.shape]; exact (pow15 k).mul (Nat.mod_modEq r 15).symm
  obtain ⟨r3,r0,r4⟩ := hr
  obtain ⟨q3,q0,q4⟩ := hq
  have rs : r%15=1 ∨ r%15=7 ∨ r%15=13 := by omega
  have ks : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases rs with rr|rr|rr <;> rcases ks with kk|kk|kk|kk <;> norm_num [rr,kk] at eq <;> omega

theorem last_one {r k q : ℕ} (e : Edge r k q) (q4 : q%4=1) : k=1 := by
  by_contra ne
  have k2 : 2≤k := by have := e.pos; omega
  have div : 4∣2^k := by
    exact Nat.pow_dvd_pow 2 k2
  have bad := dvd_trans div (e.shape ▸ Nat.dvd_mul_right (2^k) r)
  omega

theorem four_final_edges {x₀ x₁ x₂ x₃ x₄ k₁ k₂ k₃ k₄ : ℕ} (q32 : x₄%32=1)
    (e₁ : Edge x₀ k₁ x₁) (e₂ : Edge x₁ k₂ x₂) (e₃ : Edge x₂ k₃ x₃) (e₄ : Edge x₃ k₄ x₄) :
    k₁=1 ∧ k₂=1 ∧ k₃=1 ∧ k₄=1 := by
  have h4 := last_one e₄ (by omega)
  have s4 := e₄.shape
  rw [h4] at s4
  have h3 := last_one e₃ (by norm_num at s4; omega)
  have s3 := e₃.shape
  rw [h3] at s3
  have h2 := last_one e₂ (by norm_num at s3 s4; omega)
  have s2 := e₂.shape
  rw [h2] at s2
  exact ⟨last_one e₁ (by norm_num at s2 s3 s4; omega),h2,h3,h4⟩

/-- Exponents are recorded from the terminal vertex backwards. -/
inductive Walk : ℕ → ℕ → List ℕ → Prop where
  | nil {p} (good : Allowed p) : Walk p p []
  | snoc {p r q k ks} (before : Walk p r ks) (good : Allowed q) (edge : Edge r k q) :
      Walk p q (k::ks)

theorem Walk.last {p q ks} (w : Walk p q ks) : Allowed q := by
  cases w with | nil h => exact h | snoc _ h _ => exact h

theorem Walk.from_three {p q ks} (w : Walk p q ks) (start : p%5=3) :
    q%5=3 ∧ (∀k∈ks,k%4=3) ∧ (ks≠[] → q%8=7) := by
  induction w with
  | nil => simp [start]
  | @snoc r q k ks old h edge ih =>
    obtain ⟨r3,prior,_⟩ := ih
    have trans := transition old.last h edge
    have k3 : k%4=3 := by omega
    refine ⟨by omega,?_,?_⟩
    · intro l hl; rcases List.mem_cons.mp hl with rfl|mem; exact k3; exact prior _ mem
    · intro _
      have d : 8∣2^k := Nat.pow_dvd_pow 2 (show 3≤k by omega)
      have bad : 8∣q+1 := edge.shape ▸ dvd_trans d (Nat.dvd_mul_right (2^k) r)
      omega

theorem Walk.to_one {p q ks} (w : Walk p q ks) (last : q%5=1) :
    p%5=1 ∧ ∀k∈ks,k%4=1 := by
  induction w with
  | nil => simp [last]
  | @snoc r q k ks old h e ih =>
    have trans := transition old.last h e
    obtain ⟨p1,prior⟩ := ih (by omega)
    refine ⟨p1,?_⟩
    intro l hl; rcases List.mem_cons.mp hl with rfl|mem; omega; exact prior _ mem

/-- A genuine seed reached after two or more unary steps forces every earlier
vertex on that segment into class 1 modulo 5, and every recorded exponent into 1 modulo 4. -/
theorem two_final_edges {p r u q k l ks} (w : Walk p r ks) (hu : Allowed u) (hq : Allowed q)
    (e₁ : Edge r k u) (e₂ : Edge u l q) (q8 : q%8=1) :
    p%5=1 ∧ r%5=1 ∧ u%5=1 ∧ q%5=1 ∧ k=1 ∧ l=1 ∧ ∀j∈ks,j%4=1 := by
  have l1 := last_one e₂ (by omega)
  have shape := e₂.shape
  rw [l1] at shape
  have k1 := last_one e₁ (by norm_num at shape; omega)
  have t1 := transition w.last hu e₁
  have t2 := transition hu hq e₂
  obtain ⟨p1,prior⟩ := w.to_one (by omega)
  exact ⟨p1,by omega,by omega,by omega,k1,l1,prior⟩

theorem nonempty_three_walk_not_seed {p q ks a} (w : Walk p q ks) (start : p%5=3)
    (nonempty : ks≠[]) (pr : q.Prime) (odd : q≠2) (eight : 8∣a) : ¬ q∣2^a+1 := by
  intro seed
  have h8 := (w.from_three start).2.2 nonempty
  have h32 := seed_mod32 pr odd eight seed
  omega

#print axioms seed_mod32
#print axioms four_final_edges
#print axioms two_final_edges
#print axioms nonempty_three_walk_not_seed
end OMA.ElevenSeedUnary
