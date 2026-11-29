import Mathlib

/-! # Counting prime shifts by a bounded increasing function

On a finite prime set the odd part of q+1 is injective wherever it belongs
to the same set. A bounded function that increases along selected edges
therefore bounds their number in terms of the remaining marked vertices.
-/
namespace ShiftPotential

def modulus : ℕ := 336339014011
def lifted (j : ℕ) := j % 32760 = 3 ∨ j % 32760 = 7

instance (j : ℕ) : Decidable (lifted j) := by unfold lifted; infer_instance

def ResidueBound : Prop :=
  ∃ C : ℕ, ∃ h : ℕ → ℕ, (∀ x, h x ≤ C) ∧ ∀ x y : ℕ,
    x.Coprime modulus → y.Coprime modulus →
    ((y+1 ≡ 8*x [MOD modulus]) ∨ (y+1 ≡ 128*x [MOD modulus])) → h x < h y

theorem count_by_height (S X : Finset ℕ) (sub : X ⊆ S) (d H : ℕ → ℕ) (C : ℕ)
    (bounded : ∀ q, H q ≤ C) (into : ∀ q ∈ X, d q ∈ S)
    (inj : Set.InjOn d (↑X : Set ℕ)) (T : Finset ℕ) (ts : T ⊆ X)
    (mono : ∀ q ∈ X, H (d q) ≤ H q) (strict : ∀ q ∈ T, H (d q) < H q) :
    T.card ≤ (S.card-X.card)*C := by
  classical
  let Y := X.image d
  have ys : Y ⊆ S := Finset.image_subset_iff.mpr into
  have yc : Y.card=X.card := Finset.card_image_of_injOn inj
  have count : ∑ q ∈ X, (if q∈T then 1 else 0 : ℕ) = T.card := by
    simp [Finset.inter_eq_right.mpr ts]
  have delta := Finset.sum_le_sum (s:=X) (f:=fun q => H (d q)+(if q∈T then 1 else 0 : ℕ))
    (g:=H) (by
      intro q hq
      by_cases t : q∈T
      · simpa [t] using strict q t
      · simpa [t] using mono q hq)
  rw [Finset.sum_add_distrib, count] at delta
  have image : ∑ q ∈ Y, H q = ∑ q ∈ X, H (d q) := Finset.sum_image inj
  have total := Finset.sum_sdiff ys (f:=H)
  have small := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=H) (fun _ _ _ => Nat.zero_le _)
  have capacity : ∑ q ∈ S\Y, H q ≤ (S\Y).card * C := by
    simpa using Finset.sum_le_sum (s:=S\Y) (g:=fun _ => C) (by intro q _; exact bounded q)
  rw [Finset.card_sdiff_of_subset ys, yc] at capacity
  omega

private theorem shift_mod {m j : ℕ} (unity : (2:ℕ)^32760 ≡ 1 [MOD m]) :
    (2:ℕ)^j ≡ 2^(j%32760) [MOD m] := by
  calc 2^j = 2^(j%32760) * (2^32760)^(j/32760) := by
               rw [←pow_mul, ←pow_add, Nat.mod_add_div]
       _ ≡ 2^(j%32760) * 1^(j/32760) [MOD m] := (Nat.ModEq.refl _).mul (unity.pow _)
       _ = 2^(j%32760) := by simp

def height (h : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p%5=3 then 3+h p else if p%5=2 then 2 else if p%5=1 then 1 else 0

theorem height_bound {h : ℕ → ℕ} {C : ℕ} (bound : ∀ x, h x ≤ C) (p : ℕ) :
    height h p ≤ C+3 := by unfold height; split_ifs <;> have := bound p <;> omega

private theorem prime_safe {p : ℕ} (hp : p.Prime) (big : 8191 < p) : p.Coprime modulus := by
  have small (k : ℕ) (pos : 0 < k) (le : k ≤ 8191) : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd pos dv
    omega
  change p.Coprime (7*11*13*17*19*127*8191)
  repeat' apply Nat.Coprime.mul_right
  all_goals exact small _ (by decide) (by decide)

theorem height_step (h : ℕ → ℕ) (rank : ∀ x y : ℕ, x.Coprime modulus → y.Coprime modulus →
    ((y+1 ≡ 8*x [MOD modulus]) ∨ (y+1 ≡ 128*x [MOD modulus])) → h x < h y)
    {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (bp : 8191 < p) (bq : 8191 < q)
    (edge : q+1=2^j*p) (allowed : j=1 ∨ j=5 ∨ lifted j) :
    height h p ≤ height h q ∧ (lifted j → height h p < height h q) := by
  have nonzero (x : ℕ) (xp : x.Prime) (xb : 8191 < x) : x%5≠0 := by
    intro he
    have := (xp.dvd_iff_eq (by decide : 5≠1)).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  have pn := nonzero p pp bp
  have qn := nonzero q qp bq
  by_cases special : lifted j
  · have pair (m : ℕ) (one : 2^32760 ≡ 1 [MOD m]) :
        (q+1 ≡ 8*p [MOD m]) ∨ (q+1 ≡ 128*p [MOD m]) := by
      have a := (shift_mod (j:=j) one).mul (Nat.ModEq.refl p)
      rw [←edge] at a
      rcases special with v|v <;> rw [v] at a
      · exact Or.inl a
      · exact Or.inr a
    have hm := pair modulus (by decide +kernel)
    have five : (q+1)%5=(3*(p%5))%5 := by
      rcases pair 5 (by decide +kernel) with eq|eq <;>
        simpa only [Nat.ModEq, Nat.mul_mod, Nat.reduceMod, Nat.mod_mod] using eq
    have increase := rank p q (prime_safe pp bp) (prime_safe qp bq) hm
    have strict : height h p < height h q := by
      unfold height
      split_ifs <;> omega
    exact ⟨strict.le, fun _ => strict⟩
  · have ordinary : j=1 ∨ j=5 := by tauto
    have five : (q+1)%5=(2*(p%5))%5 := by
      rcases ordinary with v|v <;> rw [edge,v] <;> simp only [Nat.reducePow,Nat.mul_mod,Nat.reduceMod,Nat.mod_mod]
    constructor
    · unfold height
      split_ifs <;> omega
    · exact fun bad => (special bad).elim

def same_phase (q p : ℕ) := q%5=p%5 ∧ (q%5=1 ∨ q%5=3)

instance (q p : ℕ) : Decidable (same_phase q p) := by unfold same_phase; infer_instance

theorem changing_phase (h : ℕ → ℕ) {p q j : ℕ} (pp : p.Prime) (qp : q.Prime)
    (bp : 8191 < p) (bq : 8191 < q) (edge : q+1=2^j*p) (odd : Odd j)
    (changePhase : ¬same_phase q p) : height h p < height h q := by
  have nonzero (x : ℕ) (xp : x.Prime) (xb : 8191 < x) : x%5≠0 := by
    intro he
    have := (xp.dvd_iff_eq (by decide : 5≠1)).mp (Nat.dvd_iff_mod_eq_zero.mpr he)
    omega
  have pn := nonzero p pp bp
  have qn := nonzero q qp bq
  have per : (2:ℕ)^j ≡ 2^(j%4) [MOD 5] := by
    calc 2^j = 2^(j%4) * (2^4)^(j/4) := by rw [←pow_mul, ←pow_add, Nat.mod_add_div]
         _ ≡ 2^(j%4) * 1^(j/4) [MOD 5] := (Nat.ModEq.refl _).mul ((by decide : 2^4 ≡ 1 [MOD 5]).pow _)
         _ = 2^(j%4) := by simp
  have together := per.mul (Nat.ModEq.refl p)
  rw [←edge] at together
  have rem := Nat.odd_iff.mp odd
  have cases : j%4=1 ∨ j%4=3 := by omega
  have act : (q+1)%5=(2*(p%5))%5 ∨ (q+1)%5=(3*(p%5))%5 := by
    rcases cases with k|k <;> rw [k] at together
    · left; simpa only [Nat.ModEq,Nat.reducePow,Nat.mul_mod,Nat.reduceMod,Nat.mod_mod] using together
    · right; simpa only [Nat.ModEq,Nat.reducePow,Nat.mul_mod,Nat.reduceMod,Nat.mod_mod] using together
  unfold same_phase at changePhase
  unfold height
  split_ifs <;> omega

end ShiftPotential
#print axioms ShiftPotential.count_by_height
#print axioms ShiftPotential.height_step
