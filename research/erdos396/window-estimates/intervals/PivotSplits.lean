import IntervalDeficiency

namespace Erdos396.IntervalDeficiency
open Finset

private theorem carry_step {p : ℕ} (n : ℕ) :
    (n+1).factorization p + carries p (n+1) =
      (2:ℕ).factorization p + (2*n+1).factorization p + carries p n := by
  have h := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ n)
  simpa only [carries, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (show 2*(2*n+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) (Nat.succ_ne_zero _), Finsupp.add_apply] using h

/-- Matching step valuations give an identical change in the total carry count. -/
theorem translated_carry_balance {p : ℕ} (A x t : ℕ)
    (hd : ∀ j<t, (A+x+j+1).factorization p = (x+j+1).factorization p)
    (ho : ∀ j<t, (2*(A+x+j)+1).factorization p = (2*(x+j)+1).factorization p) :
    carries p (A+x+t) + carries p x = carries p (A+x) + carries p (x+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (fun j hj => hd j (by omega)) (fun j hj => ho j (by omega))
    have ht := carry_step (p := p) (A+x+t)
    have hx := carry_step (p := p) (x+t)
    rw [hd t (by omega), ho t (by omega)] at ht
    simp only [← Nat.add_assoc] at *
    omega

private theorem order_translate {p : ℕ} (hp : p.Prime) (e s r : ℕ)
    (h : r % p^e ≠ 0) : (p^e*s+r).factorization p = r.factorization p := by
  have hmod : (p^e*s+r) % p^e = r % p^e := by simp
  rw [← order_low_word hp (m := p^e*s+r) (w:=e) (hmod ▸ h), hmod, order_low_word hp h]

/-- A low block too small to send a carry across its upper boundary. -/
theorem right_pivot_split {p : ℕ} (hp : p.Prime) (e u b : ℕ) (hb : 2*b < p^e) :
    carries p (p^e*u+b) = carries p u + carries p b := by
  have ht := translated_carry_balance (p:=p) (p^e*u) 0 b (by
    intro j hj
    simpa only [Nat.add_zero, Nat.zero_add, Nat.add_assoc] using
      order_translate hp e u (j+1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)) (by
    intro j hj
    simp only [Nat.add_zero, Nat.zero_add]
    rw [show 2*(p^e*u+j)+1 = p^e*(2*u)+(2*j+1) by ring]
    exact order_translate hp e (2*u) (2*j+1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega))
  simpa [carries_scale hp,carries] using ht

/-- The reflected block at a unit core. Its only fixed correction is v_p(2). -/
theorem left_pivot_split {p : ℕ} (hp : p.Prime) (e u i : ℕ) (hu : ¬p ∣ u)
    (hi : 2*i < p^e) :
    carries p (p^e*u-i) + (2:ℕ).factorization p = carries p u + carries p (p^e-i) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by rintro rfl; simp at hu)
  let q := p^e
  have hq : 0<q := pow_pos hp.pos _
  have hsmall : 2*i < q := hi
  have base : q*v+(q-i) = q*(v+1)-i := by rw [Nat.mul_add, Nat.mul_one]; omega
  have ht := translated_carry_balance (p:=p) (q*v) (q-i) i (by
    intro j hj
    have jsmall : 0<q-i+j+1 := by omega
    have je : q-i+j+1 ≤ q := by omega
    rw [show q*v+(q-i)+j+1 = q*v+(q-i+j+1) by omega]
    by_cases eq : q-i+j+1=q
    · rw [eq, ←show q*(v+1)=q*v+q by ring, Nat.factorization_mul hq.ne' (Nat.succ_ne_zero _),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hu, Nat.add_zero]
    · exact order_translate hp e v _ (by change (q-i+j+1)%q ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)) (by
    intro j hj
    rw [show 2*(q*v+(q-i)+j)+1 = q*(2*v)+(2*(q-i+j)+1) by ring]
    apply order_translate hp
    have h1 : q ≤ 2*(q-i+j)+1 := by omega
    have h2 : 2*(q-i+j)+1 < q+q := by omega
    have h3 : q < 2*(q-i+j)+1 := by omega
    change (2*(q-i+j)+1)%q ≠ 0
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    omega)
  have hterm : q*v+(q-i)+i = q*(v+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [hterm, Nat.sub_add_cancel (by omega : i ≤ q), base] at ht
  have hqcarry : carries p q = (2:ℕ).factorization p := by
    have hh := carries_scale hp e 1
    simpa [q,carries, show Nat.centralBinom 1 = 2 by decide] using hh
  rw [carries_scale hp, hqcarry] at ht
  exact ht.symm

end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.translated_carry_balance
#print axioms Erdos396.IntervalDeficiency.right_pivot_split
#print axioms Erdos396.IntervalDeficiency.left_pivot_split
