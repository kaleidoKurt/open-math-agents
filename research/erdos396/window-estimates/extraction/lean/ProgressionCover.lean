import Mathlib

/-! A constructive alternative to a colouring bound. Each prime and shift permits one
residue class of indices forcing a full block of carries along any infinite progression. -/
namespace Erdos396.Progression
open Finset

/-- The shifted endpoint is defined and has fewer than b carries in base p. -/
def LowCarry (p j b n : ℕ) : Prop := j ≤ n ∧ (n-j).centralBinom.factorization p < b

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

/-- A block of b digits equal to p−1 above the first e digits forces b carries. -/
theorem carries_of_quotient {p n e b : ℕ} (hp : p.Prime) (h : p^b ∣ n/p^e + 1) :
    b ≤ n.centralBinom.factorization p := by
  apply valuation_of_carry_interval (t := e) hp
  intro k hk hkb
  let q := p^k
  have hq : 2 ≤ q := by
    apply hp.two_le.trans
    simpa [q] using (Nat.pow_le_pow_right hp.pos hk : p^1 ≤ p^k)
  have hd : q ∣ n/p^e + 1 := (Nat.pow_dvd_pow p hkb).trans h
  have hm : n/p^e + 1 ≡ (q-1)+1 [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : n/p^e % q = (q-1)%q := Nat.ModEq.add_right_cancel' 1 hm
  have hr : n/p^e % q = q-1 := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  have hmul := Nat.mul_div_le (n % (p^e*q)) (p^e)
  rw [Nat.mod_mul_right_div_self,hr] at hmul
  rw [pow_add]
  change p^e*q ≤ 2*(n % (p^e*q))
  calc
    p^e*q ≤ p^e*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(p^e*(q-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmul

private theorem residue_zero {m u : ℕ} (hm : 0 < m) (hu : m.Coprime u) (v : ℕ) :
    ∃ k < m, (v+u*k)%m = 0 := by
  let f (x : Fin m) : Fin m := ⟨(v+u*x.val)%m,Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hc : v+u*x.val ≡ v+u*y.val [MOD m] := congrArg Fin.val h
    have hxy := (Nat.ModEq.add_left_cancel' v hc).cancel_left_of_coprime hu
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hxy
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp hinj) (⟨0,hm⟩ : Fin m)
  exact ⟨k,k.isLt,congrArg Fin.val hk⟩

/-- On every positive-step progression one index class modulo p^b avoids LowCarry.
The definition also treats the terms below the shift. -/
theorem escape_one (a d p j b : ℕ) (hd : 0 < d) (hp : p.Prime) :
    ∃ t < p^b, ∀ s : ℕ, ¬ LowCarry p j b (a+d*(t+p^b*s)) := by
  obtain ⟨e,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  let q := p^e
  let m := p^b
  let z := a + q*(m*j) - j
  have hq : 0 < q := pow_pos hp.pos _
  have hm : 0 < m := pow_pos hp.pos _
  have hu' : m.Coprime u := ((hp.coprime_iff_not_dvd).mpr hu).pow_left b
  obtain ⟨t,ht,htt⟩ := residue_zero hm hu' (z/q+1)
  refine ⟨t,ht,?_⟩
  intro s ⟨hj,hbad⟩
  let n := a+d*(t+m*s)-j
  have hpad : j ≤ q*(m*j) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  change j ≤ a+d*(t+m*s) at hj
  have hident : z+d*(t+m*s) = n+q*(m*j) := by dsimp [z,n]; omega
  have hstep : d*(t+m*s) = q*(u*(t+m*s)) := by rw [hdu]; dsimp [q]; ring
  have hquo := congrArg (fun x : ℕ => x/q) hident
  change (z+d*(t+m*s))/q = (n+q*(m*j))/q at hquo
  rw [hstep,Nat.add_mul_div_left _ _ hq,Nat.add_mul_div_left _ _ hq] at hquo
  have hh : (n/q+1)%m = 0 := calc
    (n/q+1)%m = (n/q+m*j+1)%m := by
      rw [show n/q+m*j+1 = n/q+1+m*j by ring,Nat.add_mul_mod_self_left]
    _ = (z/q+u*(t+m*s)+1)%m := by rw [hquo]
    _ = ((z/q+1+u*t)+m*(u*s))%m := by ring_nf
    _ = 0 := by rw [Nat.add_mul_mod_self_left]; exact htt
  exact (Nat.not_lt_of_ge (carries_of_quotient (e:=e) hp (Nat.dvd_of_mod_eq_zero hh))) hbad

/-- A finite family leaves a complete index class free on every arithmetic progression.
The explicit modulus is independent of the locations of the shifts and the input progression. -/
theorem escape_finite (S : Finset (ℕ × ℕ)) (b : ℕ) (hS : ∀ c ∈ S, c.1.Prime)
    (a d : ℕ) (hd : 0 < d) :
    ∃ t < ∏ c ∈ S, c.1^b, ∀ s : ℕ, ∀ c ∈ S,
      ¬ LowCarry c.1 c.2 b (a+d*(t+(∏ c ∈ S, c.1^b)*s)) := by
  classical
  induction S using Finset.induction_on generalizing a d with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert c S hc ih =>
    obtain ⟨p,j⟩ := c
    have hp : p.Prime := hS _ (mem_insert_self ..)
    obtain ⟨v,hv,he⟩ := escape_one a d p j b hd hp
    have hq : 0 < p^b := pow_pos hp.pos _
    obtain ⟨w,hw,hs⟩ := ih (fun c hc => hS _ (mem_insert_of_mem hc))
      (a+d*v) (d*(p^b)) (Nat.mul_pos hd hq)
    rw [Finset.prod_insert hc]
    let R := ∏ c ∈ S, c.1^b
    refine ⟨v+p^b*w,?_,?_⟩
    · calc
        v+p^b*w < p^b*(w+1) := by rw [Nat.mul_succ]; omega
        _ ≤ p^b*R := Nat.mul_le_mul_left _ hw
    · intro s c hc'
      have ha : a+d*(v+p^b*w+(p^b*R)*s) = a+d*(v+p^b*(w+R*s)) := by ring
      have hb : a+d*(v+p^b*w+(p^b*R)*s) = a+d*v+(d*p^b)*(w+R*s) := by ring
      rcases mem_insert.mp hc' with rfl | h
      · exact ha ▸ he (w+R*s)
      · exact hb ▸ hs s c h

/-- Explicit obstruction to containing a whole progression in a finite union. -/
theorem finite_cover_excludes_AP (S : Finset (ℕ × ℕ)) (b : ℕ) (hS : ∀ c ∈ S, c.1.Prime)
    (E : Set ℕ) (hE : ∀ n ∈ E, ∃ c ∈ S, LowCarry c.1 c.2 b n)
    (a d : ℕ) (hd : 0 < d) :
    ∃ t < ∏ c ∈ S, c.1^b, a+d*t ∉ E := by
  obtain ⟨t,ht,he⟩ := escape_finite S b hS a d hd
  refine ⟨t,ht,?_⟩
  intro hn
  obtain ⟨c,hc,h⟩ := hE _ hn
  exact he 0 c hc (by simpa using h)

/-- In the original zero-carry case, the obstruction length is the product of the primes
with one copy for each listed shift. -/
theorem finite_no_dvd_cover_excludes_AP (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, c.1.Prime)
    (E : Set ℕ) (hE : ∀ n ∈ E, ∃ c ∈ S, c.2 ≤ n ∧ ¬ c.1 ∣ (n-c.2).centralBinom)
    (a d : ℕ) (hd : 0 < d) :
    ∃ t < ∏ c ∈ S, c.1, a+d*t ∉ E := by
  have hlow : ∀ n ∈ E, ∃ c ∈ S, LowCarry c.1 c.2 1 n := by
    intro n hn
    obtain ⟨c,hc,hj,hp⟩ := hE n hn
    exact ⟨c,hc,hj,by simp [Nat.factorization_eq_zero_of_not_dvd hp]⟩
  simpa using finite_cover_excludes_AP S 1 hS E hlow a d hd

end Erdos396.Progression

#print axioms Erdos396.Progression.escape_one
#print axioms Erdos396.Progression.escape_finite
#print axioms Erdos396.Progression.finite_cover_excludes_AP
#print axioms Erdos396.Progression.finite_no_dvd_cover_excludes_AP
