import TowerLayer
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2

/-! At index q^16, the eight successive q² layers each spend an odd
terminal visit. Their starting binary exponents are all 2 modulo 3.
The available budgets at 3, 37 and 257 sum to seven. -/
namespace OMA.ElevenTowerMass

private theorem bounded_tower {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {q : ℕ} (pr : q.Prime) (big : 53 ≤ q)
    (budget : ∀r, r≠2 → r≠3 → v r (256^(q^16)+1) ≤ 1)
    (three : v 3 (256^(q^16)+1) ≤ 5)
    (upper : mass v (256^(q^16)+1) ≤ 2*(256^(q^16)+1)) : False := by
  let B (i : ℕ) := 8*(q^2)^i
  let X (i : ℕ) := 2^(B i)+1
  have xpositive (i : ℕ) : 0<X i := by dsimp [X]; positivity
  have endval : X 8=256^(q^16)+1 := by
    dsimp [X,B]
    have ex : (q^2)^8=q^16 := (pow_mul q 2 8).symm
    rw [ex,pow_mul (2:ℕ) 8 (q^16),show (2:ℕ)^8=256 by decide]
  rw [←endval] at three upper budget
  have odd := pr.odd_of_ne_two (by omega)
  have oddSq : Odd (q^2) := odd.pow
  have mult : 2≤q^2 := by nlinarith
  have nxt (i : ℕ) : B (i+1)=B i*q^2 := by dsimp [B]; rw [pow_succ,←Nat.mul_assoc]
  have step (i : ℕ) : X i ∣ X (i+1) := by
    change 2^(B i)+1∣2^(B (i+1))+1
    rw [nxt,pow_mul (2:ℕ) (B i) (q^2)]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(B i) : ℕ) 1 oddSq
  have nested {i j : ℕ} (h : i≤j) : X i∣X j := by
    induction h with
    | refl => exact dvd_rfl
    | step _ h => exact h.trans (step _)
  have qnz : q%3≠0 := by
    intro h
    have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have sq : q^2%3=1 := by
    have h : q%3=1 ∨ q%3=2 := by omega
    rw [pow_two,Nat.mul_mod]
    rcases h with h|h <;> rw [h] <;> decide
  have pow3 (i : ℕ) : (q^2)^i%3=1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih,sq]
  have spend (i : ℕ) (hi : i<8) :
      v 3 (X i)+v 37 (X i)+v 257 (X i)+1 ≤ v 3 (X (i+1))+v 37 (X (i+1))+v 257 (X (i+1)) := by
    obtain ⟨C,split⟩:=step i
    have nz : C≠0 := right_ne_zero_of_mul (split ▸ (xpositive (i+1)).ne')
    have dv : C∣X 8 := (show C∣X (i+1) by rw [split]; exact dvd_mul_left _ _).trans (nested (by omega))
    have bound (r : ℕ) (r2 : r≠2) (r3 : r≠3) : v r C ≤ 1 := by
      obtain ⟨D,hd⟩:=dv
      have dz : D≠0 := right_ne_zero_of_mul (hd ▸ (xpositive 8).ne')
      have cap:=budget r r2 r3
      rw [hd,vm _ _ _ nz dz] at cap
      omega
    have geom : C*(2^(B i)+1)=2^(B i*(q^2))+1 := by
      change C*X i=_
      rw [Nat.mul_comm,←split,←nxt]
    have mul3 : 3∣B i+1 := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp [B]
      rw [Nat.add_mod,Nat.mul_mod,pow3 i]
    have isEven : Even (B i) := ⟨4*(q^2)^i,by dsimp [B]; ring⟩
    have highB : 3 ≤ B i := by
      have h : 0<(q^2)^i := pow_pos (by positivity) _
      dsimp [B]; omega
    have spent := charged vm vt vs isEven highB mult mul3 geom nz bound
      (mass_part vm vt vs (xpositive 8).ne' dv upper)
    rw [split,vm 3 _ _ (xpositive i).ne' nz,vm 37 _ _ (xpositive i).ne' nz,
        vm 257 _ _ (xpositive i).ne' nz]
    omega
  have count (i : ℕ) (hi : i≤8) : i ≤ v 3 (X i)+v 37 (X i)+v 257 (X i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := spend i (by omega)
      omega
  have eight := count 8 (by decide)
  have one := budget 37 (by decide) (by decide)
  have two := budget 257 (by decide) (by decide)
  omega

theorem tower_step :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2 := by
  intro v vm vt vs
  dsimp only
  intro q pr big _ _ _
  refine ⟨16,?_⟩
  rintro ⟨bounds,narrow⟩
  apply bounded_tower vm vt vs pr big
  · intro r r2 r3
    have h:=bounds r r2
    rw [if_neg r3] at h
    split at h <;> omega
  · simpa using bounds 3 (by decide)
  · rw [←mass_formula] at narrow
    change 2097152 * mass v (256^(q^16)+1) < 2310687 * (256^(q^16)+1) at narrow
    omega

end OMA.ElevenTowerMass
#print axioms OMA.ElevenTowerMass.tower_step
