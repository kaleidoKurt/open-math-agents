import TowerLayer

/-! The allowance in the first-power test of PR 91041 forces an exact
mass, five visits to 3 and one to 37. This also holds for odd composite
indices that pass the same necessary test. -/
namespace OMA.ElevenTowerMass
open Finset

abbrev blocked : Finset ℕ := {5,7,11,17,19,43,67,83,331,661}
abbrev eligible (v : ℕ → ℕ → ℕ) (X : ℕ) :=
  (∀r, r≠2 → v r X ≤ if r=3 then 5 else if r∈blocked then 0 else 1) ∧
  2^21*mass v X < (3^5*37*257)*X

private theorem binary_bins : ∀j : Fin 6, ∀k : Fin 2, ∀h : Fin 22,
    2^h.val < 257*3^j.val*37^k.val →
    2^21*(257*3^j.val*37^k.val) ≤ 2310687*2^h.val →
    (j.val=0 ∧ k.val=0 ∧ h.val=8) ∨ (j.val=5 ∧ k.val=1 ∧ h.val=21) := by
  decide +kernel

private theorem quantize {a t j k : ℕ} (ha : 50≤a) (hj : j≤5) (hk : k≤1)
    (lo : 2^a+1 ≤ 2^t*(257*3^j*37^k))
    (hi : 2^21*(2^t*(257*3^j*37^k)) < 2310687*(2^a+1)) :
    (j=0 ∧ k=0) ∨ (j=5 ∧ k=1 ∧ t+21=a) := by
  let c:=257*3^j*37^k
  have cb : c≤2310687 := by
    dsimp [c]
    calc _ ≤ 257*3^5*37^1 := by gcongr <;> decide
         _ = _ := by decide
  have cpos : 257 ≤ c := by
    have a3:=Nat.one_le_pow j 3 (by decide)
    have a37:=Nat.one_le_pow k 37 (by decide)
    dsimp [c]
    nlinarith only [a3,a37,Nat.mul_le_mul a3 a37]
  have tlo : 22≤t := by
    by_contra! small
    have e := Nat.pow_le_pow_right (by decide : 0<2) ha
    have f := Nat.pow_le_pow_right (by decide : 0<2) (show t≤21 by omega)
    have g := Nat.mul_le_mul f cb
    change 2^a+1≤2^t*c at lo
    norm_num1 at e g
    omega
  have tle : t≤a := by
    by_contra! small
    have p:=Nat.pow_le_pow_right (by decide : 0<2) small.le
    have h:=Nat.mul_le_mul p cpos
    change 2097152*(2^t*c)<2310687*(2^a+1) at hi
    have positive:=Nat.one_le_pow a 2 (by decide)
    omega
  let h:=a-t
  have split : 2^a=2^t*2^h := by rw [←pow_add,show t+h=a by dsimp [h];omega]
  change 2^a+1≤2^t*c at lo
  change 2097152*(2^t*c)<2310687*(2^a+1) at hi
  rw [split] at lo hi
  have below : 2^h<c := lt_of_mul_lt_mul_left' (show 2^t*2^h<2^t*c by omega)
  have above : 2097152*c ≤ 2310687*2^h := by
    by_contra! bad
    have bound:=Nat.mul_le_mul_left (2^t) (show 2310687*2^h+1≤2097152*c by omega)
    have power:=Nat.pow_le_pow_right (by decide : 0<2) tlo
    norm_num1 at power
    nlinarith only [bound,hi,power]
  have hh : h<22 := by
    by_contra! large
    have p:=Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num1 at p
    omega
  rcases binary_bins ⟨j,by omega⟩ ⟨k,by omega⟩ ⟨h,hh⟩ below above with h0|h5
  · exact Or.inl ⟨h0.1,h0.2.1⟩
  · change j=5 ∧ k=1 ∧ h=21 at h5
    refine Or.inr ⟨h5.1,h5.2.1,?_⟩
    dsimp [h] at h5
    omega

theorem first_mass {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {d : ℕ} (odd : Odd d) (big : 7≤d)
    (good : eligible v (256^d+1)) :
    v 3 (256^d+1)=5 ∧ v 37 (256^d+1)=1 ∧ v 257 (256^d+1)=1 ∧
    v 2 (256^d+1)+21=8*d := by
  let X:=256^d+1
  have nz : X≠0 := by dsimp [X]; positivity
  have power : 2^(8*d)+1=X := by dsimp [X];rw [pow_mul];rfl
  have dv : 257∣X := by
    simpa only [one_pow,show (256:ℕ)+1=257 by decide] using
      Odd.nat_add_dvd_pow_add_pow (256:ℕ) 1 odd
  obtain ⟨C,split⟩:=dv
  have cn := right_ne_zero_of_mul (split ▸ nz)
  have pieces (r : ℕ) : v r X=(if r=257 then 1 else 0)+v r C := by
    rw [split,vm _ _ _ (by decide) cn,vt _ _ (by decide : 257∈stops)]
  have cap {r} (r2 : r≠2) (r3 : r≠3) : v r X≤1 := by
    have z:=good.1 r r2
    rw [if_neg r3] at z
    split at z <;> exact z.trans (by decide)
  have cap3 : v 3 X≤5 := by simpa using good.1 3 (by decide)
  have cap37:=cap (r:=37) (by decide) (by decide)
  have cap257:=cap (r:=257) (by decide) (by decide)
  have use257 := pieces 257
  rw [if_pos rfl] at use257
  have e257 : v 257 X=1 := by omega
  have z257 : v 257 C=0 := by omega
  have massX : mass v X=2^(v 2 X)*(257*3^(v 3 X)*37^(v 37 X)) := by
    rw [mass_formula,e257,pow_one]; ring
  have lo:=mass_ge vm vt vs nz
  have hi:=good.2
  change 2097152*mass v X<2310687*X at hi
  have upper : mass v X ≤ 2*X := by omega
  rw [massX] at lo hi
  have low : 2^(8*d)+1 ≤ 2^(v 2 X)*(257*3^(v 3 X)*37^(v 37 X)) := power.trans_le lo
  have high : 2^21*(2^(v 2 X)*(257*3^(v 3 X)*37^(v 37 X))) < 2310687*(2^(8*d)+1) := by
    rw [power]; exact hi
  rcases quantize (by omega : 50≤8*d) cap3 cap37 low high with empty|full
  · have geo : C*((2:ℕ)^8+1)=2^(8*d)+1 := by rw [power,split];simp [Nat.mul_comm]
    have sub : C∣X := split ▸ dvd_mul_left C 257
    have chargedOne := charged vm vt vs (by decide : Even 8) (by decide) (show 2≤d by omega)
      (by decide : 3∣8+1) geo cn (fun r r2 r3=>by
        have z:=pieces r; have c:=cap r2 r3
        omega) (mass_part vm vt vs nz sub upper)
    have a:=pieces 3
    have b:=pieces 37
    norm_num at a b
    omega
  · exact ⟨full.1,full.2.1,e257,full.2.2⟩

end OMA.ElevenTowerMass
#print axioms OMA.ElevenTowerMass.first_mass
