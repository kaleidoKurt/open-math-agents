import TowerMass
import ReusableSquare

/-! A geometric layer with no visit to 3, 37 or 257 would force a
Mersenne prime with exponent divisible by three. The Mersenne bound and
the exact dyadic value are the component estimates of PR 49794. -/
namespace OMA.ElevenTowerMass
open Finset E11EightMod48

private theorem incoming {C t : ℕ} {Q : Finset ℕ} (nz : C≠0)
    (pr : ∀p∈Q,p.Prime) (eq : 2^t*(∏p∈Q,p)=C*(∏p∈Q,(p+1)))
    {r : ℕ} (rp : r.Prime) (r2 : r≠2) :
    (∑p∈Q,(p+1).factorization r) ≤ if r∈Q then 1 else 0 := by
  have factor : (∏p∈Q,p).factorization r=if r∈Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp=>(pr p hp).ne_zero)]
    calc _ = ∑p∈Q, if p=r then 1 else 0 := by
                apply sum_congr rfl
                intro p hp
                simp [(pr p hp).factorization,Finsupp.single_apply,eq_comm]
         _ = _ := by simp
  have h:=congrArg (fun x : ℕ=>x.factorization r) eq
  have off : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr (fun p h=>(pr p h).ne_zero)),
      Nat.factorization_mul nz (prod_ne_zero_iff.mpr (fun p _=>Nat.succ_ne_zero p)),
      Finsupp.add_apply,Finsupp.add_apply,factor,Nat.factorization_eq_zero_of_not_dvd off,
      Nat.factorization_prod_apply (fun p _=>Nat.succ_ne_zero p)] at h
  simp only [zero_add] at h
  change (if r∈Q then 1 else 0) = C.factorization r + (∑p∈Q,(p+1).factorization r) at h
  rw [h]; omega

theorem charged {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {b u C : ℕ} (even : Even b) (large : 3 ≤ b) (mult : 2 ≤ u) (three : 3∣b+1)
    (geom : C*(2^b+1)=2^(b*u)+1) (nz : C≠0)
    (budget : ∀r, r≠2 → r≠3 → v r C ≤ 1) (upper : mass v C ≤ 2*C) :
    1 ≤ v 3 C+v 37 C+v 257 C := by
  classical
  by_contra! zero
  have z3 : v 3 C=0 := by omega
  have z37 : v 37 C=0 := by omega
  have z257 : v 257 C=0 := by omega
  let I:=ordinary C
  let Q:=I.filter (fun p=>v p C=1)
  have cap {p} (h : p∈I) : v p C ≤ 1 := by
    have exclude:=(mem_filter.mp h).2.2
    exact budget p (fun e=>exclude (e ▸ (by decide : 2∈stops)))
      (fun e=>exclude (e ▸ (by decide : 3∈stops)))
  have compress (f : ℕ → ℕ) : weight v I f C=∏p∈Q,f p := by
    rw [show Q=I.filter (fun p=>v p C=1) by rfl,Finset.prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases one : v p C=1
    · simp [one]
    · have z : v p C=0 := by have := cap hp; omega
      simp [z]
  have mem {p} (h : p∈Q) : p∈I := (mem_filter.mp h).1
  have pr (p : ℕ) (h : p∈Q) : p.Prime := (mem_filter.mp (mem h)).2.1
  have off (p : ℕ) (h : p∈Q) : p≠2 := by
    rintro rfl
    exact (mem_filter.mp (mem h)).2.2 (by decide)
  have only : mass v C=2^(v 2 C) := by rw [mass_formula,z3,z37,z257]; simp
  have low:=mass_ge vm vt vs nz
  rw [only] at upper low
  have eq:=conserve vm vt vs C C nz (fun p _ d=>Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)
  change mass v C*weight v I id C=C*weight v I (·+1) C at eq
  rw [only,compress,compress] at eq
  change 2^(v 2 C)*(∏p∈Q,p)=C*(∏p∈Q,(p+1)) at eq
  have forest := ForestMersenneTail.forced_even_forest even large mult Q (fun p h=>⟨pr p h,off p h⟩)
  have leaf : 2^(b+1)-1∈Q := by
    apply forest
    · intro p hp r rp r2 hit
      have pos:=rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) hit
      change 0 < (p+1).factorization r at pos
      have localBound:=single_le_sum (f:=fun p : ℕ=>(p+1).factorization r) (fun _ _=>Nat.zero_le _) hp
      have total:=incoming nz pr eq rp r2
      by_contra missing
      rw [if_neg missing] at total
      omega
    · intro r hr p hp s hs one two
      by_contra distinct
      have total:=incoming nz pr eq (pr r hr) (off r hr)
      rw [if_pos hr,←add_sum_erase Q (fun k : ℕ=>(k+1).factorization r) hp] at total
      have ps:=(pr r hr).factorization_pos_of_dvd (Nat.succ_ne_zero p) one
      have ss:=(pr r hr).factorization_pos_of_dvd (Nat.succ_ne_zero s) two
      change 0 < (p+1).factorization r at ps
      change 0 < (s+1).factorization r at ss
      have localBound:=single_le_sum (f:=fun k : ℕ=>(k+1).factorization r) (fun _ _=>Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm distinct,hs⟩ : s∈Q.erase p)
      omega
    · rw [←EvenLayer.dyadic_value (by omega : 1≤b) mult geom low upper]
      have pc : 0<(C:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero nz
      have pp : 0<(∏p∈Q,(p:ℚ)) :=
        prod_pos (fun p h=>by exact_mod_cast (pr p h).pos)
      have ec : (2:ℚ)^(v 2 C)*(∏p∈Q,(p:ℚ))=(C:ℚ)*(∏p∈Q,((p:ℚ)+1)) := by
        simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
          using congrArg (fun n : ℕ=>(n:ℚ)) eq
      calc (∏p∈Q,(1+1/(p:ℚ))) = ∏p∈Q,(((p:ℚ)+1)/p) := by
              apply prod_congr rfl
              intro p h
              rw [add_div,div_self (by exact_mod_cast (pr p h).ne_zero)]
           _ = _ := by
              rw [prod_div_distrib]
              apply (div_eq_div_iff pp.ne' pc.ne').mpr
              linarith only [ec]
  exact ForestMersenneTail.exceptional_composite large three (pr _ leaf)

end OMA.ElevenTowerMass
