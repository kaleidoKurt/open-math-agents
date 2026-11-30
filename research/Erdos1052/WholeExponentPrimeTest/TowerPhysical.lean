import TowerFirstMass

/-! Reconstruct the exact 37-present normalized configuration from its
visit test. The support consists of the nonterminal primes that were
visited, together with 37. -/
namespace OMA.ElevenTowerMass
open Finset

abbrev exclusions : Finset ℕ := {3,5,7,11,17,19,43,67,83,257,331,661}
structure Physical (a : ℕ) (T : Finset ℕ) : Prop where
  support : ∀p∈T,p.Prime ∧ p≠2 ∧ p∉exclusions
  balance : (2^a+1)*2^21*(∏p∈T,(p+1))=2^(a+1)*(3^5*257*19)*(∏p∈T,p)
  locks : ∀p∈T,¬5∣p+1 ∧ ¬257∣p+1
  donor : ∃!p,p∈T ∧ 19∣p+1
  cost : (∑p∈T,(p+1).factorization 3)=5
  present : 37∈T

private theorem valuations {X t : ℕ} {Q : Finset ℕ} (nz : X≠0)
    (pr : ∀p∈Q,p.Prime)
    (balance : X*(∏p∈Q,(p+1))=(2^t*(3^5*37*257))*(∏p∈Q,p))
    {r : ℕ} (rp : r.Prime) (r2 : r≠2) (off : r∉Q) :
    X.factorization r+(∑p∈Q,(p+1).factorization r)=(3^5*37*257:ℕ).factorization r := by
  have empty : (∏p∈Q,p).factorization r=0 := by
    rw [Nat.factorization_prod_apply (fun p h=>(pr p h).ne_zero)]
    apply sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd (fun d=>off (((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp d) ▸ hp))
  have pow : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  have eq:=congrArg (fun n : ℕ=>n.factorization r) balance
  rw [Nat.factorization_mul nz (prod_ne_zero_iff.mpr (fun p _=>show p+1≠0 by omega)),
      Nat.factorization_mul (by positivity : 2^t*(3^5*37*257)≠0) (prod_ne_zero_iff.mpr (fun p h=>(pr p h).ne_zero)),
      Nat.factorization_mul (by positivity : 2^t≠0) (by decide : (3^5*37*257:ℕ)≠0),
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,empty,
      Nat.factorization_eq_zero_of_not_dvd pow,zero_add,add_zero,
      Nat.factorization_prod_apply (fun p _=>show p+1≠0 by omega)] at eq
  exact eq

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem physical_of_good {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {d : ℕ} (odd : Odd d) (big : 7≤d) (good : eligible v (256^d+1)) :
    ∃T,Physical (8*d) T := by
  classical
  let X:=256^d+1
  let I:=ordinary X
  let Q:=I.filter (fun p=>v p X=1)
  have nz : X≠0 := by dsimp [X];positivity
  obtain ⟨three,thirtyseven,e257,count⟩:=first_mass vm vt vs odd big good
  have mem {p} (hp : p∈Q) := (mem_filter.mp hp).1
  have pr (p : ℕ) (h : p∈Q) : p.Prime := (mem_filter.mp (mem h)).2.1
  have absent : ∀p∈stops,p∉Q := fun _ hs h=>(mem_filter.mp (mem h)).2.2 hs
  have avoid (p : ℕ) (h : p∈Q) : p∉exclusions := by
    intro bad
    have union : exclusions=blocked∪({3,257}:Finset ℕ) := by decide
    rw [union,mem_union] at bad
    rcases bad with bad|bad
    · have pos := (mem_filter.mp h).2
      have p2 : p≠2 := by rintro rfl;exact absent 2 (by decide) h
      have p3 : p≠3 := by rintro rfl;exact absent 3 (by decide) h
      have cap:=good.1 p p2
      rw [if_neg p3,if_pos bad] at cap
      change v p X≤0 at cap
      change v p X=1 at pos
      omega
    · exact absent p ((show ({3,257}:Finset ℕ)⊆stops by decide) bad) h
  have comp (f : ℕ → ℕ) : weight v I f X=∏p∈Q,f p := by
    rw [show Q=I.filter (fun p=>v p X=1) by rfl,prod_filter]
    apply prod_congr rfl
    intro p memI
    by_cases one : v p X=1
    · simp [one]
    · have off:=(mem_filter.mp memI).2.2
      have p2 : p≠2 := by rintro rfl; exact off (by decide)
      have p3 : p≠3 := by rintro rfl; exact off (by decide)
      have h:=good.1 p p2
      rw [if_neg p3] at h
      change v p X ≤ _ at h
      have z : v p X=0 := by split at h <;> omega
      simp [z]
  have eq:=conserve vm vt vs X X nz (fun _ _ dv=>Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dv)
  change mass v X*weight v I id X=X*weight v I (·+1) X at eq
  rw [comp,comp,mass_formula,three,thirtyseven,e257] at eq
  have bal : X*(∏p∈Q,(p+1))=(2^(v 2 X)*(3^5*37*257))*(∏p∈Q,p) := by
    simpa only [id_eq,pow_one,mul_assoc] using eq.symm
  have asX : 2^(8*d)+1=X := by dsimp [X];rw [pow_mul];rfl
  have no5:=valuations nz pr bal (by decide : Nat.Prime 5) (by decide) (fun h=>avoid 5 h (by decide))
  have no19:=valuations nz pr bal (by decide : Nat.Prime 19) (by decide) (fun h=>avoid 19 h (by decide))
  have at257:=valuations nz pr bal (by decide : Nat.Prime 257) (by decide) (absent 257 (by decide))
  have at3:=valuations nz pr bal Nat.prime_three (by decide) (absent 3 (by decide))
  rw [show (3^5*37*257:ℕ).factorization 5=0 by decide +kernel] at no5
  rw [show (3^5*37*257:ℕ).factorization 19=0 by decide +kernel] at no19
  rw [show (3^5*37*257:ℕ).factorization 257=1 by decide +kernel] at at257
  rw [show (3^5*37*257:ℕ).factorization 3=5 by decide +kernel] at at3
  have dv257 : 257∣X := by simpa only [one_pow,show (256:ℕ)+1=257 by decide] using
      Odd.nat_add_dvd_pow_add_pow (256:ℕ) 1 odd
  have pos257 := (by decide : Nat.Prime 257).factorization_pos_of_dvd nz dv257
  have free {r : ℕ} (rp : r.Prime) (none : (∑p∈Q,(p+1).factorization r)=0) :
      ∀p∈Q,¬r∣p+1 := by
    intro p h divides
    have pos : 0<(p+1).factorization r := rp.factorization_pos_of_dvd (by omega) divides
    have bound:=single_le_sum (f:=fun p : ℕ=>(p+1).factorization r) (fun _ _=>Nat.zero_le _) h
    omega
  have no3 : ¬3∣X := by
    intro hit
    have z:=Nat.mod_eq_zero_of_dvd hit
    dsimp [X] at z
    rw [Nat.add_mod,Nat.pow_mod 256] at z
    norm_num at z
  rw [Nat.factorization_eq_zero_of_not_dvd no3,zero_add] at at3
  have out := absent 37 (by decide)
  refine ⟨insert 37 Q,?_,?_,?_,?_,?_,mem_insert_self _ _⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · decide
    · exact ⟨pr p h,fun e=>absent 2 (by decide) (e ▸ h),avoid p h⟩
  · rw [prod_insert out,prod_insert out]
    have exponent : 2^(v 2 X)*2^21=2^(8*d) := by rw [←pow_add,count]
    calc _ = 2^21*38*(X*(∏p∈Q,(p+1))) := by rw [asX]; ring
         _ = _ := by rw [bal,pow_succ (2:ℕ) (8*d),←exponent];ring
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · decide
    · exact ⟨free (by decide : Nat.Prime 5) (by omega) p h,
              free (by decide : Nat.Prime 257) (by omega) p h⟩
  · refine ⟨37,⟨mem_insert_self _ _,by decide⟩,?_⟩
    rintro p ⟨hp,hit⟩
    rcases mem_insert.mp hp with eq|h
    · exact eq
    · exact (free (by decide : Nat.Prime 19) (by omega) p h hit).elim
  · rw [sum_insert out,at3]; decide +kernel

end OMA.ElevenTowerMass
#print axioms OMA.ElevenTowerMass.physical_of_good
