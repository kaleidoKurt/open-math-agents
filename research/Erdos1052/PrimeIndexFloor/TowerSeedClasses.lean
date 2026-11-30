import TowerUniform

/-! A congruence restriction on a single residual prime factor of the
binary component. The product of all residual factors is q modulo 257.
The successor of a residual prime cannot supply 257 a second time. -/
namespace OMA.ElevenSeedClasses
open Finset ElevenUnitaryWitness

abbrev seeds (a : ℕ) (T : Finset ℕ) := T.filter (fun p=>p∣2^a+1)

private theorem quotient_mod {q C : ℕ} (odd : Odd q) (form : 256^q+1=257*C) :
    C≡q [MOD 257] := by
  obtain ⟨k,rfl⟩:=odd
  induction k generalizing C with
  | zero =>
    norm_num1 at form ⊢
    have : C=1 := by omega
    simp [this,Nat.ModEq]
  | succ k ih =>
    have divisible : 257∣256^(2*k+1)+1 := by
      simpa using Odd.nat_add_dvd_pow_add_pow (256:ℕ) 1 (show Odd (2*k+1) from ⟨k,rfl⟩)
    obtain ⟨D,hd⟩:=divisible
    have before:=ih hd
    have exp : 2*(k+1)+1=(2*k+1)+2 := by omega
    change 256^(2*(k+1)+1)+1=257*C at form
    rw [exp,pow_add] at form
    norm_num1 at form
    have step : C+255=65536*D := by omega
    have congr : C+255≡D [MOD 257] := by
      rw [step]
      simpa using (by decide : 65536≡1 [MOD 257]).mul_right D
    calc C ≡ (C+255)+2 [MOD 257] := by simp [Nat.ModEq,Nat.add_assoc]
         _ ≡ D+2 [MOD 257] := congr.add_right 2
         _ ≡ (2*k+1)+2 [MOD 257] := before.add_right 2
         _ = _ := by omega

theorem seed_form {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) :
    256^q+1=257*(∏p∈seeds (8*q) T,p) := by
  let a:=8*q
  have odd:=pr.odd_of_ne_two (by omega)
  have mod16 : a%16=8 := by obtain ⟨k,h⟩:=odd;dsimp [a];omega
  have binary : 2^a+1=256^q+1 := by dsimp [a];rw [pow_mul];rfl
  have h257 : 257∣2^a+1 := by
    rw [binary]
    simpa using Odd.nat_add_dvd_pow_add_pow (256:ℕ) 1 odd
  have free : ElevenOneSeed.Sieve a := ElevenWhole.prime_sieve pr large
  have no {r : ℕ} (rp : r.Prime) (r2 : r≠2) (sm : r<257) : ¬r∣2^a+1 := by
    intro hit
    obtain ⟨_,_,_,_,_,largeSeed⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.large_seed
      mod16 rp r2 (by omega) free hit
    omega
  rw [←binary]
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.seed_product
    (fun p hp=>⟨(sup p hp).1,by rintro rfl;exact (sup 257 hp).2.2 (by decide)⟩) bal
  · change ¬2∣2^a+1
    have h:=dvd_pow_self (2:ℕ) (by dsimp [a];omega : a≠0)
    omega
  · exact no Nat.prime_three (by decide) (by decide)
  · exact no (by decide : Nat.Prime 19) (by decide) (by decide)
  · exact h257

theorem seed_product_mod {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) :
    (∏p∈seeds (8*q) T,p)≡q [MOD 257] :=
  quotient_mod (pr.odd_of_ne_two (by omega)) (seed_form pr large sup bal)

abbrev blocked : Finset ℕ := {5,7,11,17,43,67,83,257,331,661}

theorem successor {a : ℕ} {T : Finset ℕ} (sup : Support T) (bal : Balance a T)
    {C p r : ℕ} (form : 2^a+1=257*C) (hp : p∈T) (rp : r.Prime)
    (r2 : r≠2) (r3 : r≠3) (r19 : r≠19) (hit : r∣p+1) : r∈T := by
  have cancelled : C*2^21*(∏x∈T,(x+1))=2^(a+1)*(3^5*19)*(∏x∈T,x) := by
    change (2^a+1)*2^21*(∏x∈T,(x+1))=2^(a+1)*(3^5*257*19)*(∏x∈T,x) at bal
    rw [form] at bal
    nlinarith only [bal]
  have div : r∣C*2^21*(∏x∈T,(x+1)) :=
    (hit.trans (dvd_prod_of_mem (fun x : ℕ=>x+1) hp)).mul_left _
  rw [cancelled] at div
  rcases rp.dvd_mul.mp div with bad|good
  · rcases rp.dvd_mul.mp bad with two|odd
    · exact False.elim (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two)))
    rcases rp.dvd_mul.mp odd with three|nineteen
    · exact False.elim (r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three)))
    · exact False.elim (r19 ((Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 19)).mp nineteen))
  · obtain ⟨s,hs,dv⟩:=(Prime.dvd_finsetProd_iff (S:=T) rp.prime (fun x=>x)).mp good
    exact ((Nat.prime_dvd_prime_iff_eq rp (sup s hs).1).mp dv).symm ▸ hs

private theorem out {T : Finset ℕ} (sup : Support T) {r : ℕ} (mem : r∈blocked) : r∉T :=
  fun h=>(sup r h).2.2 ((show blocked⊆ElevenTowerMass.exclusions by decide) mem)

theorem forbidden_successor {q p r : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) (hp : p∈T) (mem : r∈blocked) :
    ¬r∣p+1 := by
  have facts : ∀r∈blocked,r.Prime ∧ r≠2 ∧ r≠3 ∧ r≠19 := by decide +kernel
  obtain ⟨rr,h2,h3,h19⟩:=facts r mem
  have form:=seed_form pr large sup bal
  rw [show (256:ℕ)^q=(2:ℕ)^(8*q) by rw [pow_mul];rfl] at form
  exact fun hit=>out sup mem (successor sup bal form hp rr h2 h3 h19 hit)

theorem two_if_single_blocked {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T)
    (reject : ∀p∈T, 256^q+1=257*p → False) :
    2≤(seeds (8*q) T).card := by
  have eq:=seed_form pr large sup bal
  by_contra! small
  by_cases empty : (seeds (8*q) T).card=0
  · rw [Finset.card_eq_zero.mp empty,prod_empty,mul_one] at eq
    have b:=Nat.pow_le_pow_right (by decide : 0<256) (by omega : 2≤q)
    norm_num1 at b
    omega
  · obtain ⟨p,one⟩:=Finset.card_eq_one.mp (show (seeds (8*q) T).card=1 by omega)
    have mem : p∈seeds (8*q) T := one ▸ mem_singleton_self p
    rw [one,prod_singleton] at eq
    exact reject p (mem_filter.mp mem).1 eq

theorem two_when_minus_one {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) (residue : q%257=256) :
    2≤(seeds (8*q) T).card := by
  apply two_if_single_blocked pr large sup bal
  intro p hp single
  have c:=quotient_mod (pr.odd_of_ne_two (by omega)) single
  change p%257=q%257 at c
  have hit : 257∣p+1 := by omega
  exact forbidden_successor pr large sup bal hp (by decide : 257∈blocked) hit

end OMA.ElevenSeedClasses
#print axioms OMA.ElevenSeedClasses.seed_product_mod
#print axioms OMA.ElevenSeedClasses.forbidden_successor
#print axioms OMA.ElevenSeedClasses.two_when_minus_one
