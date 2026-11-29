import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! # A divisor retaining both prime-power components

The product formula for the unitary divisor sum is due to Adam M. Carter's
registered reduction. In the four-modulo-eight case its propagation lemmas
force 313, 157 and 79. Taking the factors simultaneously preserves their
multiplicity, even when a factor appears in more than one successor.
-/

namespace FiveRemainder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem restore {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ck2 : Nat.Coprime 2 k) (ck5 : Nat.Coprime 5 k)
    (raw : (2^(padicValNat 2 n)+1)*(1+5^(n.factorization 5))*k ∣ 2*n) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    2^a*5^e*((2^a+1)/5^((2^a+1).factorization 5))*((1+5^e)/2)*k ∣ n := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let x := 2^a+1
  let y := 1+5^e
  let u := x/5^(x.factorization 5)
  let v := y/2
  have two := two_dvd_of_isUnitaryPerfect hn
  have apos : 0<a := by
    simpa [a,←Nat.factorization_def n Nat.prime_two] using
      (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two)
  have du : u∣x := Nat.ordCompl_dvd x 5
  have two_a : 2∣2^a := dvd_pow_self 2 apos.ne'
  have cu2 : Nat.Coprime 2 u := Nat.Coprime.of_dvd_right du
    (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣x by dsimp [x]; omega))
  have five : Nat.Prime 5 := by decide
  have cu5 : Nat.Coprime 5 u := Nat.coprime_ordCompl five (by dsimp [x]; positivity)
  have ym : 5^e%4=1 := by
    simpa [Nat.ModEq] using (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
  have half : 2*v=y := by dsimp [y,v]; omega
  have cv2 : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr
    (by dsimp [v,y]; omega)
  have cv5 : Nat.Coprime 5 v := by
    apply Nat.Coprime.of_dvd_right (show v∣y from ⟨2,by rw [←half];ring⟩)
    by_cases ze : e=0
    · simpa only [y,ze,pow_zero] using (show Nat.Coprime 5 (1+1) by decide)
    · have d := dvd_pow_self 5 ze
      exact five.coprime_iff_not_dvd.mpr (show ¬5∣y by dsimp [y]; omega)
  have factors : u*v*k∣n := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
    apply Dvd.dvd.trans _ raw
    change 2*(u*v*k)∣x*y*k
    rw [show 2*(u*v*k)=u*(2*v)*k by ring,half]
    exact mul_dvd_mul (mul_dvd_mul du (dvd_refl y)) (dvd_refl k)
  have core2 : 2^a∣n := by
    apply (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
    simp [a,Nat.factorization_def n Nat.prime_two]
  have core5 : 5^e∣n := (five.pow_dvd_iff_le_factorization hn.2.ne').mpr le_rfl
  have core := (((show Nat.Coprime 2 5 by decide).pow_left a).pow_right e).mul_dvd_of_dvd_of_dvd core2 core5
  have cp2 := ((cu2.mul_right cv2).mul_right ck2).pow_left a
  have cp5 := ((cu5.mul_right cv5).mul_right ck5).pow_left e
  simpa only [Nat.mul_assoc] using (cp2.mul_left cp5).mul_dvd_of_dvd_of_dvd core factors

theorem two_seed_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    let beta := (2^a+1).factorization 5
    2^a*5^e*((2^a+1)/5^beta)*((1+5^e)/2) ∣ n := by
  have m2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(simple_of_unique_repeated hn.2.ne' hs).1,hn.2.ne'⟩
  have sub : ({2,5}:Finset ℕ)⊆n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have p:=Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [prod_eq_two_mul hn] at p
  simpa only [Nat.mul_one] using restore hn (k:=1) (by decide) (by decide)
    (by simpa [Finset.prod_insert,Nat.factorization_def n Nat.prime_two,Nat.add_comm 1 (2^_)] using p)

set_option maxRecDepth 12000 in
theorem augmented_seed_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5%8=4) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    let beta := (2^a+1).factorization 5
    2^a*5^e*((2^a+1)/5^beta)*((1+5^e)/2)*12403 ∣ n := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨hp,_,eqn⟩ := setup hn hs
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hp (hK5 _) eqn
  have first := seed 313 (by norm_num) (by decide) (by decide)
    ((by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul he))
  have second := child 157 (by norm_num) (by decide) (by decide) 313 first (by decide)
  have third := child 79 (by norm_num) (by decide) (by decide) 157 second (by decide)
  obtain ⟨d5,simples⟩ := simple_of_unique_repeated hn.2.ne' hs
  have m2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have m5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,d5,hn.2.ne'⟩
  have m313:=Finset.mem_of_mem_erase (Finset.mem_filter.mp first).1
  have m157:=Finset.mem_of_mem_erase (Finset.mem_filter.mp second).1
  have m79:=Finset.mem_of_mem_erase (Finset.mem_filter.mp third).1
  have sub : ({2,5,313,157,79}:Finset ℕ)⊆n.primeFactors := by
    intro p h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have pr:=Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [prod_eq_two_mul hn] at pr
  simp [Finset.prod_insert,simples 313 m313 (by decide) (by decide),
    simples 157 m157 (by decide) (by decide),simples 79 m79 (by decide) (by decide),
    Nat.factorization_def n Nat.prime_two] at pr
  apply restore hn (k:=12403) (by decide) (by decide)
  obtain ⟨t,ht⟩ := pr
  exact ⟨320*t,by rw [ht];ring⟩

end FiveRemainder
#print axioms FiveRemainder.two_seed_product
#print axioms FiveRemainder.augmented_seed_product

namespace FiveRemainder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Preserve both seed factors together with any part coprime to ten of
the shifted product of a finite set of known simple prime divisors. -/
theorem known_shift_product {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (H : Finset ℕ)
    (members : ∀ p ∈ H, p.Prime ∧ p≠2 ∧ p≠5 ∧ p∣n)
    (ck2 : Nat.Coprime 2 k) (ck5 : Nat.Coprime 5 k)
    (hk : k ∣ ∏ p ∈ H, (p+1)) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    2^a*5^e*((2^a+1)/5^((2^a+1).factorization 5))*((1+5^e)/2)*k ∣ n := by
  classical
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have fiv : 5∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,(simple_of_unique_repeated hn.2.ne' hs).1,hn.2.ne'⟩
  have all : H ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(members p hp).1,(members p hp).2.2.2,hn.2.ne'⟩
  have no2 : 2∉H := fun h => (members 2 h).2.1 rfl
  have no5 : 5∉H := fun h => (members 5 h).2.2.1 rfl
  have sub : insert 2 (insert 5 H) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨two,Finset.insert_subset_iff.mpr ⟨fiv,all⟩⟩
  have localProduct : ∏ p ∈ H, (1+p^n.factorization p) = ∏ p ∈ H, (p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have one := (simple_of_unique_repeated hn.2.ne' hs).2 p (all hp)
      (members p hp).2.1 (members p hp).2.2.1
    rw [one,pow_one,Nat.add_comm]
  have raw := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [prod_eq_two_mul hn,Finset.prod_insert (by simp [no2]),Finset.prod_insert no5,localProduct] at raw
  apply restore hn ck2 ck5
  simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (2^_), Nat.mul_assoc] using
    (Nat.mul_dvd_mul_left (1+2^n.factorization 2) (Nat.mul_dvd_mul_left (1+5^n.factorization 5) hk)).trans raw

end FiveRemainder
#print axioms FiveRemainder.known_shift_product
