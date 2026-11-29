import SquareSubmission
/-!
# Bounded exponents and bounded residual prime divisors in the exponent-eleven case

Square multiplier elimination comes from `multiplier_is_prime`. The two-adic order
argument uses Mathlib's Fermat-factor lemma twice, the second time with a square
root of two modulo the candidate prime.
-/

namespace OMA.ElevenBoundedSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.ElevenSquareBand

/-- The exact admissible integers in the registered H3 statement. -/
def Candidate (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧
    (∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧
    n.factorization 3=11 ∧ padicValNat 2 n%16=8 ∧ 262≤padicValNat 2 n ∧
    (∀d : ℕ, 1≤d → d≤400 → d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) →
      padicValNat 2 n%(2*d)≠d)

/-- The residual prime must differ from the initial factor 257. -/
def Seed (a q : ℕ) : Prop := q.Prime ∧ q≠257 ∧ q∣2^a+1

private theorem no_square_257 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11) :
    ¬257*257∣2^(padicValNat 2 n)+1 := by
  have hn0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun h2 =>
      hr3 ((repeated r).mp ⟨prime,hr2,(prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one perfect h3 (by norm_num) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at bal
  exact (facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal).2.2.2.2.1
    257 (by norm_num) (by decide) (by decide)

/-- Every admissible n has a residual prime bounded by its stripped numerator. -/
theorem exists_seed {n : ℕ} (h : Candidate n) :
    ∃q, Seed (padicValNat 2 n) q ∧ q≤(2^(padicValNat 2 n)+1)/257 := by
  obtain ⟨perfect,repeated,eleven,mod16,large,_⟩:=h
  let a := padicValNat 2 n
  let p := 2*(a/16)+1
  have form : a=8*p := by dsimp [p,a] at *; omega
  have odd : Odd p := ⟨a/16,rfl⟩
  let S := (2^a+1)/257
  have eq : S*257=2^a+1 := by
    dsimp only [S]
    rw [form]
    exact E11EightMod48.ElevenEight.initial_form odd
  have bound : 512≤(2:ℕ)^a :=
    Nat.pow_le_pow_right (n:=2) (i:=9) (by decide) (show 9≤padicValNat 2 n by omega)
  have size : 1<S := by omega
  let q := S.minFac
  have qp := Nat.minFac_prime (show S≠1 by omega)
  have dvd : q∣S := Nat.minFac_dvd _
  have n257 : q≠257 := by
    intro hq
    have bad : 257*257∣2^a+1 := eq ▸ (mul_dvd_mul (hq ▸ dvd) (dvd_refl 257))
    exact no_square_257 perfect repeated eleven bad
  have small : q≤S := Nat.le_of_dvd (show 0<S by omega) dvd
  exact ⟨q,⟨qp,n257,eq ▸ dvd.mul_right 257⟩,small⟩

/-- Every noninitial seed q at a=8p is one modulo 32p. -/
theorem seed_progression {p q : ℕ} (pp : p.Prime) (odd : Odd p) (hq : Seed (8*p) q) :
    32*p∣q-1 := by
  obtain ⟨qp,exception,seed⟩ := hq
  have nz : 8*p≠0 := Nat.mul_ne_zero (by decide) pp.ne_zero
  have q2 : q≠2 := (even_two.pow_of_ne_zero nz).add_one.ne_two_of_dvd_nat seed
  let : Fact q.Prime := ⟨qp⟩
  have raw := (ZMod.natCast_eq_zero_iff _ q).2 seed
  push_cast at raw
  have wrapped : (-(256:ZMod q))^p=1 := by
    rw [pow_mul] at raw
    rw [odd.neg_pow]
    norm_num at raw
    linear_combination -raw
  have unit : (-256:ZMod q)≠0 := by intro z; simp [z,pp.ne_zero] at wrapped
  have ordD := orderOf_dvd_iff_pow_eq_one.mpr wrapped
  have pd : p∣q-1 := by
    rcases (Nat.dvd_prime pp).mp ordD with one | full
    · have collapse := orderOf_eq_one_iff.mp one
      have z : ((257:ℕ):ZMod q)=0 := by push_cast; linear_combination -collapse
      exact (exception ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 257)).mp
        ((ZMod.natCast_eq_zero_iff _ q).mp z))).elim
    · rw [←full]
      exact ZMod.orderOf_dvd_card_sub_one unit
  have dw : q∣(2^p)^(2^3)+1 := by simpa only [←pow_mul,show 2^3=8 by decide,Nat.mul_comm p 8] using seed
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 dw
  norm_num only [Nat.reduceAdd,Nat.reducePow] at hk
  have qm : q%8=1 := by omega
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl qm)
  have hs : (y^p)^16=(2:ZMod q)^(8*p) := by
    calc (y^p)^16 = (y^2)^(8*p) := by rw [←pow_mul,←pow_mul]; congr 1; omega
         _ = _ := by rw [sq,←hy]
  have dw' : q∣(y^p).val^(2^4)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_add,Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one]
    change (y^p)^16+1=0
    rw [hs]
    exact raw
  obtain ⟨k',hk'⟩ := Nat.pow_pow_add_primeFactors_one_lt qp q2 dw'
  norm_num only [Nat.reduceAdd,Nat.reducePow] at hk'
  have d32 : 32∣q-1 := ⟨k',by omega⟩
  have cp : Nat.Coprime p 32 := by
    have cp2 := Nat.coprime_two_right.mpr odd
    exact cp2.pow_right 5
  exact cp.symm.mul_dvd_of_dvd_of_dvd d32 pd

theorem candidate_seed_progression {n q : ℕ} (h : Candidate n) (seed : Seed (padicValNat 2 n) q) :
    4*padicValNat 2 n∣q-1 := by
  obtain ⟨perfect,repeated,eleven,mod16,large,_⟩:=h
  let a := padicValNat 2 n
  let p := 2*(a/16)+1
  have form : a=8*p := by dsimp [p,a] at *; omega
  have odd : Odd p := ⟨a/16,rfl⟩
  have pp := multiplier_is_prime perfect repeated eleven form odd large
  have d := seed_progression pp odd (q:=q) (form ▸ seed)
  change 4*a ∣ q-1
  rwa [form,show 4*(8*p)=32*p by ring]

/-- Bounding all exponents by A bounds one residual prime by (2^A+1)/257. -/
theorem bounded_seed_of_exponent {A : ℕ} (hb : ∀n, Candidate n → padicValNat 2 n≤A) :
    ∀n, Candidate n → ∃q, Seed (padicValNat 2 n) q ∧ q≤(2^A+1)/257 := by
  intro n hn
  obtain ⟨q,hq,le⟩:=exists_seed hn
  exact ⟨q,hq,le.trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (hb n hn)) 1))⟩

/-- A seed bounded by C bounds every exponent by (C-1)/4. -/
theorem exponent_of_bounded_seed {C : ℕ} (hc : ∀n, Candidate n →
    ∃q, Seed (padicValNat 2 n) q ∧ q≤C) :
    ∀n, Candidate n → padicValNat 2 n≤(C-1)/4 := by
  intro n hn
  obtain ⟨q,hq,le⟩:=hc n hn
  have d := candidate_seed_progression hn hq
  have qp := hq.1.two_le
  have lower := Nat.le_of_dvd (by omega) d
  omega

/-- The registered H3 statement with its sieve is equivalent to a uniform bound on one seed. -/
theorem registered_iff_bounded_seed :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 ↔
    ∃ C : ℕ, ∀n, Candidate n → ∃q, Seed (padicValNat 2 n) q ∧ q≤C := by
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨_,bounded_seed_of_exponent (A:=A)
      (fun n ⟨perfect,repeated,eleven,mod16,large,sieve⟩ =>
        hA n perfect repeated eleven mod16 large sieve)⟩
  · rintro ⟨C,hC⟩
    exact ⟨_,fun n perfect repeated eleven mod16 large sieve =>
      exponent_of_bounded_seed (C:=C) hC n ⟨perfect,repeated,eleven,mod16,large,sieve⟩⟩

#print axioms exists_seed
#print axioms seed_progression
#print axioms candidate_seed_progression
#print axioms registered_iff_bounded_seed
end OMA.ElevenBoundedSeed
