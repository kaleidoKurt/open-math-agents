import EvenShapeTests
import NormalizedNoSquare
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1

/-! The normalized square exclusion from PR 104419 and the prime-or-square
decomposition in PR 54930 strengthen the order condition of PR 48073.
Every residual divisor of the binary seed is one modulo four times the
exponent. One uniformly bounded such divisor suffices on either 37 branch. -/
namespace OMA.ElevenOneSeed
open Finset

abbrev Sieve (a : ℕ) := ∀d : ℕ, 1≤d → d≤400 →
  d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) → a%(2*d)≠d
abbrev Ordinary (R : Finset ℕ) := ∀p∈R,p.Prime ∧ p≠2 ∧
  p∉insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)
abbrev Support (T : Finset ℕ) := ∀p∈T,p.Prime ∧ p≠2 ∧
  p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)
abbrev Balance (a : ℕ) (T : Finset ℕ) :=
  (2^a+1)*2^21*(∏p∈T,(p+1))=2^(a+1)*(3^5*257*19)*(∏p∈T,p)
abbrev Cost (T : Finset ℕ) := (∑p∈T,(p+1).factorization 3)=5

theorem normalizedPrime {a : ℕ} {R : Finset ℕ} (mod8 : a%16=8) (high : 262≤a)
    (sieve : Sieve a) (ordinary : Ordinary R)
    (bal : (2^a+1)*2^18*(∏p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏p∈R,p))
    (budget : (∑p∈R,(p+1).factorization 3)≤6) (five : 5∈R) (nineteen : 19∈R) :
    (a/8).Prime := by
  have shape (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(ordinary p hp).1,(ordinary p hp).2.1,fun e=>(ordinary p hp).2.2 (mem_insert.mpr (Or.inl e))⟩
  have outside : Disjoint R ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) := by
    apply disjoint_left.mpr
    intro p hp bad
    apply (ordinary p hp).2.2
    rwa [show insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)=
      ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) by decide]
  rcases E11Even19.even_shape OMA.ElevenPrimeInputs.evenTests mod8 high
    (sieve 24 (by decide) (by decide) (by decide)) (sieve 40 (by decide) (by decide) (by decide))
    shape outside five nineteen bal with prime|⟨p,pp,mod3,eq,_⟩
  · exact prime
  · exact (OMA.ElevenPrimeInputs.squareImpossible mod8 high ordinary bal budget five pp mod3 eq).elim

theorem residualPrime {a : ℕ} {T : Finset ℕ} (mod8 : a%16=8) (high : 262≤a)
    (sieve : Sieve a) (pr : Support T) (balance : Balance a T) (cost : Cost T) : (a/8).Prime := by
  let R := insert 5 (insert 19 T)
  have old5 : 5∉T := fun h=>(pr 5 h).2.2 (by decide)
  have old19 : 19∉T := fun h=>(pr 19 h).2.2 (by decide)
  have first : 5∉insert 19 T := by simp [old5]
  apply normalizedPrime (R:=R) mod8 high sieve
  · intro p hp
    rcases mem_insert.mp hp with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|h
    · decide
    refine ⟨(pr p h).1,(pr p h).2.1,fun m=>(pr p h).2.2 ?_⟩
    exact (show insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ) ⊆
      ({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) by decide) m
  · dsimp only [R]
    rw [prod_insert first,prod_insert old19,prod_insert first,prod_insert old19]
    calc
      _ = 15*((2^a+1)*2^21*(∏p∈T,(p+1))) := by ring
      _ = 15*(2^(a+1)*(3^5*257*19)*(∏p∈T,p)) := congrArg (15*·) balance
      _ = _ := by ring
  · dsimp only [R]
    change (∑p∈T,(p+1).factorization 3)=5 at cost
    rw [sum_insert first,sum_insert old19,cost]
    decide +kernel
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_self _ _)

theorem dividesGap {a q : ℕ} {T : Finset ℕ} (mod8 : a%16=8) (high : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) (cost : Cost T)
    (member : q∈T) (seed : q∣2^a+1) : 4*a ∣ q-1 := by
  have prime := residualPrime mod8 high sieve pr bal cost
  have q257 : q≠257 := by
    rintro rfl
    exact (pr 257 member).2.2 (by decide)
  obtain ⟨r,rp,_,rm,div,_⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.large_seed mod8 (pr q member).1
    (pr q member).2.1 q257 sieve seed
  have eq := (Nat.prime_dvd_prime_iff_eq rp prime).mp rm
  have scale : 32*r=4*a := by omega
  rwa [scale] at div

theorem commonFactor {a q r : ℕ} {T : Finset ℕ} (mod8 : a%16=8) (high : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) (cost : Cost T)
    (qm : q∈T) (qs : q∣2^a+1) (rm : r∈T) (rs : r∣2^a+1) :
    4*a ∣ Nat.gcd (q-1) (r-1) :=
  Nat.dvd_gcd (dividesGap mod8 high sieve pr bal cost qm qs) (dividesGap mod8 high sieve pr bal cost rm rs)

theorem separated {a q r : ℕ} {T : Finset ℕ} (mod8 : a%16=8) (high : 262≤a)
    (sieve : Sieve a) (pr : Support T) (bal : Balance a T) (cost : Cost T)
    (qm : q∈T) (qs : q∣2^a+1) (rm : r∈T) (rs : r∣2^a+1) (different : q<r) :
    4*a≤r-q := by
  apply Nat.le_of_dvd (by omega)
  have d:=Nat.dvd_sub (dividesGap mod8 high sieve pr bal cost rm rs) (dividesGap mod8 high sieve pr bal cost qm qs)
  have := (pr q qm).1.two_le
  rwa [show r-1-(q-1)=r-q by omega] at d

def BoundOnePresent : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (T : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) →
    (∃! p, p ∈ T ∧ 19 ∣ p+1) →
    (∑ p ∈ T,(p+1).factorization 3 = 5) →
    37 ∈ T → ∃ q ∈ T, q ∣ 2^a+1 ∧ q ≤ A

theorem oneSeedPresent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 ↔ BoundOnePresent := by
  constructor
  · rintro ⟨A,bound⟩
    refine ⟨2^A+1,?_⟩
    intro a T m high sieve pr bal exc donor cost h37
    have capped:=bound a T m high sieve pr bal exc donor cost h37
    obtain ⟨q,mem,_,seed⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.terminal
      (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) bal h37
    exact ⟨q,mem,seed,(Nat.le_of_dvd (by positivity) seed).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) capped) 1)⟩
  · rintro ⟨B,bound⟩
    refine ⟨(B-1)/4,?_⟩
    intro a T m high sieve pr bal exc donor cost h37
    obtain ⟨q,mem,seed,small⟩:=bound a T m high sieve pr bal exc donor cost h37
    have q2:=(pr q mem).1.two_le
    have below:=Nat.le_of_dvd (show 0<q-1 by omega) (dividesGap m high sieve pr bal cost mem seed)
    omega

def BoundOneAbsent : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (T : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) →
    (∃! p, p ∈ T ∧ 19 ∣ p+1) →
    (∑ p ∈ T,(p+1).factorization 3 = 5) →
    37 ∉ T → 23 ∈ T → 31 ∈ T → ∃ q ∈ T, q ∣ 2^a+1 ∧ q ≤ A

theorem oneSeedAbsent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H3 ↔ BoundOneAbsent := by
  constructor
  · rintro ⟨A,bound⟩
    refine ⟨2^A+1,?_⟩
    intro a T m high sieve pr bal exc donor cost missing h23 h31
    have capped:=bound a T m high sieve pr bal exc donor cost missing h23 h31
    obtain ⟨q,mem,_,seed⟩:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.terminal
      (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) bal h23
    exact ⟨q,mem,seed,(Nat.le_of_dvd (by positivity) seed).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) capped) 1)⟩
  · rintro ⟨B,bound⟩
    refine ⟨(B-1)/4,?_⟩
    intro a T m high sieve pr bal exc donor cost missing h23 h31
    obtain ⟨q,mem,seed,small⟩:=bound a T m high sieve pr bal exc donor cost missing h23 h31
    have q2:=(pr q mem).1.two_le
    have below:=Nat.le_of_dvd (show 0<q-1 by omega) (dividesGap m high sieve pr bal cost mem seed)
    omega

end OMA.ElevenOneSeed
#print axioms OMA.ElevenOneSeed.normalizedPrime
#print axioms OMA.ElevenOneSeed.residualPrime
#print axioms OMA.ElevenOneSeed.dividesGap
#print axioms OMA.ElevenOneSeed.commonFactor
#print axioms OMA.ElevenOneSeed.separated
#print axioms OMA.ElevenOneSeed.oneSeedPresent
#print axioms OMA.ElevenOneSeed.oneSeedAbsent
