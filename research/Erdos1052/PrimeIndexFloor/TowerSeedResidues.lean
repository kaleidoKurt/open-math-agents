import TowerSeedClasses

/-! Restrictions on the case with a single residual prime divisor.
The congruence for each row forces a forbidden prime at the first or
second successor. -/
namespace OMA.ElevenSeedClasses
open Finset ElevenUnitaryWitness

structure Row where
  period : ℕ
  residue : ℕ
  prime : ℕ
  child : ℕ
  deriving DecidableEq

def rows : List Row := [
  ⟨66,35,67,0⟩, ⟨130,49,131,11⟩, ⟨138,11,139,5⟩, ⟨166,113,167,7⟩,
  ⟨178,57,179,5⟩, ⟨178,85,1069,5⟩, ⟨186,65,373,11⟩, ⟨194,107,1553,7⟩,
  ⟨214,113,643,7⟩, ⟨238,19,239,5⟩, ⟨254,199,509,5⟩, ⟨258,161,1033,11⟩]

private abbrev valid (r : Row) :=
  (256^r.period≡1 [MOD 257*r.prime]) ∧ 257*r.prime∣256^r.residue+258 ∧
  r.prime.Prime ∧ r.prime≠2 ∧ r.prime≠3 ∧ r.prime≠19 ∧
  (r.prime∈blocked ∨ (r.child∈blocked ∧ r.child∣r.prime+1))

private theorem verified : ∀r∈rows, valid r := by decide +kernel

private theorem divides_successor {q p : ℕ} {r : Row}
    (row : valid r) (residue : q%r.period=r.residue)
    (form : 256^q+1=257*p) : r.prime∣p+1 := by
  have e:=Nat.mod_add_div q r.period
  rw [residue] at e
  have cycle:=row.1.pow (q/r.period)
  rw [one_pow] at cycle
  have power : 256^q≡256^r.residue [MOD 257*r.prime] := by
    conv_lhs => rw [←e,pow_add,pow_mul]
    simpa using cycle.mul_left (256^r.residue)
  have total:=Nat.modEq_zero_iff_dvd.mp ((power.add_right 258).trans
              (Nat.modEq_zero_iff_dvd.mpr row.2.1))
  rw [show 256^q+258=257*(p+1) by omega] at total
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<257) total

theorem two_on_rows {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) {r : Row} (mem : r∈rows)
    (residue : q%r.period=r.residue) : 2≤(seeds (8*q) T).card := by
  apply two_if_single_blocked pr large sup bal
  intro p hp single
  have proof:=verified r mem
  have hit:=divides_successor proof residue single
  obtain ⟨_,_,rp,r2,r3,r19,direct|⟨child,next⟩⟩:=proof
  · exact forbidden_successor pr large sup bal hp direct hit
  · have eq:=seed_form pr large sup bal
    rw [show (256:ℕ)^q=(2:ℕ)^(8*q) by rw [pow_mul];rfl] at eq
    have member:=successor sup bal eq hp rp r2 r3 r19 hit
    exact forbidden_successor pr large sup bal member child next

theorem seed_order {q p : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (mem : p∈seeds (8*q) T) : 32*q∣p-1 := by
  have odd:=Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  obtain ⟨hp,hit⟩:=mem_filter.mp mem
  have off : p≠257 := by rintro rfl;exact (sup 257 hp).2.2 (by decide)
  obtain ⟨t,tp,_,td,gap,_⟩:=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.large_seed
      (by omega : (8*q)%16=8) (sup p hp).1 (sup p hp).2.1 off (ElevenWhole.prime_sieve pr large) hit
  rw [show 8*q/8=q by omega] at td
  rwa [←(Nat.prime_dvd_prime_iff_eq tp pr).mp td]

def covered (q : ℕ) := q%257=256 ∨ ∃r∈rows,q%r.period=r.residue

theorem distinct_binary_primes {q : ℕ} (pr : q.Prime) (large : 53≤q)
    (good : ElevenWhole.passes (8*q)) (hit : covered q) :
    ∃u v : ℕ,u.Prime ∧ v.Prime ∧ u≠257 ∧ v≠257 ∧ u∣256^q+1 ∧ v∣256^q+1 ∧
      32*q∣u-1 ∧ 32*q∣v-1 ∧ 32*q+1≤u ∧ u+32*q≤v := by
  let T:=ElevenWhole.candidate (8*q)
  have sup : Support T := ElevenWhole.candidate_support _
  have n : 2≤(seeds (8*q) T).card := by
    rcases hit with h|⟨r,mem,h⟩
    · exact two_when_minus_one pr large sup good h
    · exact two_on_rows pr large sup good mem h
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp n
  obtain ⟨u,hu,v,hv,lt⟩ : ∃u∈seeds (8*q) T,∃v∈seeds (8*q) T,u<v := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨x,hx,y,hy,l⟩
    · exact ⟨y,hy,x,hx,l⟩
  have du:=seed_order pr large sup hu
  have dv:=seed_order pr large sup hv
  obtain ⟨mu,fu⟩:=mem_filter.mp hu
  obtain ⟨mv,fv⟩:=mem_filter.mp hv
  have pu:=(sup u mu).1
  have pv:=(sup v mv).1
  have binary : 2^(8*q)+1=256^q+1 := by rw [pow_mul];rfl
  rw [binary] at fu fv
  have low:=Nat.le_of_dvd (by have :=pu.two_le;omega : 0<u-1) du
  have diff : 32*q∣(v-1)-(u-1) := Nat.dvd_sub dv du
  have sep:=Nat.le_of_dvd (by have :=pu.two_le;omega : 0<(v-1)-(u-1)) diff
  exact ⟨u,v,pu,pv,(fun e=>(sup u mu).2.2 (e ▸ (by decide))),
    (fun e=>(sup v mv).2.2 (e ▸ (by decide))),fu,fv,du,dv,by omega,by omega⟩

end OMA.ElevenSeedClasses
#print axioms OMA.ElevenSeedClasses.seed_product_mod
#print axioms OMA.ElevenSeedClasses.forbidden_successor
#print axioms OMA.ElevenSeedClasses.two_when_minus_one
#print axioms OMA.ElevenSeedClasses.two_on_rows
#print axioms OMA.ElevenSeedClasses.distinct_binary_primes
