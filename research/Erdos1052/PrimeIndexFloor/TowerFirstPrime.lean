import TowerPhysical
import TowerObstruction
import OneSeed

/-! A surviving rough index is prime. For prime indices the first-power
test and the original 37-present bound are equivalent. -/
namespace OMA.ElevenTowerMass
open Finset
private abbrev rough (d : ℕ) := ∀p,p.Prime → p∣d → 53≤p

private theorem sieve {d : ℕ} (clean : rough d) : ElevenOneSeed.Sieve (8*d) := by
  intro m positive upper off equal
  let k:=(8*d)/(2*m)
  have rem:=Nat.mod_add_div (8*d) (2*m)
  rw [equal] at rem
  have form : 8*d=m*(2*k+1) := by dsimp [k];nlinarith only [rem]
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  have cop : (8:ℕ).Coprime (2*k+1) := (Nat.coprime_two_left.mpr odd).pow_left 3
  have eight : 8∣m := cop.dvd_of_dvd_mul_right (form ▸ dvd_mul_right 8 d)
  obtain ⟨f,eq⟩:=eight
  have product : d=f*(2*k+1) := by rw [eq] at form;nlinarith only [form]
  have one : f=1 := by
    by_contra no
    obtain ⟨p,pr,hit⟩:=Nat.exists_prime_and_dvd no
    have pf:=Nat.le_of_dvd (show 0<f by omega) hit
    have pd : p∣d := product ▸ hit.mul_right _
    have high:=clean p pr pd
    omega
  apply off
  rw [eq,one]; decide

theorem good_index_prime {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {d : ℕ} (odd : Odd d) (high : 53≤d) (clean : rough d) (good : eligible v (256^d+1)) :
    d.Prime := by
  obtain ⟨T,h⟩:=physical_of_good vm vt vs odd (by omega) good
  have mod16 : 8*d%16=8 := by obtain ⟨j,hj⟩:=odd;omega
  have pp:=ElevenOneSeed.residualPrime (T:=T) mod16 (by omega) (sieve clean)
    h.support h.balance h.cost
  simpa using pp

theorem square_fails {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {q : ℕ} (pr : q.Prime) (high : 53≤q) : ¬eligible v (256^(q^2)+1) := by
  intro good
  have odd := pr.odd_of_ne_two (by omega)
  have prime:=good_index_prime vm vt vs (d:=q^2) odd.pow (by nlinarith)
    (fun p pp dv=>((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow dv)) ▸ high) good
  have fac := prime.eq_one_or_self_of_dvd q (by rw [pow_two];exact dvd_mul_right _ _)
  rcases fac with h|h <;> nlinarith

theorem first_power_equivalence :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2.H1 ↔
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 := by
  constructor
  · exact fun h=>OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2.main h tower_step
  · rintro ⟨A,cap⟩ v vm vt vs
    dsimp only
    refine ⟨A/8,?_⟩
    intro q pr big _ good
    have test : eligible v (256^q+1) := ⟨good.1,by rw [mass_formula];exact good.2⟩
    have odd := pr.odd_of_ne_two (by omega)
    obtain ⟨T,h⟩:=physical_of_good vm vt vs odd (by omega) test
    have mod16 : 8*q%16=8 := by obtain ⟨j,hj⟩:=odd;omega
    have clean : rough q := fun p pp div=>((Nat.prime_dvd_prime_iff_eq pp pr).mp div) ▸ big
    have capped:=cap (8*q) T mod16 (by omega) (sieve clean) h.support h.balance h.locks h.donor h.cost h.present
    omega

end OMA.ElevenTowerMass
#print axioms OMA.ElevenTowerMass.tower_step
#print axioms OMA.ElevenTowerMass.first_mass
#print axioms OMA.ElevenTowerMass.physical_of_good
#print axioms OMA.ElevenTowerMass.good_index_prime
#print axioms OMA.ElevenTowerMass.square_fails
#print axioms OMA.ElevenTowerMass.first_power_equivalence
