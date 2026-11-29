import Primitive556Sieve
import TwoSeedSize
import OddFivePrimeFactors
import EvenSeedValuation
import FiveFourSmallFactors

/-! Two seeds and a new shifted factor from the unknown primitive part of
the exponent-556 five seed. The source theorems of Adam M. Carter and
PianothShaveck provide propagation and the even-seed modulo-three law.
This certificate does not use a factorization of the 386-digit cofactor. -/

/- A forced successor from the unfactored primitive part of the exponent-556
five seed. The original-number propagation lemmas are Adam M. Carter's. -/
namespace Primitive556
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

set_option exponentiation.threshold 4000
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

def Z : ℕ := (1+5^556)/626

private theorem Zseed : 626*Z=1+5^556 := by decide +kernel

private theorem signs (L : List ℕ) (same : ∀p∈L,3125∣p+1) :
    L.prod%3125=1 ∨ L.prod%3125=3124 := by
  induction L with
  | nil => decide
  | cons p L ih =>
    have r := same p (by simp)
    have pp : p%3125=3124 := by omega
    have hh := ih (fun x hx=>same x (by simp [hx]))
    rw [List.prod_cons,Nat.mul_mod,pp]
    rcases hh with h|h <;> rw [h] <;> decide

theorem primitive_witness : ∃p : ℕ,p.Prime ∧ p∣Z ∧ ¬3125∣p+1 := by
  by_contra! no
  have nz : Z≠0 := by decide +kernel
  have all (p : ℕ) (h : p∈Z.primeFactorsList) : 3125∣p+1 :=
    no p (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h)
  have both := signs _ all
  rw [Nat.prod_primeFactorsList nz] at both
  have z : Z%3125=2501 := by decide +kernel
  omega

end Primitive556

/- The primitive root and its non-five successor part. -/
namespace Primitive556
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
set_option exponentiation.threshold 4000
private theorem offset_spec {k : ℕ} (small : k≤4) :
    5^k*offset k%1668=1 ∧ Nat.gcd 1668 (5^k)=1 ∧ offset k%1668=offset k := by
  interval_cases k <;> decide
private theorem split_shift {p : ℕ} (hp : p.Prime) (cls : 3336∣p-1) (neg : ¬3125∣p+1) :
    ∃k d : ℕ, k≤4 ∧ p+1=2*5^k*d ∧ d%1668=offset k ∧ Nat.Coprime 2 d ∧ Nat.Coprime 5 d := by
  let h := (p+1)/2
  have two : 2*h=p+1 := by dsimp [h];have := hp.pos;omega
  have hpos : 0<h := by omega
  let k := h.factorization 5
  let d := h/5^k
  have five : Nat.Prime 5 := by decide
  have d5 : 5^k∣h := (five.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  have spec : 5^k*d=h := Nat.mul_div_cancel' d5
  have k4 : k≤4 := by
    by_contra! big
    have z : 3125∣h := (five.pow_dvd_iff_le_factorization hpos.ne').mpr (show 5≤k by omega)
    apply neg
    exact two ▸ dvd_mul_of_dvd_right z 2
  have cp : Nat.Coprime 5 d := Nat.coprime_ordCompl five hpos.ne'
  have odd : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := hp.pos;omega)
  have cd := Nat.Coprime.of_dvd_right (show d∣h by rw [←spec];exact dvd_mul_left _ _) odd
  have relation : p+1=2*5^k*d := by rw [Nat.mul_assoc,spec,two]
  have md : 5^k*d%1668=1 := by
    have pos := hp.pos
    rw [Nat.mul_assoc] at relation
    omega
  have rr := offset_spec k4
  have eqd : d ≡ offset k [MOD 1668] := Nat.ModEq.cancel_left_of_coprime rr.2.1 (md.trans rr.1.symm)
  exact ⟨k,d,k4,relation,Eq.trans eqd rr.2.2,cd,cp⟩

theorem population {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (e556 : n.factorization 5=556) :
    ∃p k d : ℕ, p.Prime ∧ p∣n ∧ p∣Z ∧ p≠313 ∧ p≠157 ∧ p≠2 ∧ p≠5 ∧
      k≤4 ∧ p+1=2*5^k*d ∧ d%1668=offset k ∧ Nat.Coprime 2 d ∧ Nat.Coprime 5 d := by
  obtain ⟨p,hp,div,neg⟩ := primitive_witness
  have cop : Nat.Coprime Z 626 := by decide +kernel
  have non : ¬p∣626 := by
    intro hh
    have z := Nat.dvd_gcd div hh
    rw [cop.gcd_eq_one] at z
    exact hp.not_dvd_one z
  have n2 : p≠2 := by rintro rfl;exact non (by decide)
  have n5 : p≠5 := by rintro rfl;exact (by decide +kernel : ¬5∣Z) div
  have n313 : p≠313 := by rintro rfl;exact non (by decide)
  have n157 : p≠157 := by rintro rfl;exact (by decide +kernel : ¬157∣Z) div
  have root : p∣1+5^556 := (show 626*Z=1+5^556 by decide +kernel) ▸ dvd_mul_of_dvd_right div 626
  have seed : p∣625^139+1 := by convert root using 1; decide +kernel
  obtain ⟨q,hq,_,hd,idx⟩ := ComponentOrder.index_prime (b:=625) (u:=139) (by decide) hp n2 seed non
  have eq : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 139)).mp hd
  subst q
  have eight : 8∣p-1 :=
    (FiveSeedValuation.order_of_seed (r:=2) (u:=139) hp n2 root).2
  obtain ⟨hP,_,equation⟩ := setup hn hs
  have orig : p∣1+5^(n.factorization 5) := e556 ▸ root
  have ev : Even (n.factorization 5) := e556 ▸ (by decide : Even 556)
  have mod3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP equation ev hp n2 orig
  have three : 3∣p-1 := by omega
  have co : Nat.Coprime 24 139 := by decide
  have no24 : 24∣p-1 := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd eight three
  have cls : 3336∣p-1 := co.mul_dvd_of_dvd_of_dvd no24 idx
  have hd : p∣n := by
    obtain ⟨_,_,_,_,_,_,seed,_⟩ := facts hP (hK5 _) equation
    have m := seed p hp n2 (by simpa using n5) orig
    exact (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp m).1)).2.1
  obtain ⟨k,d,k4,relation,eqd,cd,cp⟩ := split_shift hp cls neg
  exact ⟨p,k,d,hp,hd,div,n313,n157,n2,n5,k4,relation,eqd,cd,cp⟩

end Primitive556

/- The fixed-556 original-number lower bound including the new shifted factor. -/
namespace Primitive556
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
set_option exponentiation.threshold 4000

private theorem roots {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556) : 313∣n ∧ 157∣n := by
  obtain ⟨hP,_,equation⟩ := setup hn hs
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (hK5 _) equation
  have z : 313∣1+5^(n.factorization 5) := by rw [he];decide +kernel
  have a := seed 313 (by norm_num) (by decide) (by decide) z
  have b := child 157 (by norm_num) (by decide) (by decide) 313 a (by decide)
  exact ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp a).1)).2.1,
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp b).1)).2.1⟩

/-- An additional factor exceeding thirteen million survives after the two
seed factors and the fixed 313→157→79 chain have already been counted. -/
theorem multiplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556) :
    ∃d : ℕ,13664257≤d ∧
      2^(padicValNat 2 n)*5^556*((2^(padicValNat 2 n)+1)/5^((2^(padicValNat 2 n)+1).factorization 5))*
      ((1+5^556)/2)*(12403*d) ∣ n := by
  obtain ⟨p,k,d,hp,hd,div,n313,n157,n2,n5,k4,rel,md,cd,cf⟩ := population hn hs he
  have lb := bound hp div k4 rel md
  have fixed := roots hn hs he
  refine ⟨d,lb,?_⟩
  have raw := FiveRemainder.known_shift_product (k:=12403*d) hn hs ({p,313,157}:Finset ℕ) ?_
    ((by decide : Nat.Coprime 2 12403).mul_right cd) ((by decide : Nat.Coprime 5 12403).mul_right cf) ?_
  · simpa only [he] using raw
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨hp,n2,n5,hd⟩
    · exact ⟨by decide,by decide,by decide,fixed.1⟩
    · exact ⟨by decide,by decide,by decide,fixed.2⟩
  · rw [Finset.prod_insert (by simp [n313,n157]), Finset.prod_insert (by decide : 313∉({157}:Finset ℕ)), Finset.prod_singleton,rel]
    exact ⟨8*5^k,by ring⟩

def endpoint : ℕ :=
  (2^422*((2^422+1)/5))*5^556*((1+5^556)/2)*(12403*13664257)

/-- The precise endpoint when the binary lower bound can be used separately. -/
theorem number_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556)
    (binary : 2^422*((2^422+1)/5) ≤
      2^(padicValNat 2 n)*((2^(padicValNat 2 n)+1)/5^((2^(padicValNat 2 n)+1).factorization 5))) :
    endpoint ≤ n := by
  obtain ⟨d,lo,dvd⟩ := multiplier hn hs he
  have z := Nat.mul_le_mul
    (Nat.mul_le_mul_right ((1+5^556)/2) (Nat.mul_le_mul_right (5^556) binary))
    (Nat.mul_le_mul_left 12403 lo)
  apply le_trans _ (Nat.le_of_dvd hn.2 dvd)
  unfold endpoint
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using z

theorem number_digits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556)
    (binary : 2^422*((2^422+1)/5) ≤
      2^(padicValNat 2 n)*((2^(padicValNat 2 n)+1)/5^((2^(padicValNat 2 n)+1).factorization 5))) :
    10^1041<n := lt_of_lt_of_le (by decide +kernel : 10^1041<endpoint) (number_lower hn hs he binary)

end Primitive556
/- The next possible five exponent after 556 is at least 628. -/
namespace Primitive556
theorem next_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5)
    (four : n.factorization 5%8=4) (pos : 4 < n.factorization 5) :
    n.factorization 5=556 ∨ 628≤n.factorization 5 := by
  by_contra! bad
  let m := n.factorization 5/4
  have h : 1 < m := by dsimp [m];omega
  have dv := Nat.minFac_dvd m
  have alt := FiveFourSmallFactors.prime_divisor hn hs four (Nat.minFac_prime (by omega : m≠1)) dv
  change m.minFac=139 ∨ 157 ≤ m.minFac at alt
  have low := Nat.le_of_dvd (by omega : 0 < m) dv
  have small : m < 157 := by dsimp [m];omega
  have eq : m.minFac=139 := by omega
  rw [eq] at dv
  have eqm : m=139 := by omega
  dsimp [m] at eqm
  omega

end Primitive556
