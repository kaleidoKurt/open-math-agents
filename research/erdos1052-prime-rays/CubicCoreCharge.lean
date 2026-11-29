import UbuwaitsOddExponent
import FixedCoreTriplingRelease

/-! # Cubic layers of the binary exponent of a unitary-perfect number

The normalized support allocation, size of a neutral quotient, and multiplicity
count with a gcd reserve are due to @ubuwaits, `OddExponent.lean`
(`neutral_size`, `nonneutral_cubic`, `split_support`, and `count_required`).
That work proves the cubic obstruction for starting exponents at least 16.
Here the fixed-core tripling chain handles every starting exponent at least 3.
The registered reduction `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2`
uses the earlier fixed-core valuation bound with additive constant 4.
The sharp uniform additive constant here is 1, attained at 87360. -/
namespace CubicCoreCharge
open Erdos1052.Core625 Erdos1052.CoreBounds Erdos1052.OddExponent

/-- Every balanced allocation of a cubic layer starting at 3 or higher
uses a nontrivial divisor from the odd powerful core. -/
theorem requires_cubic {s : ℕ} (hs : 3 ≤ s) : requiresCore (chain s s) := by
  intro T hp D hd hb
  by_cases old : 16 ≤ s
  · exact nonneutral_cubic hp old hd hb
  rintro rfl
  rw [one_mul] at hd
  have fact : chain s s*(2^s+1)=2^(3*s)+1 := by
    simpa [Nat.mul_comm 3 s] using cubic_identity s
  have seed : (2^(3*s)+1)/(2^s+1)=chain s s := by
    rw [←fact,Nat.mul_div_cancel _ (by positivity)]
  have scale : 3*s=s+2*s := by omega
  have diff : 3*s-s=2*s := by omega
  have hA : chain s s*(2^s+1)=2^s*2^(2*s)+1 := by rw [fact,scale,pow_add]
  obtain ⟨mass,big⟩ := neutral_size hp (by omega) (w:=2*s) le_rfl hA hd hb
  have hrat := congrArg (fun z : ℚ=>z*(primesProduct T:ℚ)) mass
  rw [mul_assoc,abundancy_cross hp] at hrat
  have hnat : chain s s*shifted T=2^(2*s)*primesProduct T := by exact_mod_cast hrat
  have ext : CorePair.Extension 1 (2^(2*s)*CorePair.down T) s (3*s) T := by
    refine ⟨hp,?_,?_,big,?_,?_⟩
    · rw [seed,diff]
      exact hnat
    · intro p h
      exact (hp p h).1.not_dvd_one
    · intro p pr pd
      rw [seed] at pd
      apply prime_mem_of_dvd hp pr
      rw [←hd]
      exact dvd_mul_of_dvd_left pd _
    · rw [diff,mul_one]
  have part : CorePair.node (2^s) s∣(2^(3*s)+1)/(2^s+1) := by rw [seed];exact dvd_rfl
  have member := CorePair.forced_chain ext (by omega) part
  rcases CorePair.exponent_cases (by omega : 0 < s) (fun i hi hi' => (hp _ (member i hi hi')).1) with h|h <;> omega

private theorem all_layers {s : ℕ} (hs : 3 ≤ s) (t : ℕ) :
    ∀ A∈cubicLayers s t, requiresCore A := by
  induction t with
  | zero => simp [cubicLayers]
  | succ t ih =>
    intro A h
    rcases List.mem_cons.mp h with rfl|h
    · exact requires_cubic (hs.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    · exact ih A h

private theorem normalized {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) :
    ∃S : Finset ℕ, primeSupport S ∧ (∀p∈S,p∣n) ∧ (∀p∈S,¬p∣core n) ∧
      abundancy S<2 ∧ Odd (core n) ∧
      oddPart (sigmaU (core n))*(2^n.factorization 2+1)*demands S=core n*primesProduct S := by
  obtain ⟨hc,_,S,_,hp,hb,en,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd (core n) at hc
  change ∀q∈S, q.Prime ∧ ¬q∣2^n.factorization 2*core n at hp
  change sigmaU (2^n.factorization 2*core n)*shifted S=2*(2^n.factorization 2*core n)*primesProduct S at hb
  obtain ⟨ps,free,mag,eq⟩ := normalize ha hc hc.pos.ne' hp hb
  refine ⟨S,ps,?_,free,mag,hc,eq⟩
  intro p h
  rw [en]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h) _

private theorem seed_dvd {b J : ℕ} (hJ : Odd J) : 2^b+1∣2^(b*J)+1 := by
  rw [pow_mul]
  simpa only [one_pow] using hJ.nat_add_dvd_pow_add_pow ((2:ℕ)^b) 1

/-- The allocation at an actual number contains a prime of the odd powerful core,
with an exact balance on ordinary prime factors of the number. -/
theorem actual_layer {n s J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 3 ≤ s) (hJ : Odd J) (ha : n.factorization 2=s*3*J) :
    ∃T : Finset ℕ, ∃D p : ℕ, (∀q∈T,q.Prime ∧ q∣n ∧ ¬q∣core n) ∧
      p.Prime ∧ p≠2 ∧ p∣D ∧ D∣core n ∧
      ((2^(s*3)+1)/(2^s+1))*demands T = D*primesProduct T := by
  have ha0 : 0<n.factorization 2 := by rw [ha];exact Nat.mul_pos (by omega) hJ.pos
  obtain ⟨S,ps,belongs,free,mag,odd,bal⟩ := normalized hn ha0
  obtain ⟨z,hz⟩ := seed_dvd (b:=s*3) hJ
  rw [ha,hz,←cubic_identity] at bal
  let C := oddPart (sigmaU (core n))
  have whole : chain s s*(C*(2^s+1)*z)*demands S=core n*primesProduct S := by
    convert bal using 1
    dsimp [C]
    ring
  obtain ⟨T,U,D,E,_,un,de,alloc,_⟩ := split_support S ps whole
  have sub : T⊆S := un ▸ Finset.subset_union_left
  have small := (Finset.prod_le_prod_of_subset_of_one_le sub (fun q _=> zero_le_one.trans (gain_one_le q))
    (fun q _ _=>gain_one_le q)).trans_lt mag
  have non := requires_cubic hs T (fun q h=>ps q (sub h)) D alloc small
  obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd non
  have dc : D∣core n := ⟨E,de.symm⟩
  have no : ¬2∣core n := by obtain ⟨w,hw⟩:=odd;omega
  refine ⟨T,D,p,fun q h=>⟨(ps q (sub h)).1,belongs q (sub h),free q (sub h)⟩,
    pr,fun e=>no (e ▸ dv.trans dc),dv,dc,?_⟩
  rw [←cubic_identity,Nat.mul_div_cancel _ (by positivity)]
  exact alloc

/-- The multiplicity budget, retaining the original gcd reserve, now holds
for every starting exponent at least three. -/
theorem three_bound {n s t J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : 3 ≤ s) (hJ : Odd J) (ha : n.factorization 2=s*3^t*J) :
    t+((core n).gcd (oddPart (sigmaU (core n))*(2^s+1))).primeFactorsList.length ≤
      (core n).primeFactorsList.length := by
  have ha0 : 0<n.factorization 2 := by rw [ha];exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hJ.pos
  obtain ⟨S,ps,_,free,mag,odd,bal⟩ := normalized hn ha0
  obtain ⟨z,hz⟩ := seed_dvd (b:=s*3^t) hJ
  let C := oddPart (sigmaU (core n))
  let g := (core n).gcd (C*(2^s+1))
  have full : (cubicLayers s t).prod * (C*(2^s+1)*z) * demands S = core n*primesProduct S := by
    calc _ = C*(((cubicLayers s t).prod*(2^s+1))*z)*demands S := by ac_rfl
         _ = _ := by rw [cubic_product,←hz,←ha];exact bal
  have hg : g∣C*(2^s+1)*z := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hh := count_required _ (all_layers hs t) ps mag odd.pos.ne' hg
    (fun q h dv=>free q h (dv.trans (Nat.gcd_dvd_left _ _))) full
  simpa only [cubic_length] using hh

/-- At starting exponent one, the two adjacent seed factors are both divisible by
three. Their product cannot be assigned entirely to squarefree ordinary support. -/
theorem first_layer {n J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hJ : Odd J)
    (ha : n.factorization 2=3*J) : 3∣core n := by
  have apos : 0<n.factorization 2 := by rw [ha];exact Nat.mul_pos (by decide) hJ.pos
  obtain ⟨S,ps,_,_,_,odd,bal⟩ := normalized hn apos
  have seed : 3^2∣2^n.factorization 2+1 := by rw [ha];exact seed_dvd (b:=3) hJ
  by_contra no
  apply square_obstruction Nat.prime_three odd.pos.ne' no (fun p h=>(ps p h).1)
  rw [←bal]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right seed _) _

/-- At most one cubic index can be lost before the charge rule starts. -/
theorem valuation_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.factorization 2).factorization 3 ≤ (core n).primeFactorsList.length+1 := by
  let a := n.factorization 2
  let t := a.factorization 3
  let w := a / 3^t
  have af : a=w*3^t := (Nat.div_mul_cancel (Nat.ordProj_dvd a 3)).symm
  by_cases ha : a=0
  · change a.factorization 3 ≤ _
    simp [ha]
  have wp : 0<w := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact ha (by simpa [zero] using af)
  change t ≤ _
  cases e : t with
  | zero => omega
  | succ j =>
    have hsplit : n.factorization 2=(w*3)*3^j*1 := by
      change a=_
      calc a=w*3^t := af
           _=_ := by rw [e,pow_succ];ring
    have hh := three_bound hn (s:=w*3) (t:=j) (J:=1) (by omega) (by decide) hsplit
    omega

/-- The only shape where the additive one can be needed is twice a power of three. -/
theorem exceptional_shape {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let a:=n.factorization 2
    let t:=a.factorization 3
    t≤(core n).primeFactorsList.length ∨ a=2*3^t := by
  let a := n.factorization 2
  let t := a.factorization 3
  let w := a / 3^t
  change t≤_ ∨ a=2*3^t
  have af : a=w*3^t := (Nat.div_mul_cancel (Nat.ordProj_dvd a 3)).symm
  by_cases ha : a=0
  · left;change a.factorization 3 ≤ _;simp [ha]
  have wp : 0<w := Nat.pos_of_ne_zero (fun hw=>ha (by simpa [hw] using af))
  by_cases high : 3≤w
  · have hh := three_bound hn (s:=w) (t:=t) (J:=1) high (by decide) (by simpa using af)
    exact Or.inl (by omega)
  by_cases two : w=2
  · right;simpa [two] using af
  have one : w=1 := by omega
  have pure : a=3^t := by simpa [one] using af
  left
  cases h : t with
  | zero => omega
  | succ j =>
    have split : n.factorization 2=3*3^j := by
      change a=_
      rw [pure,h,pow_succ,mul_comm]
    have dc := first_layer hn ((by decide : Odd 3).pow : Odd (3^j)) split
    have bound := three_bound hn (s:=3) (t:=j) (J:=1) (by decide) (by decide) (by simpa using split)
    let g := (core n).gcd (oddPart (sigmaU (core n))*(2^3+1))
    have dv : 3∣g := Nat.dvd_gcd dc (dvd_mul_of_dvd_right (by decide : 3∣2^3+1) _)
    obtain ⟨odd,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
    change Odd (core n) at odd
    have pg : 0<g := Nat.gcd_pos_of_pos_left _ odd.pos
    have mem := (Nat.mem_primeFactorsList pg.ne').mpr ⟨Nat.prime_three,dv⟩
    have len := List.length_pos_of_mem mem
    change j+g.primeFactorsList.length ≤ _ at bound
    omega

/-- The known example 87360 attains the uniform additive constant. -/
theorem attained :
    Erdos1052.IsUnitaryPerfect 87360 ∧
    ((87360:ℕ).factorization 2).factorization 3=(core 87360).primeFactorsList.length+1 :=
  ⟨((CorePair.classification 60 87360).mpr ⟨rfl,rfl⟩).2.1, by decide +kernel⟩

#print axioms first_layer
#print axioms exceptional_shape
#print axioms attained
#print axioms actual_layer
#print axioms three_bound
#print axioms valuation_bound
end CubicCoreCharge
