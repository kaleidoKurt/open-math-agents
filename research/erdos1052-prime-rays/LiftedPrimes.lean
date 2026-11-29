import PrimeRay512
import ShiftPotential

/-! # Omitting whole progression classes from the fixed-core prime count

The three- and four-multiplier criteria can omit the exponents of 2 in
q+1 congruent to 3 or 7 modulo 32760, and every edge changing phase
modulo five. The proof charges each omitted high edge to a strict increase
of a bounded height. Injectivity of the odd-part demand map makes the
sum telescope. This extends @ubuwaits's exceptional-vertex argument.
Related registered reductions are @DPS0340's mod-three and mod-five
filters, @sobrien032's mod-31 run bound and @mattdorman's chain split.
-/
namespace LiftedPrimes
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding main
open ArithmeticFunction ShiftPotential

abbrev part (q : ℕ) := ordCompl[2] (1+q)
abbrev exponent (q : ℕ) := (1+q).factorization 2

def UniformCount (cond : ℕ → ℕ → Prop) [DecidableRel cond] : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => part q ∈ S ∧ cond q (part q))).card ≤ K

def KeptCount (v : ℕ) : Prop :=
  UniformCount fun q p => v∣1+q ∧ same_phase q p ∧ ¬lifted (exponent q)

private theorem demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, part q) ∣ c*∏ q ∈ S, q := by
  have div := Finset.prod_dvd_prod_of_dvd (s:=S) part (fun q => 1+q)
    (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := div.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have cop : (∏ q ∈ S, part q).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (cop.pow_right (a+1)).dvd_of_dvd_mul_left hm

private theorem marked_count {c A B C v : ℕ} {S : Finset ℕ} (hc : c≠0) (dvd512 : v∣512)
    (hp : ∀ q ∈ S, q.Prime) (outside : ∀ q ∈ S, ¬q∣c)
    (balance : (∏ q ∈ S, part q) ∣ c*∏ q ∈ S, q)
    (starts : (S.filter (fun q => part q=1)).card ≤ A)
    (kept : (S.filter (fun q => part q∈S ∧ v∣1+q ∧ same_phase q (part q) ∧ ¬lifted (exponent q))).card ≤ B)
    (h : ℕ → ℕ) (hb : ∀ x, h x ≤ C)
    (rank : ∀ x y : ℕ, x.Coprime modulus → y.Coprime modulus →
      ((y+1 ≡ 8*x [MOD modulus]) ∨ (y+1 ≡ 128*x [MOD modulus])) → h x < h y) :
    (S.filter (fun q => part q∈S ∧ v∣1+q)).card ≤
      (2*cardFactors c+2*A+B+2*(c.factorization 3+8193))*(C+4) := by
  classical
  let N := S.filter (fun q => part q∉S)
  let O := S.filter (fun q => part q∈S ∧ v∣1+q ∧ same_phase q (part q) ∧ ¬lifted (exponent q))
  let small := S.filter (·≤8191)
  let third := S.filter (fun q => 3∣part q)
  let Z := small ∪ third
  let parents := S.filter (fun q => part q∈Z)
  let E := N ∪ O ∪ Z ∪ parents
  let X := S\E
  have zS : Z⊆S := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have es : E⊆S := Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)) zS) (Finset.filter_subset ..)
  have nz (q : ℕ) (_ : q∈S) : part q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have inj {q r : ℕ} (hq : q∈S) (hr : r∈S) (hm : part q∈S) (he : part q=part r) : q=r :=
    demand_inj hc hp outside nz balance hq hr hm he
  have ns := nonordinary_demands hc hp nz balance
  change N.card ≤ _ at ns
  have smallCount : small.card ≤ 8192 := by
    have sub : small ⊆ Finset.range 8192 := fun q hq =>
      Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
    simpa using Finset.card_le_card sub
  have th := demand_budget hc hp nz balance Nat.prime_three
  have thirdCount : third.card ≤ c.factorization 3+1 := by
    change third.card ≤ _ at th
    split_ifs at th <;> omega
  have pcount : parents.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn part (fun q hq => (Finset.mem_filter.mp hq).2)
    intro q hq r hr he
    exact inj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 (zS (Finset.mem_filter.mp hq).2) he
  have marks : E.card ≤ 2*cardFactors c+2*A+B+2*(c.factorization 3+8193) := by
    change O.card ≤ B at kept
    have z := Finset.card_union_le small third
    change Z.card ≤ _ at z
    have t1 := Finset.card_union_le N O
    have t2 := Finset.card_union_le (N∪O) Z
    have t3 := Finset.card_union_le (N∪O∪Z) parents
    change E.card ≤ _ at t3
    omega
  have get {q : ℕ} (hq : q∈X) : q∈S ∧ part q∈S ∧ q∉Z ∧ part q∉Z ∧
      (v∣1+q → ¬(same_phase q (part q) ∧ ¬lifted (exponent q))) := by
    obtain ⟨qs,ne⟩ := Finset.mem_sdiff.mp hq
    have out : q∉N ∧ q∉O ∧ q∉Z ∧ q∉parents := by
      simpa only [E,Finset.mem_union,not_or,and_assoc] using ne
    have inc : part q∈S := by by_contra miss; exact out.1 (Finset.mem_filter.mpr ⟨qs,miss⟩)
    exact ⟨qs,inc,out.2.2.1,fun hit => out.2.2.2 (Finset.mem_filter.mpr ⟨qs,hit⟩),
      fun dv kept' => out.2.1 (Finset.mem_filter.mpr ⟨qs,inc,dv,kept'⟩)⟩
  have clean {q : ℕ} (qs : q∈S) (notZ : q∉Z) : 8191 < q ∧ q%3=1 := by
    have big : 8191 < q := by
      by_contra! low
      exact notZ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs,low⟩))
    have n3 : ¬3∣1+q := fun dv => notZ (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨qs,Nat.dvd_ordCompl_of_dvd_not_dvd dv (by decide : ¬2∣3)⟩))
    have pn : ¬3∣q := by
      intro dv
      have := ((hp _ qs).dvd_iff_eq (by decide : 3≠1)).mp dv
      omega
    exact ⟨big,by omega⟩
  have heights {q : ℕ} (hq : q∈X) : height h (part q) ≤ height h q ∧
      (v∣1+q → height h (part q) < height h q) := by
    obtain ⟨qs,ps,qz,pz,out⟩ := get hq
    obtain ⟨qb,q3⟩ := clean qs qz
    obtain ⟨pb,p3⟩ := clean ps pz
    let j := exponent q
    have eq : q+1=2^j*part q := by simpa only [Nat.add_comm q 1] using
      (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm
    have jo := FixedCore512.odd_shift q3 p3 eq
    by_cases spec : lifted j
    · have res := height_step h rank (hp _ ps) (hp _ qs) pb qb eq (Or.inr (Or.inr spec))
      exact ⟨res.1,fun _ => res.2 spec⟩
    by_cases high : v∣1+q
    · have phase : ¬same_phase q (part q) := fun hh => out high ⟨hh,spec⟩
      have strict := changing_phase h (hp _ ps) (hp _ qs) pb qb eq jo phase
      exact ⟨strict.le,fun _ => strict⟩
    · have low : j<9 := by
        by_contra! big
        exact high (dvd512.trans ((Nat.pow_dvd_pow 2 big).trans (Nat.ordProj_dvd (1+q) 2)))
      have odd := Nat.odd_iff.mp jo
      have exc : ¬(j%32760=3 ∨ j%32760=7) := spec
      have choices : j=1 ∨ j=5 ∨ lifted j := by omega
      exact ⟨(height_step h rank (hp _ ps) (hp _ qs) pb qb eq choices).1,fun hh => (high hh).elim⟩
  let T := X.filter (fun q => v∣1+q)
  have cost := count_by_height S X Finset.sdiff_subset part (height h) (C+3)
    (height_bound hb) (fun q hq => (get hq).2.1)
    (fun q hq r hr he => inj (get hq).1 (get hr).1 (get hq).2.1 he)
    T (Finset.filter_subset ..) (fun q hq => (heights hq).1)
    (fun q hq => (heights (Finset.mem_filter.mp hq).1).2 (Finset.mem_filter.mp hq).2)
  have ss : E.card ≤ S.card := Finset.card_le_card es
  have xc : X.card=S.card-E.card := Finset.card_sdiff_of_subset es
  rw [show S.card-X.card = E.card by omega] at cost
  have cover : S.filter (fun q => part q∈S ∧ v∣1+q) ⊆ E∪T := by
    intro q hq
    obtain ⟨qs,_,dv⟩ := Finset.mem_filter.mp hq
    by_cases hit : q∈E
    · exact Finset.mem_union_left _ hit
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨qs,hit⟩,dv⟩)
  calc _ ≤ (E∪T).card := Finset.card_le_card cover
       _ ≤ E.card+T.card := Finset.card_union_le _ _
       _ ≤ E.card*(C+4) := by nlinarith
       _ ≤ _ := Nat.mul_le_mul_right _ marks

theorem restore {v : ℕ} (small : v∣512) (res : ResidueBound)
    (starts : OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1) (rest : KeptCount v) :
    UniformCount (fun q _ => v∣1+q) := by
  obtain ⟨C,h,bound,rank⟩ := res
  intro c hc powerful
  obtain ⟨A,sa⟩ := starts c hc powerful
  obtain ⟨B,sb⟩ := rest c hc powerful
  refine ⟨(2*cardFactors c+2*A+B+2*(c.factorization 3+8193))*(C+4),?_⟩
  intro a S
  dsimp only
  intro ha many sub primes bal
  exact marked_count hc.pos.ne' small (fun q hq => (primes q hq).1)
    (fun q hq hd => (primes q hq).2 (dvd_mul_of_dvd_right hd _)) (demands_divide bal)
    (sa a S ha many sub primes bal) (sb a S ha many sub primes bal) h bound rank

private theorem necessary {v : ℕ} (finite : OMA.R_Erdos1052_erdos_1052_R2.H2) : KeptCount v := by
  classical
  intro c hc powerful
  let sz (a : ℕ) := (Finset.Icc 3 (∏p∈(2^a*c).primeFactors, (1+p^(2^a*c).factorization p))).card
  obtain ⟨K,upper⟩ := ((finite c hc powerful).image sz).bddAbove
  refine ⟨K,?_⟩
  intro a S
  dsimp only
  intro ha many sub primes bal
  exact (Finset.card_filter_le ..).trans ((Finset.card_le_card sub).trans
    (upper ⟨a,⟨ha,S,many,sub,primes,bal⟩,rfl⟩))

private theorem assemble {v : ℕ}
    (suff : OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 → KeptCount v → OMA.R_Erdos1052_erdos_1052_R2.H2) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔ OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ KeptCount v := by
  constructor
  · intro root
    obtain ⟨core,starts,other⟩ := FixedCoreEquivalence.root_iff.mp root
    exact ⟨core,starts,necessary (FixedCoreEquivalence.fixed_core_iff.mpr ⟨starts,other⟩)⟩
  · rintro ⟨core,starts,left⟩
    exact OMA.R_Erdos1052_erdos_1052_R2.main core (suff starts left)

theorem root_iff_32 (res : ResidueBound) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔ OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ KeptCount 32 := by
  apply assemble
  intro starts left
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.main starts (restore (by decide : 32∣512) res starts left)

theorem root_iff_512 (oneFive : PrimeRayFour.NoOneFive) (res : ResidueBound) :
    (type_of% @_root_.Erdos1052.erdos_1052) ↔ OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ KeptCount 512 := by
  apply assemble
  intro starts left
  exact FixedCore512.exponent_finiteness (PrimeRayFour.wellFounded_of_noOneFive oneFive)
    starts (restore (dvd_refl 512) res starts left)

end LiftedPrimes
#print axioms LiftedPrimes.restore
#print axioms LiftedPrimes.root_iff_32
#print axioms LiftedPrimes.root_iff_512


/- Uniform versions in which the count is allowed to vary with the
number use the explicit pointwise estimate from the proof above. -/
namespace LiftedPrimes
theorem pointwise_count : type_of% @marked_count := @marked_count
end LiftedPrimes
