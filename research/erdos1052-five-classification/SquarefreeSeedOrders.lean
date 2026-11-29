import NonterminalSeedOrders

/-! Squarefree divisors of the odd exponent have primitive roots with at most
two shifted factors of five. The argument evaluates cyclotomic polynomials
at -25 modulo 125. -/
namespace SquarefreeOrders
open Polynomial
open scoped Classical

private noncomputable def residue (d : ℕ) := (cyclotomic d (ZMod 125)).eval (-25)

private theorem reciprocal {z a b : ZMod 125} (prod : z*a=1) (inv : a*b=1) : z=b := by
  calc z = z*(a*b) := by rw [inv,mul_one]
       _ = b := by rw [←mul_assoc,prod,one_mul]

private theorem inverse_step {p n : ℕ} (hp : p.Prime) (fresh : ¬p∣n) :
    residue (n*p)*residue n = (cyclotomic n (ZMod 125)).eval 0 := by
  have step := congrArg (eval (-25 : ZMod 125))
    (cyclotomic_expand_eq_cyclotomic_mul hp fresh (ZMod 125))
  have vanish : (-25 : ZMod 125)^p=0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
    rw [hk,pow_add,show (-25:ZMod 125)^2=0 by decide,zero_mul]
  simpa only [residue,expand_eval,vanish,eval_mul] using step.symm

private theorem residues {d : ℕ} (sq : Squarefree d) (large : 1<d) :
    residue d=26 ∨ residue d=101 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let p:=d.minFac
    let m:=d/p
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have eq : m*p=d := Nat.div_mul_cancel (Nat.minFac_dvd d)
    have size : m<d := Nat.div_lt_self (by omega) pp.one_lt
    have split := Nat.squarefree_mul_iff.mp (eq ▸ sq : Squarefree (m*p))
    have fresh := pp.coprime_iff_not_dvd.mp split.1.symm
    have step := inverse_step pp fresh
    rw [eq] at step
    by_cases one : m=1
    · right
      rw [one] at step
      have constant : (cyclotomic 1 (ZMod 125)).eval 0 = -1 := by simp
      have base : residue 1 = -26 := by simp [residue]; decide
      rw [constant,base] at step
      exact reciprocal (show residue d*26=1 by linear_combination -step) (by decide)
    · have mp : 0 < m := Nat.div_pos (Nat.minFac_le (by omega)) pp.pos
      have constant := cyclotomic_coeff_zero (ZMod 125) (show 1 < m by omega)
      rw [coeff_zero_eq_eval_zero] at constant
      rw [constant] at step
      rcases ih m size split.2.1 (by omega) with f|f
      · right
        rw [f] at step
        exact reciprocal step (by decide)
      · left
        rw [f] at step
        exact reciprocal step (by decide)

private noncomputable def value (d : ℕ) := (cyclotomic d ℤ).eval (-25)

private theorem cast_value (d : ℕ) : (value d : ZMod 125)=residue d := by
  have eq := eval_map_apply (Int.castRingHom (ZMod 125)) (p:=cyclotomic d ℤ) (-25)
  simpa [value,residue,map_cyclotomic] using eq.symm

private theorem sign_product (L : List ℕ) (hyp : ∀p∈L,125∣p+1) :
    (L.prod : ZMod 125)=1 ∨ (L.prod : ZMod 125)= -1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have z := (ZMod.natCast_eq_zero_iff (p+1) 125).mpr (hyp p (by simp))
    have pm : (p : ZMod 125)= -1 := by push_cast at z; linear_combination z
    rcases ih (fun q m => hyp q (by simp [m])) with a|a <;> simp [pm,a]

private theorem factor {d : ℕ} (sq : Squarefree d) (large : 1<d) :
    ∃p : ℕ, p.Prime ∧ (p:ℤ)∣value d ∧ ¬125∣p+1 := by
  have diff : (value d : ZMod 125)≠1 ∧ (value d : ZMod 125)≠ -1 ∧ (value d : ZMod 125)≠0 := by
    rw [cast_value]
    rcases residues sq large with h|h <;> rw [h] <;> decide
  have nz : (value d).natAbs≠0 := by
    intro h
    exact diff.2.2 (by simp [Int.natAbs_eq_zero.mp h])
  by_contra! allHigh
  have signs := sign_product (value d).natAbs.primeFactorsList (by
    intro p pm
    apply allHigh p (Nat.prime_of_mem_primeFactorsList pm)
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.dvd_of_mem_primeFactorsList pm)
  rw [Nat.prod_primeFactorsList nz] at signs
  rcases Int.natAbs_eq (value d) with pos|neg
  · have eq := congrArg (fun z : ℤ => (z:ZMod 125)) pos
    simp only [Int.cast_natCast] at eq
    rcases signs with h|h
    · exact diff.1 (eq.trans h)
    · exact diff.2.1 (eq.trans h)
  · have eq := congrArg (fun z : ℤ => (z:ZMod 125)) neg
    simp only [Int.cast_neg,Int.cast_natCast] at eq
    rcases signs with h|h
    · exact diff.2.1 (by simpa [h] using eq)
    · exact diff.1 (by simpa [h] using eq)

private theorem full_square {d : ℕ} (sq : Squarefree ((25^d+1)/2)) : Squarefree (25^d+1) := by
  have four : 25^d%4=1 := by rw [Nat.pow_mod]; simp
  have twice : 2*((25^d+1)/2)=25^d+1 := by omega
  rw [←twice]
  exact (Nat.squarefree_mul (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))).mpr
    ⟨Nat.prime_two.squarefree,sq⟩

private theorem exact_order {p d : ℕ} (pp : p.Prime) (od : Odd d)
    (sq : Squarefree ((25^d+1)/2)) (pd : (p:ℤ)∣value d) :
    p∣25^d+1 ∧ NonterminalOrders.rank p=d := by
  have zero := (Nat.odd_iff.mp od)
  have sign : (-25:ℤ)^d-1= -((25^d+1:ℕ):ℤ) := by push_cast; rw [od.neg_pow]; ring
  have top := (evalRingHom (-25:ℤ)).map_dvd (cyclotomic.dvd_X_pow_sub_one d ℤ)
  change (cyclotomic d ℤ).eval (-25) ∣ (X^d-1 : ℤ[X]).eval (-25) at top
  simp only [eval_sub,eval_pow,eval_X,eval_one] at top
  have source := pd.trans top
  rw [sign,Int.dvd_neg,Int.natCast_dvd_natCast] at source
  have red := (ZMod.natCast_eq_zero_iff (25^d+1) p).mpr source
  push_cast at red
  have one : (-25:ZMod p)^d=1 := by rw [od.neg_pow]; linear_combination -red
  let r:=NonterminalOrders.rank p
  have rd : r∣d := orderOf_dvd_of_pow_eq_one one
  refine ⟨source,?_⟩
  change r=d
  by_contra ne
  have proper := Nat.mem_properDivisors.mpr ⟨rd,lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0<d) rd) ne⟩
  have both := (evalRingHom (-25:ℤ)).map_dvd
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper)
  change ((X^r-1)*cyclotomic d ℤ).eval (-25) ∣ (X^d-1 : ℤ[X]).eval (-25) at both
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at both
  have pr : (p:ℤ)∣(-25:ℤ)^r-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact sub_eq_zero.mpr (pow_orderOf_eq_one _)
  have repeatFactor := (mul_dvd_mul pr pd).trans both
  rw [sign,Int.dvd_neg,←Nat.cast_mul,Int.natCast_dvd_natCast] at repeatFactor
  exact (Nat.squarefree_iff_prime_squarefree.mp (full_square sq) p pp) repeatFactor

private theorem ordinary_child {p : ℕ} (pp : p.Prime) (four : p%4=1) (cheap : ¬125∣p+1) :
    ∃r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1 := by
  let m:=(p+1)/2
  have half : 2*m=p+1 := by dsimp [m]; omega
  have odd : m%2=1 := by dsimp [m]; omega
  obtain ⟨v,c,notFive,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m≠0 by omega) 5 (by decide)
  have md : m∣p+1 := half ▸ dvd_mul_left _ _
  have cd : c∣m := eq ▸ dvd_mul_left _ _
  by_cases trivial : c=1
  · rw [trivial,mul_one] at eq
    have bound : v≤2 := by
      by_contra! big
      exact cheap ((show 5^3∣5^v from pow_dvd_pow 5 (by omega)).trans (eq ▸ md))
    have bad : p=1 ∨ p=9 ∨ p=49 := by interval_cases v <;> norm_num at eq <;> omega
    rcases bad with a|a|a <;> subst p <;> norm_num at pp
  · have cp := Nat.minFac_prime trivial
    have d := Nat.minFac_dvd c
    exact ⟨_,cp,fun eq2 => by have := (eq2 ▸ d).trans cd; omega,
      fun eq5 => notFive (eq5 ▸ d),d.trans (cd.trans md)⟩

/-- For every squarefree odd index with squarefree odd seed, a root of exact
order has an ordinary child and at most two factors of five in its successor. -/
theorem primitive {d : ℕ} (od : Odd d) (sd : Squarefree d) (sq : Squarefree ((25^d+1)/2)) :
    ∃p∈NonterminalOrders.roots d, NonterminalOrders.rank p=d ∧ ¬125∣p+1 := by
  by_cases one : d=1
  · subst d
    refine ⟨13,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,by decide,by decide⟩,
      ⟨7,by decide,by decide,by decide,by decide⟩⟩,orderOf_eq_one_iff.mpr (by decide),by decide⟩
  have pos := Nat.odd_iff.mp od
  obtain ⟨p,pp,pd,cost⟩ := factor sd (by omega)
  obtain ⟨source,rank⟩ := exact_order pp od sq pd
  have p2 : p≠2 := by
    rintro rfl
    exact one (rank.symm.trans (orderOf_eq_one_iff.mpr (by decide)))
  have four : 25^d%4=1 := by rw [Nat.pow_mod]; simp
  have twice : 2*((25^d+1)/2)=25^d+1 := by omega
  have doubled : p∣2*((25^d+1)/2) := by rw [twice]; exact source
  have half := (pp.dvd_mul.mp doubled).resolve_left
    (fun v => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v))
  have hp : 0 < (25:ℕ)^d := by positivity
  exact ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,half,by omega⟩,
    ordinary_child pp (OddSeedLeaves.root_mod_four pp half) cost⟩,rank,cost⟩

/-- Every squarefree divisor of an odd index is represented in its full seed. -/
theorem divisor {d h : ℕ} (oh : Odd h) (sq : Squarefree ((25^h+1)/2)) (dh : d∣h)
    (sd : Squarefree d) :
    ∃p∈NonterminalOrders.roots h, NonterminalOrders.rank p=d ∧ ¬125∣p+1 := by
  obtain ⟨k,eq⟩ := dh
  have both := Nat.odd_mul.mp (eq ▸ oh : Odd (d*k))
  have lift : 25^d+1∣25^h+1 := by simpa [eq,pow_mul] using both.2.nat_add_dvd_pow_add_pow ((25:ℕ)^d) 1
  have four : 25^d%4=1 := by rw [Nat.pow_mod]; simp
  have smallSeed := (full_square sq).squarefree_of_dvd
    ((Nat.div_dvd_of_dvd (by omega : 2∣25^d+1)).trans lift)
  obtain ⟨p,mem,rank,cost⟩ := primitive both.1 sd smallSeed
  exact ⟨p,(NonterminalOrders.cover_iff both.1 oh smallSeed).mpr ⟨k,eq⟩ mem,rank,cost⟩

private theorem squarefree_product {S : Finset ℕ} (pr : ∀p∈S,p.Prime) :
    Squarefree (∏p∈S,p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
    (fun p hp => (pr p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne)

/-- The product of all distinct prime factors of the index is the order of one
root with at most two shifted factors of five. -/
theorem radical {h : ℕ} (oh : Odd h) (sq : Squarefree ((25^h+1)/2)) :
    ∃p∈NonterminalOrders.roots h, NonterminalOrders.rank p=(∏q∈h.primeFactors,q) ∧ ¬125∣p+1 :=
  divisor oh sq (Nat.prod_primeFactors_dvd h) (squarefree_product (fun _ m => (Nat.mem_primeFactors.mp m).1))

/-- Distinct subsets of index primes require distinct low-valuation roots. -/
theorem count {h : ℕ} (oh : Odd h) (sq : Squarefree ((25^h+1)/2)) :
    2^h.primeFactors.card ≤ ((NonterminalOrders.roots h).filter (fun p => ¬125∣p+1)).card := by
  classical
  let S:=h.primeFactors.powerset
  let R:=(NonterminalOrders.roots h).filter (fun p => ¬125∣p+1)
  have sub (V : S) := Finset.mem_powerset.mp V.property
  have pr (V : S) (p : ℕ) (m : p∈V.val) := (Nat.mem_primeFactors.mp (sub V m)).1
  have pick (V : S) : ∃p∈R, NonterminalOrders.rank p=∏q∈V.val,q := by
    have dh := (Finset.prod_dvd_prod_of_subset _ _ _ (sub V)).trans (Nat.prod_primeFactors_dvd h)
    obtain ⟨p,mem,rank,cost⟩ := divisor oh sq dh (squarefree_product (pr V))
    exact ⟨p,Finset.mem_filter.mpr ⟨mem,cost⟩,rank⟩
  let f (V : S) : R := ⟨(pick V).choose,(pick V).choose_spec.1⟩
  suffices S.card≤R.card by simpa [S,R] using this
  apply Finset.card_le_card_of_injective (f:=f)
  intro V W same
  apply Subtype.ext
  have v : NonterminalOrders.rank (f V).val=∏q∈V.val,q := (pick V).choose_spec.2
  have w : NonterminalOrders.rank (f W).val=∏q∈W.val,q := (pick W).choose_spec.2
  have eq := v.symm.trans ((congrArg (fun p : R => NonterminalOrders.rank p.val) same).trans w)
  rw [←Nat.primeFactors_prod (pr V),eq,Nat.primeFactors_prod (pr W)]

end SquarefreeOrders

#print axioms SquarefreeOrders.primitive
#print axioms SquarefreeOrders.divisor
#print axioms SquarefreeOrders.radical
#print axioms SquarefreeOrders.count
