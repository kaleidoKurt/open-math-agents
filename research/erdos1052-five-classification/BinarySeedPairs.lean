import Mathlib

/-! For the binary half of the Erdős #1052 unitary-perfect-number family.
The classical Aurifeuillean split of 4^m+1 is used in the Cunningham
tables and in Maciejewski's prime-index case (arXiv:2605.20475, section 5).
Here Gaussian norms and a uniform cyclotomic estimate give two primes of
exact order at every nontrivial divisor, including repeated mixed indices,
when the binary seed is squarefree and its index primes are at least 11.
The two factors each have norm at least 2^φ(d)/64.
-/

/-! Lower bounds for the two Gaussian cyclotomic factors of an odd-index
binary seed. A uniform error estimate applies when nontrivial divisors
of the index are at least eight. -/
namespace BinaryCyclotomicMass
open Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem product_complements (S : Finset ℕ) (f : ℕ→ℝ)
    (lo : ∀i∈S,0≤f i) (hi : ∀i∈S,f i≤1) :
    1-(∑i∈S,f i)≤∏i∈S,(1-f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    have child := ih (fun i m => lo i (Finset.mem_insert_of_mem m)) (fun i m => hi i (Finset.mem_insert_of_mem m))
    have a0:=lo a (Finset.mem_insert_self _ _)
    have a1:=hi a (Finset.mem_insert_self _ _)
    have sumPos := Finset.sum_nonneg (s:=s) (fun i m => lo i (Finset.mem_insert_of_mem m))
    have step := mul_le_mul_of_nonneg_left child (sub_nonneg.mpr a1)
    rw [Finset.sum_insert absent,Finset.prod_insert absent]
    nlinarith only [step,mul_nonneg a0 sumPos]

theorem cyclotomic_lower {n : ℕ} (pos : 0<n)
    (divisors : ∀ d∈n.divisors,d≠1→8≤d) {z : ℂ} (size : 4/3≤‖z‖) :
    ‖z‖^n.totient≤8*‖(cyclotomic n ℂ).eval z‖ := by
  let f := fun k : ℕ => ‖(cyclotomic k ℂ).eval z‖/‖z‖^k.totient
  let g := fun k : ℕ => ‖z^k-1‖/‖z‖^k
  have zpos : 0<‖z‖ := by linarith
  have z1 : 1<‖z‖ := by linarith
  have dif (k : ℕ) (kp : 0<k) : z^k-1≠0 := by
    intro zero
    have h:=congrArg norm (sub_eq_zero.mp zero)
    rw [norm_pow,norm_one] at h
    exact (one_lt_pow₀ z1 kp.ne').ne' h
  have normalized (k : ℕ) (kp : 0<k) : ∏j∈k.divisors,f j=g k := by
    dsimp [f,g]
    rw [Finset.prod_div_distrib,←norm_prod,←eval_prod,prod_cyclotomic_eq_X_pow_sub_one kp,
      Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    simp
  have fpos (k : ℕ) (kp : 0<k) : f k≠0 := by
    have nz : g k≠0 := div_ne_zero (norm_ne_zero_iff.mpr (dif k kp)) (pow_ne_zero _ zpos.ne')
    intro zero
    exact nz ((normalized k kp).symm.trans
      (Finset.prod_eq_zero (Nat.mem_divisors_self k kp.ne') zero))
  have gpos (k : ℕ) (kp : 0<k) : 0<g k := div_pos (norm_pos_iff.mpr (dif k kp)) (pow_pos zpos _)
  have inversion := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero fpos (fun k kp => (gpos k kp).ne')).mp
    normalized n pos
  rw [Nat.prod_divisorsAntidiagonal' (fun i j => g j ^ μ i)] at inversion
  let y:ℝ:=3/4
  have y0 : 0≤y := by norm_num [y]
  have y1 : y≤1 := by norm_num [y]
  have scales (k : ℕ) : ‖z‖^k*y^k≥1 := by
    rw [←mul_pow]
    exact one_le_pow₀ (by dsimp [y]; linarith)
  have estimate (k : ℕ) (kp : 0<k) :
      1-y^k≤g k ^ μ (n/k) := by
    have bpos := pow_pos zpos k
    have lower : 1-y^k≤g k := by
      apply (le_div_iff₀ bpos).mpr
      have normLower := norm_sub_norm_le (z^k) (1:ℂ)
      rw [norm_pow,norm_one] at normLower
      nlinarith only [normLower,scales k]
    have upper : g k≤1+y^k := by
      apply (div_le_iff₀ bpos).mpr
      have normUpper := norm_sub_le (z^k) (1:ℂ)
      rw [norm_pow,norm_one] at normUpper
      nlinarith only [normUpper,scales k]
    rcases moebius_eq_or (n/k) with a|a|a
    · rw [a,zpow_zero]; linarith only [pow_nonneg y0 k]
    · simpa [a] using lower
    · rw [a,zpow_neg_one,←one_div]
      apply (le_div_iff₀ (gpos k kp)).mpr
      have step:=mul_le_mul_of_nonneg_left upper (sub_nonneg.mpr (pow_le_one₀ (n:=k) y0 y1))
      nlinarith only [step,sq_nonneg (y^k)]
  let S:=n.divisors.erase 1
  have sub : S⊆Finset.Ico 8 (n+1) := by
    intro j mem
    obtain ⟨neq,inD⟩:=Finset.mem_erase.mp mem
    exact Finset.mem_Ico.mpr ⟨divisors j inD neq,Nat.lt_succ_of_le (Nat.le_of_dvd pos (Nat.mem_divisors.mp inD).1)⟩
  have small : ∑j∈S,y^j≤1/2 := by
    calc (∑j∈S,y^j) ≤ ∑j∈Finset.Ico 8 (n+1),y^j :=
           Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pow_nonneg y0 j)
         _ ≤ y^8/(1-y) := geom_sum_Ico_le_of_lt_one y0 (by norm_num [y])
         _ ≤ _ := by norm_num [y]
  have remainder : (1/2:ℝ)≤∏j∈S,(1-y^j) :=
    (by linarith : 1/2≤1-∑j∈S,y^j).trans
      (product_complements S (fun j => y^j) (fun j _ => pow_nonneg y0 j) (fun _ _ => pow_le_one₀ y0 y1))
  have full : (1/8:ℝ)≤f n := by
    calc 1/8 = (1-y^1)*(1/2) := by norm_num [y]
         _ ≤ (1-y^1)*∏j∈S,(1-y^j) := mul_le_mul_of_nonneg_left remainder (by norm_num [y])
         _ = ∏j∈n.divisors,(1-y^j) := Finset.mul_prod_erase _ (fun j : ℕ => 1-y^j) (Nat.one_mem_divisors.mpr pos.ne')
         _ ≤ ∏j∈n.divisors,g j ^ μ (n/j) := Finset.prod_le_prod
           (fun j _ => sub_nonneg.mpr (pow_le_one₀ y0 y1)) (fun j m => estimate j (Nat.pos_of_mem_divisors m))
         _ = f n := inversion
  have final := (le_div_iff₀ (pow_pos zpos n.totient)).mp full
  linarith

end BinaryCyclotomicMass
#print axioms BinaryCyclotomicMass.cyclotomic_lower

/-! Two disjoint Gaussian norm factors supply primes of exact order d
for every admissible divisor d of a squarefree binary seed. -/
namespace BinaryPrimitivePairs
open Polynomial

def alpha : GaussianInt := ⟨1,1⟩
def normNat (z : GaussianInt) := z.norm.natAbs
def side (z : GaussianInt) (d : ℕ) := normNat (z^d-1)
noncomputable def block (z : GaussianInt) (d : ℕ) := normNat ((cyclotomic d GaussianInt).eval z)

private theorem norm_mul (x y : GaussianInt) : normNat (x*y)=normNat x*normNat y := by
  simp only [normNat,Zsqrtd.norm_mul,Int.natAbs_mul]

private theorem norm_dvd {x y : GaussianInt} (dv : x∣y) : normNat x∣normNat y := by
  obtain ⟨t,rfl⟩:=dv
  exact ⟨normNat t,norm_mul _ _⟩

theorem split {d : ℕ} (odd : Odd d) : side alpha d*side (-alpha) d=4^d+1 := by
  let x:=alpha^2
  have conjugate : star x= -x := by decide
  have fourth : x*x= -4 := by decide
  have eq : (alpha^d-1)*((-alpha)^d-1)=1-x^d := by
    rw [odd.neg_pow]
    dsimp [x]
    rw [show (alpha^2)^d=(alpha^d)^2 by rw [←pow_mul,←pow_mul,Nat.mul_comm 2]]
    ring
  have form : (1-x^d).norm=1+(4:ℤ)^d := by
    apply Int.cast_injective (α:=GaussianInt)
    rw [Zsqrtd.norm_eq_mul_conj,star_sub,star_one,star_pow,conjugate,odd.neg_pow]
    push_cast
    calc (1-x^d)*(1- -x^d)=1-(x*x)^d := by rw [mul_pow]; ring
         _ = _ := by rw [fourth,odd.neg_pow]; ring
  change normNat (alpha^d-1)*normNat ((-alpha)^d-1)=_
  rw [←norm_mul,eq,normNat,form]
  exact_mod_cast (show ((1+(4:ℤ)^d).natAbs:ℤ)=(4:ℤ)^d+1 by
    rw [Int.natAbs_of_nonneg (by positivity)]; ring)

private theorem split_either {z : GaussianInt} (which : z=alpha ∨ z= -alpha)
    {d : ℕ} (odd : Odd d) : side z d*side (-z) d=4^d+1 := by
  rcases which with rfl|rfl
  · exact split odd
  · simpa [Nat.mul_comm] using split odd

private theorem complex_norm (z : GaussianInt) : (normNat z : ℝ)=‖(z:ℂ)‖^2 := by
  rw [normNat,GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm,Complex.normSq_eq_norm_sq]

/-- Each of the two disjoint factors has size at least one sixty-fourth
of two to the totient. -/
theorem block_mass {z : GaussianInt} (which : z=alpha ∨ z= -alpha)
    {d : ℕ} (pos : 0<d) (divisors : ∀j∈d.divisors,j≠1→8≤j) :
    2^d.totient≤64*block z d := by
  have square : ‖(z:ℂ)‖^2=2 := by
    rw [←complex_norm]
    rcases which with rfl|rfl <;> exact_mod_cast (by decide : normNat _=2)
  have positive := norm_nonneg (z:ℂ)
  have size : 4/3≤‖(z:ℂ)‖ := by nlinarith
  have low := BinaryCyclotomicMass.cyclotomic_lower pos divisors size
  have cast : (cyclotomic d ℂ).eval (z:ℂ)=(((cyclotomic d GaussianInt).eval z:GaussianInt):ℂ) := by
    simpa only [map_cyclotomic] using eval_map_apply GaussianInt.toComplex (p:=cyclotomic d GaussianInt) z
  have power : (‖(z:ℂ)‖^d.totient)^2=(2:ℝ)^d.totient := by
    rw [←square,←pow_mul,←pow_mul,Nat.mul_comm]
  have squared := pow_le_pow_left₀ (pow_nonneg positive _) low 2
  rw [power,mul_pow,cast,←complex_norm] at squared
  exact_mod_cast squared

private theorem block_dvd (z : GaussianInt) (d : ℕ) : block z d∣side z d := by
  apply norm_dvd
  have v := (evalRingHom z).map_dvd (cyclotomic.dvd_X_pow_sub_one d GaussianInt)
  change (cyclotomic d GaussianInt).eval z∣(X^d-1 : GaussianInt[X]).eval z at v
  simpa only [eval_sub,eval_pow,eval_X,eval_one] using v

private theorem side_dvd (z : GaussianInt) {d m : ℕ} (divides : d∣m) : side z d∣side z m := by
  obtain ⟨j,rfl⟩:=divides
  apply norm_dvd
  simpa [pow_mul] using sub_dvd_pow_sub_pow (z^d) 1 j

private theorem each_order {p d : ℕ} {z : GaussianInt} (which : z=alpha ∨ z= -alpha)
    (prime : p.Prime) (odd : Odd d) (sq : Squarefree (4^d+1)) (inBlock : p∣block z d) :
    p∣side z d ∧ orderOf (-4 : ZMod p)=d := by
  have dp := Nat.odd_iff.mp odd
  have sideP:=inBlock.trans (block_dvd z d)
  have both := split_either which odd
  have root : p∣4^d+1 := both ▸ dvd_mul_of_dvd_left sideP _
  have red:=(ZMod.natCast_eq_zero_iff (4^d+1) p).mpr root
  push_cast at red
  have one : (-4 : ZMod p)^d=1 := by rw [odd.neg_pow]; linear_combination -red
  let r:=orderOf (-4 : ZMod p)
  have rd : r∣d := orderOf_dvd_of_pow_eq_one one
  refine ⟨sideP,?_⟩
  change r=d
  by_contra different
  obtain ⟨j,dj⟩:=rd
  have smallerOdd := (Nat.odd_mul.mp (dj ▸ odd : Odd (r*j))).1
  have divides : r∣d := ⟨j,dj⟩
  have proper := Nat.mem_properDivisors.mpr ⟨divides,lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0<d) divides) different⟩
  have start : p∣4^r+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have full : (-4:ZMod p)^r=1 := pow_orderOf_eq_one _
    rw [smallerOdd.neg_pow] at full
    push_cast; linear_combination -full
  have smallEither := prime.dvd_mul.mp ((split_either which smallerOdd).symm ▸ start :
    p∣side z r*side (-z) r)
  have repeat_ := Nat.squarefree_iff_prime_squarefree.mp sq p prime
  rcases smallEither with left|right
  · have v := (evalRingHom z).map_dvd
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd GaussianInt proper)
    change ((X^r-1)*cyclotomic d GaussianInt).eval z∣(X^d-1 : GaussianInt[X]).eval z at v
    simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at v
    have double := norm_dvd v
    rw [norm_mul] at double
    have bad : p*p∣side z d := (mul_dvd_mul left inBlock).trans double
    exact repeat_ (both ▸ dvd_mul_of_dvd_left bad _)
  · have bad := mul_dvd_mul sideP (right.trans (side_dvd (-z) divides))
    exact repeat_ (both ▸ bad)

theorem two_primes {d : ℕ} (odd : Odd d) (big : 1<d) (sq : Squarefree (4^d+1))
    (factors : ∀p : ℕ,p.Prime→p∣d→11≤p) :
    ∃p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣side alpha d ∧ q∣side (-alpha) d ∧
      orderOf (-4:ZMod p)=d ∧ orderOf (-4:ZMod q)=d := by
  have large {j : ℕ} (not1 : j≠1) (jd : j∣d) : 11≤j := by
    have jp:=Nat.minFac_prime not1
    have dv:=Nat.minFac_dvd j
    exact (factors _ jp (dv.trans jd)).trans (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos jd (by omega)) dv)
  have pd:=Nat.minFac_dvd d
  have pp:=Nat.minFac_prime (by omega : d≠1)
  have phi:=Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0<d)) (Nat.totient_dvd_of_dvd pd)
  rw [Nat.totient_prime pp] at phi
  have floor:=factors _ pp pd
  have growth:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤d.totient)
  have witness (z : GaussianInt) (sign : z=alpha ∨ z= -alpha) :
      ∃p : ℕ,p.Prime ∧ p∣side z d ∧ orderOf (-4:ZMod p)=d := by
    have high:=block_mass sign (by omega : 0<d) (fun j m ne =>
      (by decide : 8≤11).trans (large ne (Nat.mem_divisors.mp m).1))
    have proper : block z d≠1 := by norm_num at growth; omega
    let p:=(block z d).minFac
    have prime := Nat.minFac_prime proper
    obtain ⟨member,ord⟩ := each_order sign prime odd sq (Nat.minFac_dvd (block z d))
    exact ⟨p,prime,member,ord⟩
  obtain ⟨p,pp,pm,po⟩:=witness alpha (Or.inl rfl)
  obtain ⟨q,qp,qm,qo⟩:=witness (-alpha) (Or.inr rfl)
  have diff : p≠q := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp sq p pp) ((split odd) ▸ mul_dvd_mul pm qm)
  exact ⟨p,q,pp,qp,diff,pm,qm,po,qo⟩

/-- Both primes remain in the original binary seed, for every divisor
greater than one, including composite divisors with repetitions. -/
theorem at_divisor {m d : ℕ} (om : Odd m) (sq : Squarefree (4^m+1))
    (factors : ∀p : ℕ,p.Prime→p∣m→11≤p) (big : 1<d) (dm : d∣m) :
    ∃p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣side alpha d ∧ q∣side (-alpha) d ∧
      p∣4^m+1 ∧ q∣4^m+1 ∧ orderOf (-4:ZMod p)=d ∧ orderOf (-4:ZMod q)=d := by
  obtain ⟨j,eq⟩:=dm
  obtain ⟨od,oj⟩:=Nat.odd_mul.mp (eq ▸ om : Odd (d*j))
  have lift : 4^d+1∣4^m+1 := by simpa [eq,pow_mul] using oj.nat_add_dvd_pow_add_pow ((4:ℕ)^d) 1
  obtain ⟨p,q,pp,qp,ne,pa,qa,pr,qr⟩:=two_primes od big (sq.squarefree_of_dvd lift)
    (fun r rp rd => factors r rp (rd.trans ⟨j,eq⟩))
  have both:=split od
  exact ⟨p,q,pp,qp,ne,pa,qa,(both ▸ dvd_mul_of_dvd_left pa _).trans lift,
    (both ▸ dvd_mul_of_dvd_right qa _).trans lift,pr,qr⟩

/-- Each nontrivial divisor consumes two different primes beyond 5. -/
theorem count {m : ℕ} (om : Odd m) (sq : Squarefree (4^m+1))
    (factors : ∀p : ℕ,p.Prime→p∣m→11≤p) :
    2*(m.divisors.erase 1).card≤((4^m+1).primeFactors.erase 5).card := by
  classical
  let T:=m.divisors.erase 1
  let P:=(4^m+1).primeFactors.erase 5
  let W:=fun d : ℕ => P.filter (fun p => orderOf (-4:ZMod p)=d)
  have pairs (d : ℕ) (mem : d∈T) : 2≤(W d).card := by
    obtain ⟨ne,md⟩:=Finset.mem_erase.mp mem
    have pos:=Nat.pos_of_mem_divisors md
    obtain ⟨p,q,pp,qp,diff,_,_,pd,qd,pr,qr⟩:=at_divisor om sq factors (by omega : 1<d) (Nat.mem_divisors.mp md).1
    have inSet {s : ℕ} (sp : s.Prime) (sd : s∣4^m+1) (ord : orderOf (-4:ZMod s)=d) : s∈W d := by
      have s5 : s≠5 := by rintro rfl; rw [show orderOf (-4:ZMod 5)=1 from orderOf_eq_one_iff.mpr (by decide)] at ord; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨s5,Nat.mem_primeFactors.mpr ⟨sp,sd,Nat.succ_ne_zero _⟩⟩,ord⟩
    exact Finset.one_lt_card.mpr ⟨p,inSet pp pd pr,q,inSet qp qd qr,diff⟩
  have dis : (T:Set ℕ).PairwiseDisjoint W := by
    intro d _ j _ ne
    apply Finset.disjoint_left.mpr
    intro p a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have sub : T.biUnion W⊆P := by
    intro p hp
    obtain ⟨d,_,mem⟩:=Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp mem).1
  calc 2*T.card = ∑_∈T,2 := by simp [Nat.mul_comm]
       _ ≤ ∑d∈T,(W d).card := Finset.sum_le_sum pairs
       _ = (T.biUnion W).card := (Finset.card_biUnion dis).symm
       _ ≤ P.card := Finset.card_le_card sub

end BinaryPrimitivePairs
#print axioms BinaryPrimitivePairs.split
#print axioms BinaryPrimitivePairs.block_mass
#print axioms BinaryPrimitivePairs.two_primes
#print axioms BinaryPrimitivePairs.at_divisor
#print axioms BinaryPrimitivePairs.count
