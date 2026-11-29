import OneSuccessorClassification

/-! # Exactly five unitary perfect numbers through successor threshold 25

For each threshold from 11 to 25, the same five numbers are the full list.
The case analysis has no bound on the size of the number. The last proof
uses 380 prime powers, 1,151 tagged divisors and 18 explicit exclusions.
All arithmetic data are checked in the kernel.

The threshold may also grow. Write m=2a, with a the exponent of 2 in n.
For a at least 128 a passing threshold B satisfies
m <= 4 (floor(log2 m)+1) 2^B. A second binomial estimate proves that
for every constant D, only finitely many unitary perfect numbers pass
at threshold floor(log2 m)+D. A uniform additive allowance for all
solutions is equivalent to the original conjecture.

The cyclotomic valuation lemma comes from the public R5.H1 proof by
@Hankyone, with valuation lemmas by @JamesSlash and @sebastianbachmaier,
blob ac1cee69ebc524ea64b6951d49203dce74d9f7dc. The lower estimate for
cyclotomic values is classical (Glasby, Lübeck, Niemeyer and Praeger,
Journal of the Australian Mathematical Society, DOI 10.1017/S1446788715000269).
The imported file gives the threshold-11 classification and credits its
sources. The subsequent elementary inequalities and census are by
@kaleidoKurt with Codex. -/

namespace OMA.E1052R5H1
open Polynomial

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  haveI := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  haveI : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

end OMA.E1052R5H1

namespace OddShiftOrder
open Polynomial

noncomputable def block (x m : ℕ) := ((cyclotomic m ℤ).eval (x:ℤ)).natAbs

end OddShiftOrder

namespace FixedExponentPrefix
open ComponentCensus CensusFamilies CensusNumbers

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem next_three : ∀a∈([11,12,13]:List ℕ),
    verify [] (a+1) 1 3 (2^(a+1)) (2^a+1)=true := by
  decide +kernel

def four : List ℕ := [6,60,90,87360]

theorem through_thirteen (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2≤13 ↔ n∈four := by
  constructor
  · rintro ⟨hn,small⟩
    let a:=n.factorization 2
    have ap:=exponent_pos hn
    by_cases low : a≤10
    · have mem : a∈List.range' 1 10:=List.mem_range'.mpr
        ⟨a-1,by dsimp [a] at *;omega,by simp;dsimp [a] at *;omega⟩
      obtain ⟨m,hm,eq⟩:=all_exponents hn (a:=a) rfl (through_ten a mem)
      have tab : ∀j∈List.range' 1 10,∀v∈knownOdd j,2^j*v∈four := by decide +kernel
      exact eq ▸ tab a mem m hm
    · have mem : a∈([11,12,13]:List ℕ) := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]
        change a≤13 at small
        omega
      obtain ⟨m,hm,_⟩:=all_exponents hn (a:=a) rfl (next_three a mem)
      exact (List.not_mem_nil hm).elim
  · intro mem
    have tab : ∀v∈four,v∈SuccessorClassification.five ∧ v.factorization 2≤13 := by decide +kernel
    obtain ⟨known,small⟩:=tab n mem
    exact ⟨((SuccessorClassification.classified n).mpr known).1,small⟩

end FixedExponentPrefix

namespace FixedComponentExclusions
open ComponentCensus CensusFamilies

set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

/-- Start the verified census after removing any prescribed full odd component. -/
theorem with_component {n a c N D g : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (exp : n.factorization 2=a) (mem : c∈parts n) (gp : 0<g)
    (np : 0<N) (dp : 0<D) (cop : N.Coprime D)
    (num : 2^(a+1)*c=g*N) (den : (2^a+1)*(c+1)=g*D) {ends : List ℕ}
    (check : verify ends a c 3 N D=true) : ∃m∈ends,n=2^a*m := by
  obtain ⟨info,pair,prod,bal,len⟩:=data hn
  rw [exp] at prod bal len
  let S:=(parts n).erase c
  have mx : c*mass S=mass (parts n):=Finset.mul_prod_erase _ id mem
  have ux : (c+1)*up S=up (parts n):=Finset.mul_prod_erase _ (fun x : ℕ=>x+1) mem
  have smaller : Candidate S:=fun x m=>info x (Finset.mem_of_mem_erase m)
  have dis : c.Coprime (mass S):=Nat.coprime_prod_right_iff.mpr (fun x m=>
    pair mem (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm)
  have count:=Finset.card_erase_add_one mem
  rw [←mx,←ux,←Nat.mul_assoc,←Nat.mul_assoc,num,den,Nat.mul_assoc,Nat.mul_assoc] at bal
  have normalized:=Nat.eq_of_mul_eq_mul_left gp bal
  have finished:=sound ends a c 3 N D S smaller (pair.mono (Finset.erase_subset _ _)) dis
    (fun x m=>by have big:=(smaller x m).1;have odd:=Nat.odd_iff.mp (smaller x m).2.1;omega)
    np dp cop (by dsimp [S];omega) normalized check
  exact ⟨mass (parts n),mx ▸ finished,prod⟩

theorem fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (exp : n.factorization 2=14) :
    n.factorization 113≠1 := by
  intro one
  have mem : 113∈parts n := by
    apply Finset.mem_image.mpr
    have prime : Nat.Prime 113 := by decide
    have dvd:=Nat.dvd_of_factorization_pos (p:=113) (n:=n) (by omega)
    exact ⟨113,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨prime,dvd,hn.2.ne'⟩⟩,
      by simp [OneSuccessor.part,one]⟩
  have chk : verify [] 14 113 3 16384 8265=true := by decide +kernel
  obtain ⟨m,hm,_⟩:=with_component hn exp mem (g:=226) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) chk
  exact List.not_mem_nil hm

theorem odd_cases : ∀a∈([15,17]:List ℕ),verify [] (a+1) 1 3 (2^(a+1)) (2^a+1)=true := by
  decide +kernel

theorem fifteen_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2≠15 ∧ n.factorization 2≠17 := by
  have no (a : ℕ) (mem : a∈([15,17]:List ℕ)) (eq : n.factorization 2=a) : False := by
    obtain ⟨m,hm,_⟩:=all_exponents hn eq (odd_cases a mem)
    exact List.not_mem_nil hm
  exact ⟨no 15 (by decide),no 17 (by decide)⟩

end FixedComponentExclusions

namespace BinarySeedGrowth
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
    {z : ℂ} (size : 2≤‖z‖) :
    ‖z‖^n.totient≤4*‖(cyclotomic n ℂ).eval z‖ := by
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
  let y:ℝ:=1/2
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
  have sub : S⊆Finset.Ico 2 (n+1) := by
    intro j mem
    obtain ⟨neq,inD⟩:=Finset.mem_erase.mp mem
    exact Finset.mem_Ico.mpr ⟨by have := Nat.pos_of_mem_divisors inD;omega,Nat.lt_succ_of_le (Nat.le_of_dvd pos (Nat.mem_divisors.mp inD).1)⟩
  have small : ∑j∈S,y^j≤1/2 := by
    calc (∑j∈S,y^j) ≤ ∑j∈Finset.Ico 2 (n+1),y^j :=
           Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => pow_nonneg y0 j)
         _ ≤ y^2/(1-y) := geom_sum_Ico_le_of_lt_one y0 (by norm_num [y])
         _ ≤ _ := by norm_num [y]
  have remainder : (1/2:ℝ)≤∏j∈S,(1-y^j) :=
    (by linarith : 1/2≤1-∑j∈S,y^j).trans
      (product_complements S (fun j => y^j) (fun j _ => pow_nonneg y0 j) (fun _ _ => pow_le_one₀ y0 y1))
  have full : (1/4:ℝ)≤f n := by
    calc 1/4 = (1-y^1)*(1/2) := by norm_num [y]
         _ ≤ (1-y^1)*∏j∈S,(1-y^j) := mul_le_mul_of_nonneg_left remainder (by norm_num [y])
         _ = ∏j∈n.divisors,(1-y^j) := Finset.mul_prod_erase _ (fun j : ℕ => 1-y^j) (Nat.one_mem_divisors.mpr pos.ne')
         _ ≤ ∏j∈n.divisors,g j ^ μ (n/j) := Finset.prod_le_prod
           (fun j _ => sub_nonneg.mpr (pow_le_one₀ y0 y1)) (fun j m => estimate j (Nat.pos_of_mem_divisors m))
         _ = f n := inversion
  have final := (le_div_iff₀ (pow_pos zpos n.totient)).mp full
  linarith

theorem mass_lower {m : ℕ} (mp : 0 < m) : 2^m.totient≤4*OddShiftOrder.block 2 m := by
  have normTwo : ‖(2:ℂ)‖=2 := by norm_num
  have low:=cyclotomic_lower (z:=(2:ℂ)) mp (le_of_eq normTwo.symm)
  have cast := cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom ℂ)
  simp only [eq_intCast,Int.cast_ofNat] at cast
  rw [normTwo,cast,Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs] at low
  exact_mod_cast low


/-- Only primes of exact order m require a bound. All other primes in this
cyclotomic value contribute at most a divisor of the index itself. -/
theorem index_bound {m P : ℕ} (big : 1 < m) (positive : 0 < P)
    (cap : ∀p∈(OddShiftOrder.block 2 m).primeFactors,orderOf (2:ZMod p)=m →
      p^(OddShiftOrder.block 2 m).factorization p≤P) :
    2^m.totient≤4*m*P^((P-1)/m) := by
  classical
  let C:=OddShiftOrder.block 2 m
  let E:=C.primeFactors.filter (·∣m)
  let T:=C.primeFactors.filter (fun p=>¬p∣m)
  have lower:=mass_lower (m:=m) (by omega)
  change 2^m.totient≤4*C at lower
  have Cpos : 0<C := by
    have h : 0<(2:ℕ)^m.totient:=by positivity
    omega
  have odd : ¬(2:ℤ)∣(cyclotomic m ℤ).eval 2 := by
    have h:=sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic m ℤ)
    rw [←coeff_zero_eq_eval_zero,cyclotomic_coeff_zero ℤ (by omega)] at h
    intro dv
    have z:=dvd_sub dv h
    norm_num at z
  have primes {p : ℕ} (mem : p∈C.primeFactors) := Nat.prime_of_mem_primeFactors mem
  have inIndex {p : ℕ} (mem : p∈E) : p∈m.primeFactors := by
    obtain ⟨member,dvd⟩:=Finset.mem_filter.mp mem
    exact Nat.mem_primeFactors.mpr ⟨primes member,dvd,by omega⟩
  have once {p : ℕ} (mem : p∈E) : C.factorization p≤1 := by
    obtain ⟨member,dvd⟩:=Finset.mem_filter.mp mem
    have pp:=primes member
    have intDiv : (p:ℤ)∣(cyclotomic m ℤ).eval 2 := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors member)
    have notTwo : p≠2 := fun z=>odd (by simpa only [z,Nat.cast_ofNat] using intDiv)
    have no:=(OMA.E1052R5H1.P_lemma 2 (by norm_num) m p (by omega) pp notTwo dvd intDiv).2
    by_contra! two
    have sq : p^2∣C := (pp.pow_dvd_iff_le_factorization Cpos.ne').mpr (by omega)
    have asInt : ((p^2:ℕ):ℤ)∣(cyclotomic m ℤ).eval 2 := Int.natCast_dvd.mpr sq
    exact no (by simpa only [Nat.cast_pow] using asInt)
  have exceptional : (∏p∈E,p^C.factorization p) ≤ m := by
    calc (∏p∈E,p^C.factorization p) ≤ ∏p∈E,p^m.factorization p := by
           apply Finset.prod_le_prod'
           intro p pm
           obtain ⟨prime,dvd,nz⟩:=Nat.mem_primeFactors.mp (inIndex pm)
           exact Nat.pow_le_pow_right prime.pos ((once pm).trans (prime.factorization_pos_of_dvd nz dvd))
         _ ≤ ∏p∈m.primeFactors,p^m.factorization p := by
           apply Finset.prod_le_prod_of_subset_of_one_le (fun p h=>inIndex h)
           · intro p mem
             exact Nat.zero_le _
           · intro p mem _
             exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors mem).pos
         _ = _ := (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  have primitive {p : ℕ} (mem : p∈T) : m∣p-1 ∧ p^C.factorization p≤P ∧ p≤P := by
    obtain ⟨member,nondiv⟩:=Finset.mem_filter.mp mem
    have pp:=primes member
    let : Fact p.Prime:=⟨pp⟩
    let : NeZero (m:ZMod p):=⟨by rw [Ne,ZMod.natCast_eq_zero_iff];exact nondiv⟩
    have root : IsRoot (cyclotomic m (ZMod p)) (2:ZMod p) := by
      rw [IsRoot.def]
      have h:=cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom (ZMod p))
      simp only [eq_intCast,Int.cast_ofNat] at h
      rw [h,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors member)
    have ord:=(isRoot_cyclotomic_iff.mp root)
    have eq:=ord.eq_orderOf
    have bound:=cap p member eq.symm
    have ep:=pp.factorization_pos_of_dvd Cpos.ne' (Nat.dvd_of_mem_primeFactors member)
    exact ⟨eq ▸ ZMod.orderOf_dvd_card_sub_one (ord.ne_zero (by omega)),bound,(Nat.le_self_pow ep.ne' p).trans bound⟩
  have count : T.card≤(P-1)/m := by
    calc T.card ≤ (Finset.Icc 1 ((P-1)/m)).card := by
           apply Finset.card_le_card_of_injOn (fun p=>(p-1)/m)
           · intro p mem
             obtain ⟨dvd,_,small⟩:=primitive mem
             have p2:=(primes (Finset.mem_filter.mp mem).1).two_le
             exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dvd) (by omega),
               Nat.div_le_div_right (by omega)⟩
           · intro p pm q qm eq
             have hp:=Nat.div_mul_cancel (primitive pm).1
             have hq:=Nat.div_mul_cancel (primitive qm).1
             have same:=(hp.symm.trans (congrArg (·*m) eq)).trans hq
             have pk:=(primes (Finset.mem_filter.mp pm).1).two_le
             have qk:=(primes (Finset.mem_filter.mp qm).1).two_le
             omega
         _ = _ := by simp
  have regular : (∏p∈T,p^C.factorization p)≤P^((P-1)/m) := by
    calc (∏p∈T,p^C.factorization p) ≤ ∏_∈T,P := Finset.prod_le_prod' fun p h=>(primitive h).2.1
         _ = P^T.card := by simp
         _ ≤ _ := Nat.pow_le_pow_right positive count
  have all : (∏p∈E,p^C.factorization p)*(∏p∈T,p^C.factorization p)=C := by
    dsimp only [E,T]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization Cpos.ne').symm
  rw [←all] at lower
  exact lower.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (Nat.mul_le_mul exceptional regular))

def bits (n : ℕ) := Nat.log 2 n+1
def phi (n : ℕ) := (n/(∏p∈n.primeFactors,p))*(∏p∈n.primeFactors,(p-1))

theorem phi_val (n : ℕ) : phi n=n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm

theorem totient_square (n : ℕ) (pos : 0<n) : n≤2*n.totient^2 := by
  classical
  let S:=n.primeFactors
  let D:=∏p∈S,p
  let H:=∏p∈S,(p-1)
  have each : D ≤ (∏p∈S,if p=2 then 2 else 1)*H^2 := by
    dsimp only [D,H]
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p mem
    have lb:=(Nat.prime_of_mem_primeFactors mem).two_le
    by_cases eq : p=2
    · simp [eq]
    · rw [if_neg eq,one_mul]
      have h : 2≤p-1 := by omega
      have add : p-1+1=p := by omega
      nlinarith only [add,Nat.mul_le_mul_right (p-1) h,h]
  have small : (∏p∈S,if p=2 then (2:ℕ) else 1)≤2 := by
    simp only [Finset.prod_ite_eq'];split <;> decide
  have qpos : 1≤n/D:=Nat.div_pos (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd n))
    (Finset.prod_pos (fun p mem=>(Nat.prime_of_mem_primeFactors mem).pos))
  have qm:=(Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n))
  have fe : n.totient=(n/D)*H:=Nat.totient_eq_div_primeFactors_mul n
  have step:=Nat.mul_le_mul_left (n/D) (each.trans (Nat.mul_le_mul_right (H^2) small))
  change (n/D)*D≤_ at step
  change (n/D)*D=n at qm
  rw [qm] at step
  rw [fe]
  apply step.trans
  nlinarith only [Nat.mul_le_mul_right ((n/D)*(2*H^2)) qpos]

private theorem power_beats (t : ℕ) (ten : 10≤t) : 8*t^2<2^t := by
  induction t,ten using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ (2:ℕ) t]
    nlinarith only [ih,Nat.mul_le_mul_right t (by omega : 3≤t),ht]

private theorem large_index {a : ℕ} (ten : 10≤a) : 4*(2*a)<2^(2*a).totient := by
  have len:=totient_square (2*a) (by omega)
  by_cases hi : 10≤(2*a).totient
  · exact (by omega : 4*(2*a)≤8*(2*a).totient^2).trans_lt (power_beats _ hi)
  · have cmp:=Nat.pow_le_pow_left (by omega : (2*a).totient≤9) 2
    have small : a∈List.range 82 := List.mem_range.mpr (by norm_num at cmp;omega)
    have tab : ∀j∈List.range 82,10≤j → 4*(2*j)<2^(phi (2*j)) := by decide +kernel
    simpa only [phi_val] using tab a small ten

theorem block_dvd_seed {a : ℕ} (ap : 0<a) : OddShiftOrder.block 2 (2*a)∣2^a+1 := by
  have proper : a∈(2*a).properDivisors:=Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have dv:=(evalRingHom (2:ℤ)).map_dvd (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper)
  change ((X^a-1)*cyclotomic (2*a) ℤ).eval 2∣(X^(2*a)-1:ℤ[X]).eval 2 at dv
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at dv
  rw [show 2*a=a+a by omega,pow_add,show (2:ℤ)^a*2^a-1=(2^a-1)*(2^a+1) by ring] at dv
  have pow : (1:ℤ)<2^a := one_lt_pow₀ (by decide) ap.ne'
  have factor:=(mul_dvd_mul_iff_left (by omega : (2:ℤ)^a-1≠0)).mp dv
  have cast : (2:ℤ)^a+1=(((2^a+1:ℕ):ℤ)):=by push_cast;rfl
  rw [cast] at factor
  simpa only [OddShiftOrder.block,Int.natAbs_natCast,Nat.cast_ofNat,two_mul] using (Int.natAbs_dvd_natAbs.mpr factor)

theorem seed_bounds {a P : ℕ} (ten : 10≤a) (positive : 0<P)
    (cap : ∀p∈(2^a+1).primeFactors,p^(2^a+1).factorization p≤P) :
    2*a≤P-1 ∧ phi (2*a)≤2+bits (2*a)+bits P*((P-1)/(2*a)) := by
  have dv:=block_dvd_seed (by omega : 0<a)
  have upper:=index_bound (m:=2*a) (by omega) positive (by
    intro p mem _
    have pp:=Nat.prime_of_mem_primeFactors mem
    have inS:=(Nat.primeFactors_mono dv (Nat.succ_ne_zero _)) mem
    have cp : OddShiftOrder.block 2 (2*a)≠0:=by
      intro z
      rw [z,zero_dvd_iff] at dv
      exact Nat.succ_ne_zero _ dv
    have small:=(Nat.factorization_le_iff_dvd cp (Nat.succ_ne_zero _)).mpr dv p
    exact (Nat.pow_le_pow_right pp.pos small).trans (cap p inS))
  constructor
  · by_contra! low
    rw [Nat.div_eq_of_lt low,pow_zero,mul_one] at upper
    exact (large_index ten).not_ge upper
  · have num (j : ℕ) : j≤2^bits j := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) j).le
    have c:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 (num (2*a)))
      (Nat.pow_le_pow_left (num P) ((P-1)/(2*a)))
    rw [show (4:ℕ)=2^2 from rfl,←pow_add,←pow_mul,←pow_add] at c
    rw [phi_val]
    exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (upper.trans c)

end BinarySeedGrowth

namespace PrimitiveGrowthCriterion
open BinarySeedGrowth OneSuccessor

private theorem prime_ratio (S : Finset ℕ) (large : ∀p∈S,2≤p) :
    (∏p∈S,p)≤(S.card+1)*(∏p∈S,(p-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S above ih =>
    have notMem : p∉S := fun m => lt_irrefl p (above p m)
    have old := ih (fun q m => large q (Finset.mem_insert_of_mem m))
    have room : S⊆Finset.Ico 2 p := fun q m =>
      Finset.mem_Ico.mpr ⟨large q (Finset.mem_insert_of_mem m),above q m⟩
    have card := Finset.card_le_card room
    rw [Nat.card_Ico] at card
    have p2 := large p (Finset.mem_insert_self _ _)
    have step : p*(S.card+1)≤(S.card+2)*(p-1) := by
      have eq : p=p-1+1 := by omega
      nlinarith only [card,show S.card+2≤p by omega,eq]
    rw [Finset.prod_insert notMem,Finset.prod_insert notMem,Finset.card_insert_of_notMem notMem]
    calc p*(∏q∈S,q) ≤ p*((S.card+1)*(∏q∈S,(q-1))) := Nat.mul_le_mul_left p old
         _ ≤ ((S.card+2)*(p-1))*(∏q∈S,(q-1)) := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ step
         _ = _ := by ring

theorem totient_bound (d : ℕ) : d≤(d.primeFactors.card+1)*d.totient := by
  have bound := prime_ratio d.primeFactors (fun _ m => (Nat.mem_primeFactors.mp m).1.two_le)
  have scaled := Nat.mul_le_mul_left d.totient bound
  rw [Nat.totient_mul_prod_primeFactors] at scaled
  have pos : 0<∏p∈d.primeFactors,(p-1) := Finset.prod_pos
    (fun p m => by have := (Nat.mem_primeFactors.mp m).1.two_le; omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scaled


theorem binary_totient {m : ℕ} (mp : 0 < m) : m≤bits m*m.totient := by
  have c : 2^m.primeFactors.card≤ m := by
    calc 2^m.primeFactors.card = ∏_∈m.primeFactors,2 := by simp
         _ ≤ ∏p∈m.primeFactors,p := Finset.prod_le_prod' fun _ h=>(Nat.prime_of_mem_primeFactors h).two_le
         _ ≤ m := Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m)
  have card:=Nat.le_log_of_pow_le (by decide : 1<(2:ℕ)) c
  exact (totient_bound m).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ card))

private theorem cutoff {m : ℕ} (large : 256≤ m) : 2*bits m*(bits m+2)≤ m := by
  have e : 8≤Nat.log 2 m:=Nat.le_log_of_pow_le (by decide) large
  have aux (t : ℕ) (lo : 8≤t) : 2*(t+1)*(t+1+2)≤2^t := by
    induction t,lo using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ (2:ℕ) t]
      nlinarith only [ih,ht,Nat.zero_le (t*t)]
  exact (aux _ e).trans (Nat.pow_log_le_self 2 (by omega))

/-- At least one primitive primary part exceeds the nearly quadratic bound
unless the index is below 256. The hypothesis concerns primitive parts alone. -/
theorem quadratic {m P : ℕ} (large : 256≤ m) (pos : 0<P)
    (cap : ∀p∈(OddShiftOrder.block 2 m).primeFactors,orderOf (2:ZMod p)=m →
      p^(OddShiftOrder.block 2 m).factorization p≤P) : m^2≤4*(bits m)^2*P := by
  let b:=bits m
  have bp : 1≤b:=Nat.succ_pos _
  by_cases already : m^2≤P
  · exact already.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<4*(bits m)^2))
  have mp : 0 < m:=by omega
  have mSmall:=Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) m
  have logP:=Nat.pow_log_le_self 2 pos.ne'
  have scaled : 2^Nat.log 2 P<2^(b*2) := by
    calc 2^Nat.log 2 P ≤ P := logP
         _ < m^2 := Nat.lt_of_not_ge already
         _ ≤ (2^b)^2 := Nat.pow_le_pow_left mSmall.le 2
         _ = _ := (pow_mul 2 b 2).symm
  have boundBits : bits P≤2*b:=by
    have ord:=(Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp scaled
    dsimp only [bits];omega
  let r:=(P-1)/m
  have proof:=index_bound (by omega : 1 < m) pos cap
  have mb (x : ℕ) : x≤2^bits x:=(Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) x).le
  have up:=Nat.mul_le_mul (Nat.mul_le_mul_left 4 (mb m)) (Nat.pow_le_pow_left (mb P) r)
  rw [show (4:ℕ)=2^2 by decide,←pow_add,←pow_mul,←pow_add] at up
  have ex:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (proof.trans up)
  have small : m≤b*((2+b)+2*b*r) :=
    (binary_totient mp).trans (Nat.mul_le_mul_left b
      (ex.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r boundBits) _)))
  have rm : r*m≤P := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  have ratio:=Nat.mul_le_mul_left (2*b^2) rm
  have before:=Nat.mul_le_mul_right m small
  have cut:=Nat.mul_le_mul_right m (cutoff large)
  change 2*b*(b+2)*m≤ m*m at cut
  change m^2≤4*b^2*P
  nlinarith only [before,ratio,cut]

theorem large_primitive {a : ℕ} (large : 128≤a) :
    ∃p∈(2^a+1).primeFactors,orderOf (2:ZMod p)=2*a ∧
      (2*a)^2≤4*(bits (2*a))^2*p^(2^a+1).factorization p := by
  classical
  let m:=2*a
  let C:=OddShiftOrder.block 2 m
  let T:=C.primeFactors.filter (fun p=>orderOf (2:ZMod p)=m)
  have mlarge : 256≤ m:=by dsimp [m];omega
  have lift:=block_dvd_seed (by omega : 0<a)
  have nonempty : T.Nonempty := by
    by_contra none
    have cap:=quadratic (P:=1) mlarge (by decide) (fun p pm ord=>
      (none ⟨p,Finset.mem_filter.mpr ⟨pm,ord⟩⟩).elim)
    have cut:=cutoff mlarge
    have bp : 1≤bits m:=Nat.succ_pos _
    have diff : 2*bits m < m := by
      nlinarith only [cut,bp,Nat.mul_pos bp bp]
    have low:=Nat.pow_lt_pow_left diff (by decide : 2≠0)
    nlinarith only [cap,low]
  obtain ⟨p,pm,largest⟩:=Finset.exists_max_image T (fun t=>t^C.factorization t) nonempty
  obtain ⟨pC,ord⟩:=Finset.mem_filter.mp pm
  have prime:=Nat.prime_of_mem_primeFactors pC
  have nz : C≠0:=fun h=>(Nat.mem_primeFactors.mp pC).2.2 h
  have big:=quadratic mlarge (Nat.pow_pos prime.pos (n:=C.factorization p))
    (fun t tm order=>largest t (Finset.mem_filter.mpr ⟨tm,order⟩))
  have val:=(Nat.factorization_le_iff_dvd nz (Nat.succ_ne_zero _)).mpr lift p
  exact ⟨p,Nat.primeFactors_mono lift (Nat.succ_ne_zero _) pC,ord,
    big.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right prime.pos val))⟩

/-- Elementary explicit cutoff for domination of a power by a polynomial. -/
theorem exp_cutoff {t K d : ℕ} (h : 2^t≤K*t^d) : t<K*(d+1)^(d+1) := by
  let j:=t/(d+1)
  let u:=j+1
  have up : 0<u:=Nat.succ_pos _
  have mass : u^(d+1)≤2^t := by
    calc u^(d+1) ≤ (2^j)^(d+1) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
         _ = 2^(j*(d+1)) := (pow_mul _ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have gap : t<(d+1)*u := by
    have rem:=Nat.mod_lt t (Nat.succ_pos d)
    calc t = t%(d+1)+(d+1)*(t/(d+1)) := (Nat.mod_add_div _ _).symm
         _ < (d+1)+(d+1)*(t/(d+1)) := Nat.add_lt_add_right rem _
         _ = _ := by dsimp [u,j];ring
  have both:=mass.trans (h.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left gap.le d)))
  rw [pow_succ u d,mul_pow] at both
  have clean : u^d*u≤u^d*(K*(d+1)^d) := by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using both
  have tail:=Nat.le_of_mul_le_mul_left clean (Nat.pow_pos up)
  exact gap.trans_le (by simpa only [pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    (Nat.mul_le_mul_left (d+1) tail))

/-- For k=1 the primary components of exact-order primes may grow linearly
with the index. Larger k permit every fixed exponent strictly below two. -/
def Subquadratic (n C k : ℕ) : Prop :=
  let m:=2*n.factorization 2
  ∀p∈(seed n).primeFactors,orderOf (2:ZMod p)=m → (part (seed n) p)^k≤C*m^(2*k-1)

def exponentBound (C k : ℕ) := max 127 (2^((2*C*4^k)*(2*k+1)^(2*k+1)))

theorem exponent_le {n C k : ℕ} (kp : 0<k) (bound : Subquadratic n C k) :
    n.factorization 2≤exponentBound C k := by
  let a:=n.factorization 2
  by_cases big : 128≤a
  · let m:=2*a
    let b:=bits m
    have mp : 0 < m:=by dsimp [m];omega
    obtain ⟨p,pm,ord,lower⟩:=large_primitive big
    let Q:=part (seed n) p
    change m^2≤4*b^2*Q at lower
    have upper : Q^k≤C*m^(2*k-1):=bound p pm ord
    have raised : m^(2*k)≤(4*b^2)^k*Q^k := by
      simpa only [pow_mul,mul_pow] using (Nat.pow_le_pow_left lower k)
    have full:=raised.trans (Nat.mul_le_mul_left ((4*b^2)^k) upper)
    have ex : 2*k=(2*k-1)+1:=by omega
    have lhs : m^(2*k)=m^(2*k-1)*m := by nth_rw 1 [ex];rw [pow_succ]
    rw [lhs] at full
    have cancel : m^(2*k-1)*m ≤ m^(2*k-1)*((4*b^2)^k*C) := by
      simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using full
    have small:=Nat.le_of_mul_le_mul_left cancel (Nat.pow_pos mp)
    rw [mul_pow,←pow_mul] at small
    have power : 2^b≤(2*C*4^k)*b^(2*k) := by
      calc 2^b = 2*(2^Nat.log 2 m) := by dsimp [b,bits];rw [pow_succ,Nat.mul_comm]
           _ ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 mp.ne')
           _ ≤ _ := by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left 2 small
    have bmax:=exp_cutoff power
    have mmax:= (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) m).le.trans
      (Nat.pow_le_pow_right (by decide) bmax.le)
    exact (show a ≤ m by dsimp [m];omega).trans (mmax.trans (Nat.le_max_right _ _))
  · exact (show a≤127 by omega).trans (Nat.le_max_left _ _)

theorem finite_at (C k : ℕ) (kp : 0<k) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Subquadratic n C k}.Finite := by
  open OMA.R_Erdos1052_erdos_1052_R1 in
  apply ((Set.finite_Iic (exponentBound C k+2)).biUnion (fun j _=>finite_card_primeFactors j)).subset
  intro n h
  have count:=OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le h.1
  rw [←Nat.factorization_def _ Nat.prime_two] at count
  have low:=exponent_le kp h.2
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,by change n.primeFactors.card≤exponentBound C k+2;omega,h.1,rfl⟩

theorem original_iff (k : ℕ) (kp : 0<k) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃C : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → Subquadratic n C k := by
  constructor
  · intro finite
    obtain ⟨C,cap⟩:=(finite.image (fun n : ℕ=>n^k)).bddAbove
    refine ⟨C,fun n hn p _ _=>?_⟩
    have ap:=CensusFamilies.exponent_pos hn
    have inN:=(Nat.ordProj_dvd (seed n) p).trans (seed_dvd_number hn ap)
    have size:=Nat.le_of_dvd hn.2 inN
    have big:=Nat.pow_le_pow_left size k
    have pos : 0<2*n.factorization 2:=by omega
    exact big.trans ((cap ⟨n,hn,rfl⟩).trans (Nat.le_mul_of_pos_right C (Nat.pow_pos pos)))
  · rintro ⟨C,all⟩
    exact (finite_at C k kp).subset fun n hn=>⟨hn,all n hn⟩

end PrimitiveGrowthCriterion

namespace LogarithmicSuccessor
open OneSuccessor PrimitiveGrowthCriterion BinarySeedGrowth

/-- The upper half of an interval contributes at most one further power
of each prime. If it contributes one, there is a carry in the indicated
binomial coefficient. -/
theorem half_dvd {n k h : ℕ} (np : 0<n) (sp : k+h=n) (kh : k≤h) :
    Nat.lcmUpto n∣n.choose k*Nat.lcmUpto h := by
  have kn : k≤n:=by omega
  have nonzero:=Nat.choose_ne_zero kn
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (Nat.mul_ne_zero nonzero (Nat.lcmUpto_ne_zero h))).mp
  intro p pp
  rw [Nat.factorization_mul nonzero (Nat.lcmUpto_ne_zero h),Finsupp.add_apply,
    Nat.factorization_lcmUpto n pp,Nat.factorization_lcmUpto h pp]
  let r:=Nat.log p n
  by_cases small : r≤Nat.log p h
  · exact small.trans (Nat.le_add_left ..)
  have lo : h<p^r:=lt_of_not_ge (fun le=>small (Nat.le_log_of_pow_le pp.one_lt le))
  have hi : p^r≤n:=Nat.pow_log_le_self p np.ne'
  have rp : 0<r:=by omega
  have next : r≤Nat.log p h+1:=by
    have eq : r=r-1+1:=by omega
    have repr : p^r=p^(r-1)*p:=by nth_rw 1 [eq];rw [pow_succ]
    have prev : p^(r-1)≤h:=by
      rw [repr] at hi
      have doubled:=Nat.mul_le_mul_left (p^(r-1)) pp.two_le
      omega
    have lower:=Nat.le_log_of_pow_le pp.one_lt prev
    omega
  have carry : 0<(n.choose k).factorization p:=by
    rw [Nat.factorization_choose (b:=r+1) pp kn (by dsimp [r];omega)]
    apply Finset.card_pos.mpr
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨rp,Nat.lt_succ_self _⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt (kh.trans_lt lo),show n-k=h by omega,Nat.mod_eq_of_lt lo]
    simpa only [sp] using hi
  change r≤(n.choose k).factorization p+Nat.log p h
  omega

theorem lcm_upper (n : ℕ) : Nat.lcmUpto n≤4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases tiny : n≤1
    · interval_cases n <;> decide
    let k:=n/2
    let h:=n-k
    have sp : k+h=n:=by dsimp [k,h];omega
    have minor : k≤h:=by dsimp [k,h];omega
    have hs : h<n:=by dsimp [h,k];omega
    have parity : n-1+2*h≤2*n:=by dsimp [h,k];omega
    have dvd:=half_dvd (by omega : 0<n) sp minor
    have pos:=Nat.mul_pos (Nat.pos_of_ne_zero (Nat.choose_ne_zero (by omega : k≤n))) (Nat.lcmUpto_pos h)
    have bin : n.choose k≤2^(n-1):=by
      have eq : n-1+1=n:=by omega
      exact eq ▸ Nat.choose_succ_le_two_pow (n-1) k
    calc Nat.lcmUpto n ≤ n.choose k*Nat.lcmUpto h := Nat.le_of_dvd pos dvd
         _ ≤ 2^(n-1)*4^h := Nat.mul_le_mul bin (ih h hs)
         _ ≤ 4^n := by
           rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add]
           exact Nat.pow_le_pow_right (by decide) parity

theorem odd_upper (B : ℕ) : oddLCM B≤4^B := by
  have dv : oddLCM B∣Nat.lcmUpto B:=Finset.lcm_dvd (fun j m=>Finset.dvd_lcm (f:=id) (Finset.mem_filter.mp m).1)
  exact (Nat.le_of_dvd (Nat.lcmUpto_pos B) dv).trans (lcm_upper _)

private theorem cap {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (test : Test n B) :
    ∀q∈(seed n).primeFactors,part (seed n) q≤2^(2*B+2) := by
  obtain ⟨p,largest,bounds⟩:=test
  obtain ⟨pp,dvd,_⟩:=Nat.mem_primeFactors.mp largest.1
  have ap:=CensusFamilies.exponent_pos hn
  have dv:=successor_dvd pp ap dvd bounds
  have small:=Nat.le_of_dvd (Nat.mul_pos (by decide) (oddLCM_pos B)) dv
  have ex:=(Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hn.2.ne').mpr (seed_dvd_number hn ap) p
  have psmall : part (seed n) p≤part n p:=Nat.pow_le_pow_right pp.pos ex
  change part n p+1≤4*oddLCM B at small
  intro q mem
  calc part (seed n) q ≤ part (seed n) p := largest.2 q mem
       _ ≤ 4*oddLCM B := psmall.trans (by omega)
       _ ≤ 4*4^B := Nat.mul_le_mul_left 4 (odd_upper B)
       _ = 2^(2*B+2) := by rw [pow_add,pow_mul];norm_num;ring

/-- A large binary index m needs a successor threshold B such that
m is no larger than four times its binary length times two to the B. -/
theorem threshold_lower {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (test : Test n B)
    (large : 128≤n.factorization 2) :
    2*n.factorization 2≤4*bits (2*n.factorization 2)*2^B := by
  let m:=2*n.factorization 2
  obtain ⟨p,mem,_,growth⟩:=large_primitive large
  have lift:=Nat.mul_le_mul_left (4*(bits m)^2) (cap hn test p mem)
  change _≤4*(bits m)^2*part (seed n) p at growth
  have sq : m^2≤(4*bits m*2^B)^2:=by
    calc _ ≤ 4*(bits m)^2*2^(2*B+2) := growth.trans lift
         _ = _ := by rw [pow_add,Nat.mul_comm 2 B,pow_mul];ring
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp sq

/-- The threshold may grow with the index. For each k the allowed slope
in the base-two logarithm is 1-1/(2k), with any fixed additive allowance. -/
def TestAt (n D k : ℕ) : Prop := let m:=2*n.factorization 2
  ∃B,Test n B ∧ 2*k*B≤(2*k-1)*(Nat.log 2 m)+D

theorem finite_at (D k : ℕ) (kp : 0<k) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ TestAt n D k}.Finite := by
  apply (PrimitiveGrowthCriterion.finite_at (2^(D+2*k)) k kp).subset
  rintro n ⟨hn,B,test,slope⟩
  refine ⟨hn,?_⟩
  let m:=2*n.factorization 2
  have mp : 0 < m:=by have :=CensusFamilies.exponent_pos hn;dsimp [m];omega
  intro p mem _
  calc (part (seed n) p)^k ≤ (2^(2*B+2))^k := Nat.pow_le_pow_left (cap hn test p mem) k
       _ = 2^(2*k*B+2*k) := by rw [←pow_mul];congr 1;ring
       _ ≤ 2^(D+2*k+(Nat.log 2 m)*(2*k-1)) := by
         apply Nat.pow_le_pow_right (by decide)
         change 2*k*B≤(2*k-1)*(Nat.log 2 m)+D at slope
         rw [Nat.mul_comm (2*k-1)] at slope
         omega
       _ = 2^(D+2*k)*(2^(Nat.log 2 m))^(2*k-1) := by rw [pow_add,pow_mul]
       _ ≤ 2^(D+2*k)*m^(2*k-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 mp.ne') _)

theorem original_iff (k : ℕ) (kp : 0<k) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃D,∀n,Erdos1052.IsUnitaryPerfect n → TestAt n D k := by
  constructor
  · intro fin
    obtain ⟨B,all⟩:=OneSuccessor.original_iff.mp fin
    exact ⟨2*k*B,fun n hn=>⟨B,all n hn,Nat.le_add_left ..⟩⟩
  · rintro ⟨D,all⟩
    exact (finite_at D k kp).subset fun n hn=>⟨hn,all n hn⟩

end LogarithmicSuccessor

namespace FullLogSuccessor
open OneSuccessor PrimitiveGrowthCriterion BinarySeedGrowth

private theorem carry {t u : ℕ} (lo : t<u) (hi : u≤6*t) :
    u≤(3*t)%u+(3*t)%u ∨ u≤t%u+(2*t)%u := by
  rw [Nat.mod_eq_of_lt lo]
  by_cases high : 3*t<u
  · left;rw [Nat.mod_eq_of_lt high];omega
  by_cases mid : 2*t<u
  · right;rw [Nat.mod_eq_of_lt mid];omega
  by_cases above : 3*t<2*u
  · have eq : 3*t=u+(3*t-u):=by omega
    have short : 3*t-u<u:=by omega
    left
    rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt short]
    omega
  · have eq : 2*t=u+(2*t-u):=by omega
    have short : 2*t-u<u:=by omega
    right
    rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt short]
    omega

theorem six_dvd (t : ℕ) (tp : 0<t) :
    Nat.lcmUpto (6*t)∣((6*t).choose (3*t)*(3*t).choose t)*Nat.lcmUpto t := by
  let x:=(6*t).choose (3*t)
  let y:=(3*t).choose t
  have sx : x≠0:=Nat.choose_ne_zero (by omega)
  have sy : y≠0:=Nat.choose_ne_zero (by omega)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (Nat.mul_ne_zero (Nat.mul_ne_zero sx sy) (Nat.lcmUpto_ne_zero t))).mp
  intro p pp
  rw [Nat.factorization_mul (Nat.mul_ne_zero sx sy) (Nat.lcmUpto_ne_zero t),
    Nat.factorization_mul sx sy,Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_lcmUpto _ pp,
    Nat.factorization_lcmUpto _ pp]
  let r:=Nat.log p (6*t)
  let s:=Nat.log p t
  let I:=Finset.Ico 1 (r+1)
  let A:=I.filter (fun j=>p^j≤(3*t)%p^j+(3*t)%p^j)
  let B:=I.filter (fun j=>p^j≤t%p^j+(2*t)%p^j)
  have cA : x.factorization p=A.card:=by
    dsimp only [x,A,I]
    rw [Nat.factorization_choose (b:=r+1) pp (by omega) (by dsimp [r];omega)]
    rw [show 6*t-3*t=3*t by omega]
  have cB : y.factorization p=B.card:=by
    dsimp only [y,B,I]
    have logs : Nat.log p (3*t)≤r:=Nat.log_mono_right (by omega)
    rw [Nat.factorization_choose (b:=r+1) pp (by omega) (by omega)]
    rw [show 3*t-t=2*t by omega]
  have subset : Finset.Ico (s+1) (r+1)⊆A∪B:=by
    intro j m
    obtain ⟨low,high⟩:=Finset.mem_Ico.mp m
    have range : j∈I:=Finset.mem_Ico.mpr ⟨by omega,high⟩
    have small : t<p^j:=lt_of_not_ge (fun bound=>by have l:=Nat.le_log_of_pow_le pp.one_lt bound;change j ≤ s at l;omega)
    have big : p^j≤6*t:=(Nat.pow_le_pow_right pp.pos (show j≤r by omega)).trans
      (Nat.pow_log_le_self p (by omega))
    rcases carry small big with a|b
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨range,a⟩)
    · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨range,b⟩)
  have mass:=(Finset.card_le_card subset).trans (Finset.card_union_le A B)
  rw [Nat.card_Ico,←cA,←cB] at mass
  change r≤x.factorization p+y.factorization p+s
  omega

theorem lcm_bound (n : ℕ) : (Nat.lcmUpto n)^10≤2^(19*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤108
    · have tab : ∀j∈List.range 109,(Nat.lcmUpto j)^10≤2^(19*j):=by decide +kernel
      exact tab n (List.mem_range.mpr (by omega))
    let t:=(n+5)/6
    have tp : 0<t:=by dsimp [t];omega
    have cover : n≤6*t:=by dsimp [t];omega
    have price : 109*t≤19*n:=by dsimp [t];omega
    have initial : Nat.lcmUpto n∣Nat.lcmUpto (6*t):=Finset.lcm_dvd fun j m=>
      Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp m).1,(Finset.mem_Icc.mp m).2.trans cover⟩)
    let b:=(6*t).choose (3*t)*(3*t).choose t
    have bp : 0<b:=Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    have value : Nat.lcmUpto n≤b*Nat.lcmUpto t:=Nat.le_of_dvd (Nat.mul_pos bp (Nat.lcmUpto_pos _))
      (initial.trans (six_dvd t tp))
    have coeff : b≤2^(9*t):=by
      have bounds:=Nat.mul_le_mul (Nat.choose_le_two_pow (6*t) (3*t)) (Nat.choose_le_two_pow (3*t) t)
      rwa [←pow_add,show 6*t+3*t=9*t by omega] at bounds
    calc (Nat.lcmUpto n)^10 ≤ (b*Nat.lcmUpto t)^10 := Nat.pow_le_pow_left value _
         _ = b^10*(Nat.lcmUpto t)^10 := mul_pow _ _ _
         _ ≤ (2^(9*t))^10*2^(19*t) := Nat.mul_le_mul (Nat.pow_le_pow_left coeff _) (ih t (by dsimp [t];omega))
         _ = 2^(109*t) := by rw [←pow_mul,←pow_add];congr 1;ring
         _ ≤ 2^(19*n) := Nat.pow_le_pow_right (by decide) price

private theorem odd_bound (B : ℕ) : (oddLCM B)^10≤2^(19*B) := by
  have dv : oddLCM B∣Nat.lcmUpto B:=Finset.lcm_dvd (fun j m=>Finset.dvd_lcm (f:=id) (Finset.mem_filter.mp m).1)
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.lcmUpto_pos _) dv) _).trans (lcm_bound B)

def TestAt (n D : ℕ) := Test n (Nat.log 2 (2*n.factorization 2)+D)

theorem finite_at (D : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ TestAt n D}.Finite := by
  apply (PrimitiveGrowthCriterion.finite_at (4^10*2^(19*D)) 10 (by decide)).subset
  rintro n ⟨hn,p,largest,test⟩
  let m:=2*n.factorization 2
  let B:=Nat.log 2 m+D
  obtain ⟨pp,pd,_⟩:=Nat.mem_primeFactors.mp largest.1
  have ap:=CensusFamilies.exponent_pos hn
  have pos : 0 < m:=by dsimp [m];omega
  have lift:= (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hn.2.ne').mpr (seed_dvd_number hn ap) p
  have few:=Nat.le_of_dvd (Nat.mul_pos (by decide) (oddLCM_pos B)) (successor_dvd pp ap pd test)
  change part n p+1≤4*oddLCM B at few
  refine ⟨hn,?_⟩
  intro q mem _
  have cap : part (seed n) q≤4*oddLCM B:= (largest.2 q mem).trans
    ((Nat.pow_le_pow_right pp.pos lift).trans (by change part n p≤_;omega))
  calc (part (seed n) q)^10 ≤ (4*oddLCM B)^10 := Nat.pow_le_pow_left cap _
       _ ≤ 4^10*2^(19*B) := by rw [mul_pow];exact Nat.mul_le_mul_left _ (odd_bound B)
       _ = (4^10*2^(19*D))*(2^(Nat.log 2 m))^19 := by dsimp only [B];rw [Nat.mul_add,pow_add,Nat.mul_comm 19 (Nat.log 2 m),pow_mul];ring
       _ ≤ (4^10*2^(19*D))*m^19 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 pos.ne') _)

theorem original_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃D,∀n,Erdos1052.IsUnitaryPerfect n → TestAt n D := by
  constructor
  · intro fin
    obtain ⟨B,all⟩:=OneSuccessor.original_iff.mp fin
    refine ⟨B,fun n hn=>?_⟩
    obtain ⟨p,largest,cap⟩:=all n hn
    exact ⟨p,largest,fun q m odd=>(cap q m odd).trans (Nat.le_add_left ..)⟩
  · rintro ⟨D,all⟩
    exact (finite_at D).subset fun n hn=>⟨hn,all n hn⟩

end FullLogSuccessor

namespace ThresholdSieve
open OneSuccessor BinarySeedGrowth

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

def pow2 (p e : ℕ) := modPow p 2 (bits e) e

theorem pow2_eq {p : ℕ} (pos : 0<p) (e : ℕ) : pow2 p e=2^e%p :=
  modPow_correct _ _ _ _ pos (Nat.lt_pow_succ_log_self (by decide) _)

def divisorsOf : List ℕ→List ℕ
  | []=>[1]
  | x::xs=>(List.range (x+1)).flatMap fun d=>
      if d∣x then (divisorsOf xs).map (d*·) else []

theorem divisor_mem {d : ℕ} (xs : List ℕ) (pos : 0<xs.prod) (dvd : d∣xs.prod) : d∈divisorsOf xs := by
  induction xs generalizing d with
  | nil => simpa [divisorsOf] using (Nat.dvd_one.mp dvd)
  | cons x xs ih =>
    rw [List.prod_cons] at dvd pos
    obtain ⟨a,b,ad,bd,eq⟩:=Nat.dvd_mul.mp dvd
    have xp : 0<x:=Nat.pos_of_mul_pos_right pos
    have prod : 0<xs.prod:=Nat.pos_of_mul_pos_left pos
    have hi:=Nat.le_of_dvd xp ad
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos ad]
    exact List.mem_map.mpr ⟨b,ih prod bd,eq⟩

abbrev Row := ℕ×ℕ×ℕ
abbrev Witness := ℕ×ℕ×ℕ

def wanted (a p v : ℕ) : Prop :=
  a≤13 ∨ (a=14 ∧ p=113 ∧ v=1) ∨ (a=18 ∧ p=109 ∧ v=1)
instance (a p v : ℕ) : Decidable (wanted a p v) := by unfold wanted;infer_instance

def contradicts (a p v : ℕ) (w : Witness) : Bool :=
  let q:=w.1
  let k:=w.2.1
  let j:=w.2.2
  decide (0<k ∧ q^k∣2^a+1 ∧
    (p^v<q^k ∨ (p^j<q^k ∧ ¬p^(j+1)∣2^a+1)))

private theorem obstruction {a p v : ℕ} (pp : p.Prime) (large : Largest (2^a+1) p)
    (exp : (2^a+1).factorization p≤v) {w : Witness} (qp : w.1.Prime)
    (killed : contradicts a p v w=true) : False := by
  obtain ⟨kp,dv,h⟩:=of_decide_eq_true killed
  have qs:=Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self _ kp.ne').trans dv,Nat.succ_ne_zero _⟩
  have limit:=(Nat.pow_le_pow_right qp.pos ((qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp dv)).trans
    (large.2 _ qs)
  change w.1^w.2.1≤p^(2^a+1).factorization p at limit
  rcases h with high|⟨small,no⟩
  · exact high.not_ge (limit.trans (Nat.pow_le_pow_right pp.pos exp))
  · have up:=(Nat.pow_lt_pow_iff_right pp.one_lt).mp (small.trans_le limit)
    exact no ((pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr up)

def rowCheck (ws : List Witness) (r : Row) : Bool :=
  let (p,v,o):=r
  let P:=p^v
  (List.range ((P-1)/o+1)).all fun j=>
    let a:=o*j/2
    if wanted a p v ∨ (pow2 p a+1)%p≠0 then true
    else if 2*a>bits (2*a)*(2+bits (2*a)+bits P*((P-1)/(2*a))) then true
    else if 2+bits (2*a)+bits P*((P-1)/(2*a)) < phi (2*a) then true
    else ws.any (contradicts a p v)

theorem row_sound {a p v o : ℕ} (high : 13<a) (pp : p.Prime) (large : Largest (2^a+1) p)
    (exp : (2^a+1).factorization p≤v)
    (op : 0<o) (ord : orderOf (2:ZMod p)=o) {ws : List Witness}
    (trusted : ∀w∈ws,w.1.Prime) (rangeCheck : rowCheck ws (p,v,o)=true) : wanted a p v := by
  let P:=p^v
  have g:=seed_bounds (by omega : 10≤a) (Nat.pow_pos pp.pos (n:=v)) (fun q qm=>
    (large.2 _ qm).trans (Nat.pow_le_pow_right pp.pos exp))
  have dv:=Nat.dvd_of_mem_primeFactors large.1
  have zero:=(ZMod.natCast_eq_zero_iff (2^a+1) p).mpr dv
  push_cast at zero
  have neg : (2:ZMod p)^a= -1:=by linear_combination zero
  have divides : o∣2*a := by
    rw [←ord]
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2*a=a+a by omega,pow_add,neg];simp
  obtain ⟨j,eq⟩:=divides
  have bounded : j≤(P-1)/o := (Nat.le_div_iff_mul_le op).mpr (by rw [Nat.mul_comm,←eq];exact g.1)
  have rel : o*j/2=a:=by rw [←eq];omega
  have row:=List.all_eq_true.mp rangeCheck j (List.mem_range.mpr (Nat.lt_succ_of_le bounded))
  change (if wanted (o*j/2) p v ∨ (pow2 p (o*j/2)+1)%p≠0 then true
    else if 2*(o*j/2)>bits (2*(o*j/2))*(2+bits (2*(o*j/2))+bits P*((P-1)/(2*(o*j/2)))) then true
    else if 2+bits (2*(o*j/2))+bits P*((P-1)/(2*(o*j/2)))<phi (2*(o*j/2)) then true
    else ws.any (contradicts (o*j/2) p v))=true at row
  rw [rel] at row
  by_contra bad
  have modZero : (pow2 p a+1)%p=0:=by
    rw [pow2_eq pp.pos,Nat.mod_add_mod];exact Nat.mod_eq_zero_of_dvd dv
  have economy:= (PrimitiveGrowthCriterion.binary_totient (m:=2*a) (by omega)).trans
    (Nat.mul_le_mul_left (bits (2*a)) (by simpa only [phi_val] using g.2))
  rw [if_neg (by simp [bad,modZero]),if_neg (Nat.not_lt.mpr economy),if_neg (Nat.not_lt.mpr g.2)] at row
  obtain ⟨w,wm,hit⟩:=List.any_eq_true.mp row
  exact obstruction pp large exp (trusted w wm) hit

end ThresholdSieve

namespace FastShiftEvidence
open ThresholdSieve BinarySeedGrowth

abbrev Step := ℕ×ℕ×List ℕ
abbrev Packet := Row×List ℕ
abbrev Tag := ℕ×ℕ×ℕ

def powerCheck (p b o : ℕ) (fs : List ℕ) : Bool :=
  let f:=modPow p b (bits o)
  decide (0<o ∧ fs.prod=o ∧ f o=1 ∧ ∀q∈fs,f (o/q)≠1)

theorem powers {p b o : ℕ} (big : 1<p) {fs : List ℕ} (factors : ∀q∈fs,q.Prime)
    (checked : powerCheck p b o fs=true) : 0<o ∧ (b:ZMod p)^o=1 ∧
    ∀q : ℕ,q.Prime → q∣o → (b:ZMod p)^(o/q)≠1 := by
  obtain ⟨op,prod,full,parts⟩:=of_decide_eq_true checked
  have cast (k : ℕ) (le : k≤o) : (b:ZMod p)^k=1 ↔ modPow p b (bits o) k=1 := by
    rw [modPow_correct p b (bits o) k (by omega) (le.trans_lt (Nat.lt_pow_succ_log_self (by decide) o))]
    simpa only [Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt big] using (ZMod.natCast_eq_natCast_iff' (b^k) 1 p)
  refine ⟨op,(cast _ le_rfl).mpr full,?_⟩
  intro q qp dvd eq
  rw [←prod] at dvd
  obtain ⟨t,tm,qt⟩:=(Prime.dvd_prod_iff qp.prime).mp dvd
  have same:=(Nat.prime_dvd_prime_iff_eq qp (factors t tm)).mp qt
  exact parts q (same ▸ tm) ((cast _ (Nat.div_le_self o q)).mp eq)

def chain : List ℕ→List Step→Bool
  | _,[]=>true
  | ps,(p,b,fs)::cs=>
      decide (1<p ∧ ∀q∈fs,q∈ps) && powerCheck p b (p-1) fs && chain (p::ps) cs

theorem chain_sound (cs : List Step) (ps : List ℕ) (base : ∀p∈ps,p.Prime)
    (valid : chain ps cs=true) : ∀p∈cs.map Prod.fst ++ ps,p.Prime := by
  induction cs generalizing ps with
  | nil => simpa using base
  | cons c cs ih =>
    obtain ⟨p,b,fs⟩:=c
    obtain ⟨before,tail⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨subs,checked⟩:=Bool.and_eq_true_iff.mp before
    obtain ⟨big,prior⟩:=of_decide_eq_true subs
    obtain ⟨_,full,parts⟩:=powers (p:=p) (b:=b) big (fun q m=>base q (prior q m)) checked
    have prime:=lucas_primality p (b:ZMod p) full parts
    have next:=ih (p::ps) (fun q h=>(List.mem_cons.mp h).elim (fun e=>e ▸ prime) (base q)) tail
    intro q mem
    simp only [List.map_cons,List.mem_append,List.mem_cons] at mem
    exact next q (by simpa only [List.mem_append,List.mem_cons] using (by tauto :
      q∈List.map Prod.fst cs ∨ q=p ∨ q∈ps))

def eligible (d : ℕ) : Bool:=decide (4≤d ∧ Even d)

def tagCheck (ps : List ℕ) (rows : List Row) (t : Tag) : Bool :=
  let (d,b,w):=t
  let u:=d-1
  if w=0 then decide (1<b ∧ b∣u ∧ 1<u/b ∧ b.Coprime (u/b))
  else decide (b∈ps ∧ b^w+1=d ∧ ∃r∈rows,r.1=b ∧ r.2.1=w)

theorem certified_cover {fs ps : List ℕ} {ts : List Tag} {rows : List Row}
    (valid : ts.all (tagCheck ps rows)=true)
    (keys : ts.map Prod.fst=(divisorsOf fs).filter eligible) (primes : ∀b∈ps,b.Prime)
    {p v L : ℕ} (pp : p.Prime) (odd : Odd p) (vp : 0<v) (dvd : p^v+1∣L)
    (prod : fs.prod=L) (lp : 0<L) : ∃o,(p,v,o)∈rows := by
  have num:=Nat.one_lt_pow vp.ne' pp.one_lt
  have low : 4≤p^v+1:=by have od:=Nat.odd_iff.mp (odd.pow (n:=v));omega
  have use : eligible (p^v+1)=true:=decide_eq_true ⟨low,(odd.pow (n:=v)).add_one⟩
  have mem:=List.mem_filter.mpr ⟨divisor_mem fs (prod ▸ lp) (prod ▸ dvd),use⟩
  rw [←keys] at mem
  obtain ⟨⟨d,b,w⟩,tm,eq⟩:=List.mem_map.mp mem
  change d=p^v+1 at eq
  subst d
  have tag:=List.all_eq_true.mp valid _ tm
  unfold tagCheck at tag
  dsimp only at tag
  rw [Nat.add_sub_cancel] at tag
  by_cases z : w=0
  · rw [if_pos z] at tag
    obtain ⟨lb,bd,lc,cop⟩:=of_decide_eq_true tag
    have divides {t : ℕ} (sz : 1<t) (inPow : t∣p^v) : p∣t := by
      obtain ⟨j,_,rfl⟩:=(Nat.dvd_prime_pow pp).mp inPow
      exact dvd_pow_self p (fun e=>by rw [e,pow_zero] at sz;omega)
    have cod : p^v/b∣p^v:=Nat.div_dvd_of_dvd bd
    have impossible:=Nat.eq_one_of_dvd_coprimes cop (divides lb bd) (divides lc cod)
    exact (pp.ne_one impossible).elim
  · rw [if_neg z] at tag
    obtain ⟨bm,power,r,rm,base,ex⟩:=of_decide_eq_true tag
    have bp:=primes b bm
    have poweq : b^w=p^v:=by omega
    have db : b∣p^v:=poweq ▸ dvd_pow_self b z
    have same:=(Nat.prime_dvd_prime_iff_eq bp pp).mp (bp.dvd_of_dvd_pow db)
    rw [same] at poweq
    have e:=Nat.pow_right_injective pp.one_lt poweq
    obtain ⟨s,u,o⟩:=r
    change s=b at base
    change u=w at ex
    exact ⟨o,by simpa only [base,same,ex,e] using rm⟩

def packetCheck (ps : List ℕ) (ws : List Witness) (x : Packet) : Bool :=
  let ((p,v,o),fs):=x
  decide (∀q∈fs,q∈ps) && powerCheck p 2 o fs && rowCheck ws (p,v,o)

theorem checked_row {ps : List ℕ} {ws : List Witness} (primes : ∀p∈ps,p.Prime)
    (trusted : ∀w∈ws,w.1.Prime) {p v o a : ℕ} (high : 13<a) (pp : p.Prime)
    (large : OneSuccessor.Largest (2^a+1) p) (exp : (2^a+1).factorization p≤v)
    {fs : List ℕ} (checked : packetCheck ps ws ((p,v,o),fs)=true) : wanted a p v := by
  obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨inside,pow⟩:=Bool.and_eq_true_iff.mp head
  have sub:=of_decide_eq_true inside
  obtain ⟨op,full,parts⟩:=powers pp.one_lt (fun q m=>primes q (sub q m)) pow
  exact row_sound high pp large exp op (orderOf_eq_of_pow_and_pow_div_prime op full parts) trusted tail

end FastShiftEvidence

namespace ThresholdTwentyFive
open OneSuccessor ThresholdSieve CensusFamilies FastShiftEvidence
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000


def factors : List ℕ := [4,9,25,7,11,13,17,19,23]

def witnesses : List Witness := [(5,2,1),(13,1,1),(29,1,1),(37,1,1),(41,1,2),(109,1,1),(113,1,1),(397,1,1),(2857,1,1),(2971,1,1),(4051,1,1),(5419,1,1),(14449,1,1),(20857,1,1),(157649,1,1),(174763,1,1),(3033169,1,1),(7484047069,1,1)]

private theorem all_join {α : Type} {f : α → Bool} {xs ys : List α}
    (left : xs.all f=true) (right : ys.all f=true) : (xs++ys).all f=true := by
  simp only [List.all_append,left,right,Bool.and_self]

private def small : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,443,449,457,461,463,467,479,487,503,509,523,541,547,557,563,569,571,577,593,601,617,631,641,643,653,659,673,683,701,709,719,727,733,739,751,757,761,769,797,809,811,821,827,829,839,853,857,863,881,883,911,929,947,953,977,997]

private theorem small_ok : ∀p∈small,p.Prime := by decide +kernel

private def cert0 : List Step := [(1009,11,[2,2,2,2,3,3,7]),(1013,3,[2,2,11,23]),(1019,2,[2,509]),(1021,10,[2,2,3,5,17]),(1031,14,[2,5,103]),(1049,3,[2,2,2,131]),(1051,7,[2,3,5,5,7]),(1091,2,[2,5,109]),(1097,3,[2,2,2,137]),(1103,5,[2,19,29]),(1109,2,[2,2,277]),(1123,2,[2,3,11,17]),(1163,5,[2,7,83]),(1201,11,[2,2,2,2,3,5,5]),(1217,3,[2,2,2,2,2,2,19]),(1223,5,[2,13,47]),(1229,2,[2,2,307]),(1259,2,[2,17,37]),(1283,2,[2,641]),(1291,2,[2,3,5,43]),(1361,3,[2,2,2,2,5,17]),(1381,2,[2,2,3,5,23]),(1423,3,[2,3,3,79]),(1427,2,[2,23,31])]

private def primes0 : List ℕ := cert0.map Prod.fst ++ small

private theorem primes0_ok : ∀p∈primes0,p.Prime :=
  chain_sound cert0 small small_ok (by decide +kernel)

private def cert1 : List Step := [(1429,6,[2,2,3,7,17]),(1451,2,[2,5,5,29]),(1453,2,[2,2,3,11,11]),(1459,3,[2,3,3,3,3,3,3]),(1481,3,[2,2,2,5,37]),(1531,2,[2,3,3,5,17]),(1549,2,[2,2,3,3,43]),(1567,3,[2,3,3,3,29]),(1609,7,[2,2,2,3,67]),(1621,2,[2,2,3,3,3,3,5]),(1627,3,[2,3,271]),(1637,2,[2,2,409]),(1657,11,[2,2,2,3,3,23]),(1669,2,[2,2,3,139]),(1699,3,[2,3,283]),(1709,3,[2,2,7,61]),(1747,2,[2,3,3,97]),(1783,10,[2,3,3,3,3,11]),(1811,6,[2,5,181]),(1861,2,[2,2,3,5,31]),(1931,2,[2,5,193]),(1949,2,[2,2,487]),(1979,2,[2,23,43]),(1993,5,[2,2,2,3,83])]

private def primes1 : List ℕ := cert1.map Prod.fst ++ primes0

private theorem primes1_ok : ∀p∈primes1,p.Prime :=
  chain_sound cert1 primes0 primes0_ok (by decide +kernel)

private def cert2 : List Step := [(2003,5,[2,7,11,13]),(2063,5,[2,1031]),(2069,2,[2,2,11,47]),(2083,2,[2,3,347]),(2089,7,[2,2,2,3,3,29]),(2099,2,[2,1049]),(2141,2,[2,2,5,107]),(2153,3,[2,2,2,269]),(2161,23,[2,2,2,2,3,3,3,5]),(2179,7,[2,3,3,11,11]),(2203,5,[2,3,367]),(2243,2,[2,19,59]),(2309,2,[2,2,577]),(2339,2,[2,7,167]),(2347,3,[2,3,17,23]),(2371,2,[2,3,5,79]),(2389,2,[2,2,3,199]),(2393,3,[2,2,2,13,23]),(2417,3,[2,2,2,2,151]),(2437,2,[2,2,3,7,29]),(2441,6,[2,2,2,5,61]),(2459,2,[2,1229]),(2521,17,[2,2,2,3,3,5,7]),(2539,2,[2,3,3,3,47])]

private def primes2 : List ℕ := cert2.map Prod.fst ++ primes1

private theorem primes2_ok : ∀p∈primes2,p.Prime :=
  chain_sound cert2 primes1 primes1_ok (by decide +kernel)

private def cert3 : List Step := [(2543,5,[2,31,41]),(2549,2,[2,2,7,7,13]),(2609,3,[2,2,2,2,163]),(2617,5,[2,2,2,3,109]),(2621,2,[2,2,5,131]),(2659,2,[2,3,443]),(2677,2,[2,2,3,223]),(2687,5,[2,17,79]),(2729,3,[2,2,2,11,31]),(2753,3,[2,2,2,2,2,2,43]),(2833,5,[2,2,2,2,3,59]),(2851,2,[2,3,5,5,19]),(2857,11,[2,2,2,3,7,17]),(2887,5,[2,3,13,37]),(2897,3,[2,2,2,2,181]),(2927,5,[2,7,11,19]),(2939,2,[2,13,113]),(2963,2,[2,1481]),(2969,3,[2,2,2,7,53]),(2971,10,[2,3,3,3,5,11]),(3109,6,[2,2,3,7,37]),(3229,6,[2,2,3,269]),(3299,2,[2,17,97]),(3343,5,[2,3,557])]

private def primes3 : List ℕ := cert3.map Prod.fst ++ primes2

private theorem primes3_ok : ∀p∈primes3,p.Prime :=
  chain_sound cert3 primes2 primes2_ok (by decide +kernel)

private def cert4 : List Step := [(3449,3,[2,2,2,431]),(3457,7,[2,2,2,2,2,2,2,3,3,3]),(3539,2,[2,29,61]),(3541,7,[2,2,3,5,59]),(3739,7,[2,3,7,89]),(3761,3,[2,2,2,2,5,47]),(3889,11,[2,2,2,2,3,3,3,3,3]),(3919,3,[2,3,653]),(3989,2,[2,2,997]),(4003,2,[2,3,23,29]),(4007,5,[2,2003]),(4051,10,[2,3,3,3,3,5,5]),(4127,5,[2,2063]),(4139,2,[2,2069]),(4231,3,[2,3,3,5,47]),(4283,2,[2,2141]),(4289,3,[2,2,2,2,2,2,67]),(4493,2,[2,2,1123]),(4549,6,[2,2,3,379]),(4567,3,[2,3,761]),(4691,2,[2,5,7,67]),(4787,2,[2,2393]),(4789,2,[2,2,3,3,7,19]),(4801,7,[2,2,2,2,2,2,3,5,5])]

private def primes4 : List ℕ := cert4.map Prod.fst ++ primes3

private theorem primes4_ok : ∀p∈primes4,p.Prime :=
  chain_sound cert4 primes3 primes3_ok (by decide +kernel)

private def cert5 : List Step := [(4861,11,[2,2,3,3,3,3,3,5]),(4919,13,[2,2459]),(4987,2,[2,3,3,277]),(5059,2,[2,3,3,281]),(5087,5,[2,2543]),(5099,2,[2,2549]),(5147,2,[2,31,83]),(5381,3,[2,2,5,269]),(5419,3,[2,3,3,7,43]),(5431,3,[2,3,5,181]),(5471,7,[2,5,547]),(5557,2,[2,2,3,463]),(5569,13,[2,2,2,2,2,2,3,29]),(5573,2,[2,2,7,199]),(5737,5,[2,2,2,3,239]),(5813,2,[2,2,1453]),(5849,3,[2,2,2,17,43]),(5851,2,[2,3,3,5,5,13]),(5861,3,[2,2,5,293]),(5903,5,[2,13,227]),(6247,5,[2,3,3,347]),(6257,3,[2,2,2,2,17,23]),(6269,2,[2,2,1567]),(6299,2,[2,47,67])]

private def primes5 : List ℕ := cert5.map Prod.fst ++ primes4

private theorem primes5_ok : ∀p∈primes5,p.Prime :=
  chain_sound cert5 primes4 primes4_ok (by decide +kernel)

private def cert6 : List Step := [(6577,5,[2,2,2,2,3,137]),(6679,7,[2,3,3,7,53]),(6781,2,[2,2,3,5,113]),(6871,3,[2,3,5,229]),(6899,2,[2,3449]),(7079,7,[2,3539]),(7103,5,[2,53,67]),(7331,2,[2,5,733]),(7507,2,[2,3,3,3,139]),(7523,2,[2,3761]),(7549,2,[2,2,3,17,37]),(7589,2,[2,2,7,271]),(7649,3,[2,2,2,2,2,239]),(7691,2,[2,5,769]),(7699,3,[2,3,1283]),(7853,2,[2,2,13,151]),(7951,6,[2,3,5,5,53]),(8287,3,[2,3,1381]),(8363,2,[2,37,113]),(8369,3,[2,2,2,2,523]),(8863,3,[2,3,7,211]),(8941,6,[2,2,3,5,149]),(8969,3,[2,2,2,19,59]),(9043,3,[2,3,11,137])]

private def primes6 : List ℕ := cert6.map Prod.fst ++ primes5

private theorem primes6_ok : ∀p∈primes6,p.Prime :=
  chain_sound cert6 primes5 primes5_ok (by decide +kernel)

private def cert7 : List Step := [(9281,3,[2,2,2,2,2,2,5,29]),(9349,2,[2,2,3,19,41]),(9613,2,[2,2,3,3,3,89]),(9677,2,[2,2,41,59]),(9689,3,[2,2,2,7,173]),(9749,2,[2,2,2437]),(10009,11,[2,2,2,3,3,139]),(10709,2,[2,2,2677]),(10867,2,[2,3,1811]),(11261,2,[2,2,5,563]),(11497,7,[2,2,2,3,479]),(11549,2,[2,2,2887]),(11699,2,[2,5849]),(11717,2,[2,2,29,101]),(11969,3,[2,2,2,2,2,2,11,17]),(12011,2,[2,5,1201]),(12157,2,[2,2,3,1013]),(12451,3,[2,3,5,5,83]),(12539,2,[2,6269]),(12967,3,[2,3,2161]),(13109,2,[2,2,29,113]),(13259,6,[2,7,947]),(13477,2,[2,2,3,1123]),(13649,3,[2,2,2,2,853])]

private def primes7 : List ℕ := cert7.map Prod.fst ++ primes6

private theorem primes7_ok : ∀p∈primes7,p.Prime :=
  chain_sound cert7 primes6 primes6_ok (by decide +kernel)

private def cert8 : List Step := [(13859,2,[2,13,13,41]),(14207,5,[2,7103]),(14449,22,[2,2,2,2,3,7,43]),(14489,3,[2,2,2,1811]),(14503,3,[2,3,2417]),(14629,2,[2,2,3,23,53]),(15299,2,[2,7649]),(15731,2,[2,5,11,11,13]),(16301,2,[2,2,5,5,163]),(16421,2,[2,2,5,821]),(16829,2,[2,2,7,601]),(17099,2,[2,83,103]),(17117,3,[2,2,11,389]),(17203,2,[2,3,47,61]),(17939,2,[2,8969]),(18353,3,[2,2,2,2,31,37]),(18919,3,[2,3,3,1051]),(19379,2,[2,9689]),(19889,3,[2,2,2,2,11,113]),(19949,2,[2,2,4987]),(20029,2,[2,2,3,1669]),(20071,3,[2,3,3,5,223]),(20747,5,[2,11,23,41]),(20857,10,[2,2,2,3,11,79])]

private def primes8 : List ℕ := cert8.map Prod.fst ++ primes7

private theorem primes8_ok : ∀p∈primes8,p.Prime :=
  chain_sound cert8 primes7 primes7_ok (by decide +kernel)

private def cert9 : List Step := [(20899,2,[2,3,3,3,3,3,43]),(20929,7,[2,2,2,2,2,2,3,109]),(21317,2,[2,2,73,73]),(21419,2,[2,10709]),(21841,11,[2,2,2,2,3,5,7,13]),(22229,2,[2,2,5557]),(22769,3,[2,2,2,2,1423]),(23041,11,[2,2,2,2,2,2,2,2,2,3,3,5]),(23099,2,[2,11549]),(23459,2,[2,37,317]),(23561,3,[2,2,2,5,19,31]),(24763,2,[2,3,4127]),(26513,3,[2,2,2,2,1657]),(27299,2,[2,13649]),(27431,17,[2,5,13,211]),(27481,7,[2,2,2,3,5,229]),(28669,6,[2,2,3,2389]),(28979,2,[2,14489]),(30029,2,[2,2,7507]),(30497,3,[2,2,2,2,2,953]),(31121,3,[2,2,2,2,5,389]),(32299,12,[2,3,7,769]),(32603,2,[2,16301]),(32843,2,[2,16421])]

private def primes9 : List ℕ := cert9.map Prod.fst ++ primes8

private theorem primes9_ok : ∀p∈primes9,p.Prime :=
  chain_sound cert9 primes8 primes8_ok (by decide +kernel)

private def cert10 : List Step := [(33149,2,[2,2,8287]),(34033,7,[2,2,2,2,3,709]),(34649,3,[2,2,2,61,71]),(34883,2,[2,107,163]),(35051,2,[2,5,5,701]),(35419,2,[2,3,5903]),(37049,6,[2,2,2,11,421]),(37619,2,[2,7,2687]),(39779,2,[2,19889]),(39847,5,[2,3,29,229]),(40697,3,[2,2,2,5087]),(40949,2,[2,2,29,353]),(41809,21,[2,2,2,2,3,13,67]),(42697,5,[2,2,2,3,3,593]),(42899,2,[2,89,241]),(43889,3,[2,2,2,2,13,211]),(43987,2,[2,3,7331]),(44089,13,[2,2,2,3,11,167]),(45989,2,[2,2,11497]),(46633,5,[2,2,2,3,29,67]),(46889,3,[2,2,2,5861]),(47123,2,[2,23561]),(48299,2,[2,19,31,41]),(48449,3,[2,2,2,2,2,2,757])]

private def primes10 : List ℕ := cert10.map Prod.fst ++ primes9

private theorem primes10_ok : ∀p∈primes10,p.Prime :=
  chain_sound cert10 primes9 primes9_ok (by decide +kernel)

private def cert11 : List Step := [(48619,2,[2,3,3,37,73]),(48821,2,[2,2,5,2441]),(49741,2,[2,2,3,5,829]),(50387,2,[2,7,59,61]),(51869,2,[2,2,12967]),(52163,2,[2,11,2371]),(52667,2,[2,17,1549]),(53129,3,[2,2,2,29,229]),(53549,2,[2,2,11,1217]),(53819,2,[2,71,379]),(55061,2,[2,2,5,2753]),(55691,2,[2,5,5569]),(56099,2,[2,7,4007]),(56809,17,[2,2,2,3,3,3,263]),(57781,6,[2,2,3,3,3,5,107]),(58573,2,[2,2,3,3,1627]),(60217,5,[2,2,2,3,13,193]),(60497,3,[2,2,2,2,19,199]),(60623,5,[2,17,1783]),(61261,2,[2,2,3,5,1021]),(64303,6,[2,3,7,1531]),(65449,11,[2,2,2,3,3,3,3,101]),(67829,2,[2,2,31,547]),(68171,2,[2,5,17,401])]

private def primes11 : List ℕ := cert11.map Prod.fst ++ primes10

private theorem primes11_ok : ∀p∈primes11,p.Prime :=
  chain_sound cert11 primes10 primes10_ok (by decide +kernel)

private def cert12 : List Step := [(70379,6,[2,7,11,457]),(71059,7,[2,3,13,911]),(71161,11,[2,2,2,3,5,593]),(73547,2,[2,11,3343]),(74099,2,[2,37049]),(75347,2,[2,101,373]),(77417,3,[2,2,2,9677]),(78487,3,[2,3,103,127]),(78539,2,[2,107,367]),(81509,2,[2,2,7,41,71]),(81899,2,[2,40949]),(83869,6,[2,2,3,29,241]),(90089,3,[2,2,2,11261]),(91493,2,[2,2,89,257]),(92377,7,[2,2,2,3,3,1283]),(94049,3,[2,2,2,2,2,2939]),(98669,2,[2,2,17,1451]),(102101,2,[2,2,5,5,1021]),(104327,5,[2,52163]),(107099,2,[2,53549]),(111149,2,[2,2,37,751]),(111919,3,[2,3,23,811]),(114113,3,[2,2,2,2,2,2,1783]),(117571,3,[2,3,5,3919])]

private def primes12 : List ℕ := cert12.map Prod.fst ++ primes11

private theorem primes12_ok : ∀p∈primes12,p.Prime :=
  chain_sound cert12 primes11 primes11_ok (by decide +kernel)

private def cert13 : List Step := [(117809,3,[2,2,2,2,37,199]),(119699,2,[2,97,617]),(120427,2,[2,3,20071]),(124981,2,[2,2,3,5,2083]),(136849,7,[2,2,2,2,3,2851]),(144899,2,[2,13,5573]),(145349,10,[2,2,7,29,179]),(145679,7,[2,13,13,431]),(146299,2,[2,3,37,659]),(148579,2,[2,3,24763]),(151163,2,[2,11,6871]),(154699,3,[2,3,19,23,59]),(155609,6,[2,2,2,53,367]),(157649,3,[2,2,2,2,59,167]),(159389,2,[2,2,39847]),(163019,2,[2,81509]),(164449,7,[2,2,2,2,2,3,3,571]),(164587,2,[2,3,27431]),(167261,2,[2,2,5,8363]),(174763,17,[2,3,3,7,19,73]),(175949,2,[2,2,43987]),(176357,2,[2,2,44089]),(177011,2,[2,5,31,571]),(180179,2,[2,90089])]

private def primes13 : List ℕ := cert13.map Prod.fst ++ primes12

private theorem primes13_ok : ∀p∈primes13,p.Prime :=
  chain_sound cert13 primes12 primes12_ok (by decide +kernel)

private def cert14 : List Step := [(188369,3,[2,2,2,2,61,193]),(193153,5,[2,2,2,2,2,2,2,3,503]),(197339,2,[2,98669]),(198899,6,[2,7,14207]),(201893,2,[2,2,17,2969]),(208511,7,[2,5,29,719]),(209299,2,[2,3,34883]),(226099,2,[2,3,3,3,53,79]),(227699,2,[2,17,37,181]),(232049,3,[2,2,2,2,14503]),(234341,2,[2,2,5,11717]),(240349,10,[2,2,3,20029]),(240869,2,[2,2,60217]),(244529,6,[2,2,2,2,17,29,31]),(246329,3,[2,2,2,41,751]),(251939,2,[2,103,1223]),(275309,2,[2,2,11,6257]),(278459,2,[2,29,4801]),(286973,2,[2,2,7,37,277]),(298451,2,[2,5,5,47,127]),(300299,2,[2,53,2833]),(304979,6,[2,31,4919]),(313949,2,[2,2,78487]),(330019,7,[2,3,13,4231])]

private def primes14 : List ℕ := cert14.map Prod.fst ++ primes13

private theorem primes14_ok : ∀p∈primes14,p.Prime :=
  chain_sound cert14 primes13 primes13_ok (by decide +kernel)

private def cert15 : List Step := [(335477,2,[2,2,83869]),(340339,2,[2,3,131,433]),(340859,2,[2,7,97,251]),(342341,2,[2,2,5,17117]),(387089,3,[2,2,2,2,13,1861]),(392699,2,[2,41,4789]),(393299,2,[2,29,6781]),(403787,2,[2,201893]),(414413,2,[2,2,313,331]),(426971,2,[2,5,42697]),(438899,2,[2,31,7079]),(442469,3,[2,2,13,67,127]),(447677,2,[2,2,111919]),(448879,6,[2,3,79,947]),(455291,2,[2,5,11,4139]),(457469,2,[2,2,11,37,281]),(458849,3,[2,2,2,2,2,13,1103]),(486041,6,[2,2,2,5,29,419]),(490313,3,[2,2,2,167,367]),(492659,2,[2,246329]),(511289,3,[2,2,2,79,809]),(518699,2,[2,223,1163]),(531299,2,[2,211,1259]),(532949,2,[2,2,13,37,277])]

private def primes15 : List ℕ := cert15.map Prod.fst ++ primes14

private theorem primes15_ok : ∀p∈primes15,p.Prime :=
  chain_sound cert15 primes14 primes14_ok (by decide +kernel)

private def cert16 : List Step := [(570569,3,[2,2,2,73,977]),(585853,2,[2,2,3,48821]),(589049,3,[2,2,2,29,2539]),(592019,2,[2,7,7,7,863]),(612611,6,[2,5,61261]),(640457,3,[2,2,2,223,359]),(645149,2,[2,2,7,23041]),(658349,2,[2,2,164587]),(668609,3,[2,2,2,2,2,2,31,337]),(678299,2,[2,229,1481]),(684683,2,[2,342341]),(690689,3,[2,2,2,2,2,2,2,2,2,19,71]),(696149,2,[2,2,79,2203]),(746129,3,[2,2,2,2,46633]),(749891,6,[2,5,31,41,59]),(778049,3,[2,2,2,2,2,2,12157]),(821099,2,[2,571,719]),(850849,7,[2,2,2,2,2,3,8863]),(852149,2,[2,2,11,107,181]),(865259,2,[2,89,4861]),(874873,5,[2,2,2,3,3,29,419]),(910583,5,[2,455291]),(911327,5,[2,13,35051]),(936053,2,[2,2,13,47,383])]

private def primes16 : List ℕ := cert16.map Prod.fst ++ primes15

private theorem primes16_ok : ∀p∈primes16,p.Prime :=
  chain_sound cert16 primes15 primes15_ok (by decide +kernel)

private def cert17 : List Step := [(1006433,5,[2,2,2,2,2,7,4493]),(1017449,3,[2,2,2,89,1429]),(1021019,2,[2,61,8369]),(1040059,3,[2,3,3,57781]),(1058147,2,[2,317,1669]),(1065899,2,[2,532949]),(1083851,2,[2,5,5,53,409]),(1114349,2,[2,2,61,4567]),(1141139,2,[2,570569]),(1158923,2,[2,149,3889]),(1249819,2,[2,3,67,3109]),(1290299,2,[2,645149]),(1316699,2,[2,658349]),(1454953,10,[2,2,2,3,60623]),(1470941,2,[2,2,5,73547]),(1524899,2,[2,101,7549]),(1532231,7,[2,5,7,7,53,59]),(1565563,2,[2,3,19,31,443]),(1593899,2,[2,29,27481]),(1662803,2,[2,29,28669]),(1682449,7,[2,2,2,2,3,35051]),(1704299,2,[2,852149]),(1763579,2,[2,839,1051]),(1874729,3,[2,2,2,234341])]

private def primes17 : List ℕ := cert17.map Prod.fst ++ primes16

private theorem primes17_ok : ∀p∈primes17,p.Prime :=
  chain_sound cert17 primes16 primes16_ok (by decide +kernel)

private def cert18 : List Step := [(1883699,2,[2,19,19,2609]),(1901899,2,[2,3,3,157,673]),(1931539,2,[2,3,7,45989]),(1939937,3,[2,2,2,2,2,60623]),(2096737,5,[2,2,2,2,2,3,21841]),(2309449,22,[2,2,2,3,41,2347]),(2852849,3,[2,2,2,2,37,61,79]),(3010699,2,[2,3,3,167261]),(3033169,7,[2,2,2,2,3,29,2179]),(3063059,2,[2,1109,1381]),(3423419,2,[2,41,83,503]),(3870899,2,[2,73,26513]),(4022107,3,[2,3,11,149,409]),(4476779,2,[2,37,60497]),(4696691,2,[2,5,191,2459]),(5624189,2,[2,2,257,5471]),(5705699,2,[2,2852849]),(5720329,7,[2,2,2,3,3,3,71,373]),(5819813,2,[2,2,1454953]),(5850337,5,[2,2,2,2,2,3,149,409]),(6928349,2,[2,2,7,349,709]),(7030237,5,[2,2,3,585853]),(7045037,2,[2,2,307,5737]),(7158059,2,[2,659,5431])]

private def primes18 : List ℕ := cert18.map Prod.fst ++ primes17

private theorem primes18_ok : ∀p∈primes18,p.Prime :=
  chain_sound cert18 primes17 primes17_ok (by decide +kernel)

private def cert19 : List Step := [(7274767,5,[2,3,29,41809]),(7461299,2,[2,13,286973]),(8386949,2,[2,2,2096737]),(8558549,2,[2,2,17,43,2927]),(8748739,3,[2,3,3,486041]),(9032099,2,[2,31,145679]),(10064339,2,[2,19,59,67,67]),(10296593,3,[2,2,2,2,397,1621]),(10674299,2,[2,83,64303]),(11741729,3,[2,2,2,2,2,37,47,211]),(11930099,2,[2,41,73,1993]),(12257849,3,[2,2,2,1532231]),(12748163,2,[2,7,910583]),(13520779,3,[2,3,293,7691]),(16011449,3,[2,2,2,727,2753]),(16166149,6,[2,2,3,23,58573]),(16773899,2,[2,8386949]),(17160989,2,[2,2,13,330019]),(19399379,2,[2,53,197,929]),(20281169,3,[2,2,2,2,67,18919]),(20785049,3,[2,2,2,389,6679]),(21871849,7,[2,2,2,3,911327]),(23401349,2,[2,2,5850337]),(23483459,2,[2,11741729])]

private def primes19 : List ℕ := cert19.map Prod.fst ++ primes18

private theorem primes19_ok : ∀p∈primes19,p.Prime :=
  chain_sound cert19 primes18 primes18_ok (by decide +kernel)

private def cert20 : List Step := [(24337403,2,[2,1361,8941]),(28120949,2,[2,2,7030237]),(29099069,2,[2,2,7274767]),(30284099,2,[2,13,541,2153]),(33801949,6,[2,2,3,3,3,3,104327]),(40562339,2,[2,20281169]),(41829913,5,[2,2,2,3,3,3,31,6247]),(43459649,3,[2,2,2,2,2,2,673,1009]),(46802699,2,[2,23401349]),(63740819,2,[2,71,448879]),(70450379,2,[2,199,177011]),(74364289,7,[2,2,2,2,2,2,2,3,31,6247]),(121687019,2,[2,79,79,9749]),(159352049,3,[2,2,2,2,739,13477]),(191222459,2,[2,7,1097,12451]),(202811699,2,[2,421,240869]),(257414849,3,[2,2,2,2,2,2,4022107]),(290990699,2,[2,29,631,7951]),(514829699,2,[2,257414849]),(608435099,2,[2,1459,208511]),(669278609,3,[2,2,2,2,41829913]),(956112299,2,[2,431,881,1259]),(2230928699,2,[2,2521,442469]),(7484047069,10,[2,2,3,47,283,46889])]

private def primes20 : List ℕ := cert20.map Prod.fst ++ primes19

private theorem primes20_ok : ∀p∈primes20,p.Prime :=
  chain_sound cert20 primes19 primes19_ok (by decide +kernel)

def primes : List ℕ := primes20

theorem prime_known : ∀p∈primes,p.Prime := primes20_ok

private def pack0 : List Packet := [((3,1,2),[2]),((5,1,4),[2,2]),((3,2,2),[2]),((11,1,10),[2,5]),((13,1,12),[2,2,3]),((17,1,8),[2,2,2]),((19,1,18),[2,3,3]),((5,2,4),[2,2]),((3,3,2),[2]),((29,1,28),[2,2,7]),((37,1,36),[2,2,3,3]),((41,1,20),[2,2,5]),((43,1,14),[2,7]),((7,2,3),[3]),((59,1,58),[2,29]),((67,1,66),[2,3,11]),((83,1,82),[2,41]),((89,1,11),[11]),((101,1,100),[2,2,5,5]),((109,1,36),[2,2,3,3]),((113,1,28),[2,2,7]),((5,3,4),[2,2]),((131,1,130),[2,5,13]),((137,1,68),[2,2,17])]

private theorem pack0_ok : pack0.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack1 : List Packet := [((139,1,138),[2,3,23]),((149,1,148),[2,2,37]),((13,2,12),[2,2,3]),((179,1,178),[2,89]),((181,1,180),[2,2,3,3,5]),((197,1,196),[2,2,7,7]),((227,1,226),[2,113]),((229,1,76),[2,2,19]),((233,1,29),[29]),((251,1,50),[2,5,5]),((307,1,102),[2,3,17]),((349,1,348),[2,2,3,29]),((373,1,372),[2,2,3,31]),((379,1,378),[2,3,3,3,7]),((389,1,388),[2,2,97]),((419,1,418),[2,11,19]),((449,1,224),[2,2,2,2,2,7]),((461,1,460),[2,2,5,23]),((467,1,466),[2,233]),((509,1,508),[2,2,127]),((569,1,284),[2,2,71]),((571,1,114),[2,3,19]),((643,1,214),[2,107]),((659,1,658),[2,7,47])]

private theorem pack1_ok : pack1.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack2 : List Packet := [((683,1,22),[2,11]),((769,1,384),[2,2,2,2,2,2,2,3]),((797,1,796),[2,2,199]),((827,1,826),[2,7,59]),((857,1,428),[2,2,107]),((883,1,882),[2,3,3,7,7]),((1019,1,1018),[2,509]),((1049,1,262),[2,131]),((1091,1,1090),[2,5,109]),((1259,1,1258),[2,17,37]),((1291,1,1290),[2,3,5,43]),((1427,1,1426),[2,23,31]),((1429,1,84),[2,2,3,7]),((1481,1,370),[2,5,37]),((1609,1,201),[3,67]),((1637,1,1636),[2,2,409]),((1699,1,566),[2,283]),((1709,1,244),[2,2,61]),((1747,1,1746),[2,3,3,97]),((1931,1,1930),[2,5,193]),((1949,1,1948),[2,2,487]),((1979,1,1978),[2,23,43]),((2069,1,2068),[2,2,11,47]),((2089,1,29),[29])]

private theorem pack2_ok : pack2.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack3 : List Packet := [((2099,1,2098),[2,1049]),((2141,1,2140),[2,2,5,107]),((47,2,23),[23]),((2243,1,2242),[2,19,59]),((2309,1,2308),[2,2,577]),((2339,1,2338),[2,7,167]),((2393,1,598),[2,13,23]),((2549,1,2548),[2,2,7,7,13]),((2617,1,1308),[2,2,3,109]),((2621,1,2620),[2,2,5,131]),((2659,1,2658),[2,3,443]),((2729,1,1364),[2,2,11,31]),((2897,1,1448),[2,2,2,181]),((2963,1,2962),[2,1481]),((3229,1,1076),[2,2,269]),((3299,1,3298),[2,17,97]),((3449,1,431),[431]),((3457,1,576),[2,2,2,2,2,2,3,3]),((3541,1,236),[2,2,59]),((3739,1,534),[2,3,89]),((3761,1,188),[2,2,47]),((3989,1,3988),[2,2,997]),((4003,1,4002),[2,3,23,29]),((4139,1,4138),[2,2069])]

private theorem pack3_ok : pack3.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack4 : List Packet := [((4283,1,4282),[2,2141]),((4289,1,1072),[2,2,2,2,67]),((4549,1,1516),[2,2,379]),((4691,1,4690),[2,5,7,67]),((4787,1,4786),[2,2393]),((4861,1,972),[2,2,3,3,3,3,3]),((5059,1,5058),[2,3,3,281]),((5099,1,5098),[2,2549]),((5147,1,5146),[2,31,83]),((5381,1,1076),[2,2,269]),((5813,1,5812),[2,2,1453]),((5849,1,2924),[2,2,17,43]),((5851,1,5850),[2,3,3,5,5,13]),((6269,1,6268),[2,2,1567]),((6299,1,6298),[2,47,67]),((6577,1,3288),[2,2,2,3,137]),((6899,1,6898),[2,3449]),((7523,1,7522),[2,3761]),((7589,1,7588),[2,2,7,271]),((7649,1,3824),[2,2,2,2,239]),((7699,1,2566),[2,1283]),((7853,1,7852),[2,2,13,151]),((8969,1,1121),[19,59]),((9043,1,3014),[2,11,137])]

private theorem pack4_ok : pack4.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack5 : List Packet := [((9281,1,1160),[2,2,2,5,29]),((9349,1,9348),[2,2,3,19,41]),((9613,1,9612),[2,2,3,3,3,89]),((9689,1,4844),[2,2,7,173]),((10009,1,1668),[2,2,3,139]),((10709,1,10708),[2,2,2677]),((10867,1,10866),[2,3,1811]),((11549,1,11548),[2,2,2887]),((11699,1,11698),[2,5849]),((11969,1,2992),[2,2,2,2,11,17]),((12011,1,12010),[2,5,1201]),((12539,1,12538),[2,6269]),((13109,1,13108),[2,2,29,113]),((13259,1,1894),[2,947]),((13649,1,6824),[2,2,2,853]),((13859,1,13858),[2,13,13,41]),((14489,1,7244),[2,2,1811]),((14629,1,14628),[2,2,3,23,53]),((15299,1,15298),[2,7649]),((15731,1,15730),[2,5,11,11,13]),((16301,1,16300),[2,2,5,5,163]),((16421,1,16420),[2,2,5,821]),((16829,1,16828),[2,2,7,601]),((17099,1,17098),[2,83,103])]

private theorem pack5_ok : pack5.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack6 : List Packet := [((17203,1,17202),[2,3,47,61]),((17939,1,17938),[2,8969]),((18353,1,4588),[2,2,31,37]),((19379,1,19378),[2,9689]),((19889,1,9944),[2,2,2,11,113]),((19949,1,19948),[2,2,4987]),((20747,1,902),[2,11,41]),((20899,1,20898),[2,3,3,3,3,3,43]),((20929,1,10464),[2,2,2,2,2,3,109]),((21317,1,21316),[2,2,73,73]),((21419,1,21418),[2,10709]),((22229,1,22228),[2,2,5557]),((22769,1,11384),[2,2,2,1423]),((23099,1,23098),[2,11549]),((23459,1,23458),[2,37,317]),((23561,1,5890),[2,5,19,31]),((27299,1,27298),[2,13649]),((28979,1,28978),[2,14489]),((30029,1,30028),[2,2,7507]),((30497,1,15248),[2,2,2,2,953]),((31121,1,15560),[2,2,2,5,389]),((32299,1,10766),[2,7,769]),((32603,1,32602),[2,16301]),((32843,1,32842),[2,16421])]

private theorem pack6_ok : pack6.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack7 : List Packet := [((33149,1,33148),[2,2,8287]),((34033,1,17016),[2,2,2,3,709]),((34649,1,17324),[2,2,61,71]),((35419,1,35418),[2,3,5903]),((37049,1,9262),[2,11,421]),((37619,1,37618),[2,7,2687]),((39779,1,39778),[2,19889]),((40697,1,5087),[5087]),((40949,1,40948),[2,2,29,353]),((42899,1,42898),[2,89,241]),((43889,1,2743),[13,211]),((47123,1,47122),[2,23561]),((48299,1,48298),[2,19,31,41]),((48449,1,24224),[2,2,2,2,2,757]),((48619,1,48618),[2,3,3,37,73]),((49741,1,49740),[2,2,3,5,829]),((50387,1,50386),[2,7,59,61]),((51869,1,51868),[2,2,12967]),((52667,1,52666),[2,17,1549]),((53129,1,6641),[29,229]),((53549,1,53548),[2,2,11,1217]),((53819,1,53818),[2,71,379]),((55061,1,55060),[2,2,5,2753]),((55691,1,55690),[2,5,5569])]

private theorem pack7_ok : pack7.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack8 : List Packet := [((56099,1,56098),[2,7,4007]),((56809,1,28404),[2,2,3,3,3,263]),((65449,1,16362),[2,3,3,3,3,101]),((67829,1,67828),[2,2,31,547]),((68171,1,68170),[2,5,17,401]),((70379,1,10054),[2,11,457]),((71059,1,23686),[2,13,911]),((71161,1,17790),[2,3,5,593]),((74099,1,74098),[2,37049]),((75347,1,75346),[2,101,373]),((77417,1,19354),[2,9677]),((78539,1,78538),[2,107,367]),((81509,1,81508),[2,2,7,41,71]),((81899,1,81898),[2,40949]),((90089,1,45044),[2,2,11261]),((91493,1,91492),[2,2,89,257]),((92377,1,11547),[3,3,1283]),((94049,1,5878),[2,2939]),((98669,1,98668),[2,2,17,1451]),((102101,1,102100),[2,2,5,5,1021]),((107099,1,107098),[2,53549]),((111149,1,111148),[2,2,37,751]),((114113,1,57056),[2,2,2,2,2,1783]),((117571,1,39190),[2,5,3919])]

private theorem pack8_ok : pack8.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack9 : List Packet := [((117809,1,58904),[2,2,2,37,199]),((119699,1,119698),[2,97,617]),((120427,1,120426),[2,3,20071]),((124981,1,124980),[2,2,3,5,2083]),((136849,1,68424),[2,2,2,3,2851]),((144899,1,144898),[2,13,5573]),((145349,1,20764),[2,2,29,179]),((146299,1,146298),[2,3,37,659]),((148579,1,148578),[2,3,24763]),((151163,1,151162),[2,11,6871]),((154699,1,51566),[2,19,23,59]),((155609,1,77804),[2,2,53,367]),((159389,1,159388),[2,2,39847]),((163019,1,163018),[2,81509]),((164449,1,9136),[2,2,2,2,571]),((175949,1,175948),[2,2,43987]),((176357,1,176356),[2,2,44089]),((180179,1,180178),[2,90089]),((188369,1,47092),[2,2,61,193]),((193153,1,32192),[2,2,2,2,2,2,503]),((197339,1,197338),[2,98669]),((198899,1,28414),[2,14207]),((201893,1,201892),[2,2,17,2969]),((209299,1,209298),[2,3,34883])]

private theorem pack9_ok : pack9.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack10 : List Packet := [((226099,1,226098),[2,3,3,3,53,79]),((227699,1,227698),[2,17,37,181]),((232049,1,116024),[2,2,2,14503]),((240349,1,80116),[2,2,20029]),((244529,1,986),[2,17,29]),((246329,1,123164),[2,2,41,751]),((251939,1,251938),[2,103,1223]),((275309,1,275308),[2,2,11,6257]),((278459,1,278458),[2,29,4801]),((298451,1,298450),[2,5,5,47,127]),((300299,1,300298),[2,53,2833]),((304979,1,9838),[2,4919]),((313949,1,313948),[2,2,78487]),((335477,1,335476),[2,2,83869]),((340339,1,340338),[2,3,131,433]),((340859,1,340858),[2,7,97,251]),((342341,1,342340),[2,2,5,17117]),((387089,1,48386),[2,13,1861]),((392699,1,392698),[2,41,4789]),((393299,1,393298),[2,29,6781]),((403787,1,403786),[2,201893]),((414413,1,414412),[2,2,313,331]),((426971,1,426970),[2,5,42697]),((438899,1,438898),[2,31,7079])]

private theorem pack10_ok : pack10.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack11 : List Packet := [((447677,1,447676),[2,2,111919]),((457469,1,457468),[2,2,11,37,281]),((458849,1,229424),[2,2,2,2,13,1103]),((490313,1,245156),[2,2,167,367]),((492659,1,492658),[2,246329]),((511289,1,63911),[79,809]),((518699,1,518698),[2,223,1163]),((531299,1,531298),[2,211,1259]),((532949,1,532948),[2,2,13,37,277]),((570569,1,285284),[2,2,73,977]),((589049,1,73631),[29,2539]),((592019,1,592018),[2,7,7,7,863]),((612611,1,122522),[2,61261]),((640457,1,320228),[2,2,223,359]),((645149,1,645148),[2,2,7,23041]),((658349,1,658348),[2,2,164587]),((668609,1,334304),[2,2,2,2,2,31,337]),((678299,1,678298),[2,229,1481]),((684683,1,684682),[2,342341]),((690689,1,21584),[2,2,2,2,19,71]),((696149,1,696148),[2,2,79,2203]),((746129,1,93266),[2,46633]),((749891,1,149978),[2,31,41,59]),((778049,1,97256),[2,2,2,12157])]

private theorem pack11_ok : pack11.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack12 : List Packet := [((821099,1,821098),[2,571,719]),((850849,1,53178),[2,3,8863]),((852149,1,852148),[2,2,11,107,181]),((865259,1,865258),[2,89,4861]),((874873,1,218718),[2,3,3,29,419]),((936053,1,936052),[2,2,13,47,383]),((1006433,1,503216),[2,2,2,2,7,4493]),((1017449,1,254362),[2,89,1429]),((1021019,1,1021018),[2,61,8369]),((1040059,1,115562),[2,57781]),((1058147,1,1058146),[2,317,1669]),((1065899,1,1065898),[2,532949]),((1083851,1,1083850),[2,5,5,53,409]),((1114349,1,1114348),[2,2,61,4567]),((1141139,1,1141138),[2,570569]),((1158923,1,1158922),[2,149,3889]),((1249819,1,1249818),[2,3,67,3109]),((1290299,1,1290298),[2,645149]),((1316699,1,1316698),[2,658349]),((1470941,1,1470940),[2,2,5,73547]),((1524899,1,1524898),[2,101,7549]),((1565563,1,1565562),[2,3,19,31,443]),((1593899,1,1593898),[2,29,27481]),((1662803,1,1662802),[2,29,28669])]

private theorem pack12_ok : pack12.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack13 : List Packet := [((1682449,1,105153),[3,35051]),((1704299,1,1704298),[2,852149]),((1763579,1,1763578),[2,839,1051]),((1874729,1,468682),[2,234341]),((1883699,1,1883698),[2,19,19,2609]),((1901899,1,1901898),[2,3,3,157,673]),((1931539,1,1931538),[2,3,7,45989]),((1939937,1,484984),[2,2,2,60623]),((2309449,1,1154724),[2,2,3,41,2347]),((2852849,1,713212),[2,2,37,61,79]),((3010699,1,3010698),[2,3,3,167261]),((3063059,1,3063058),[2,1109,1381]),((3423419,1,3423418),[2,41,83,503]),((3870899,1,3870898),[2,73,26513]),((4476779,1,4476778),[2,37,60497]),((4696691,1,4696690),[2,5,191,2459]),((5624189,1,5624188),[2,2,257,5471]),((5705699,1,5705698),[2,2852849]),((5720329,1,1430082),[2,3,3,3,71,373]),((5819813,1,5819812),[2,2,1454953]),((6928349,1,6928348),[2,2,7,349,709]),((7045037,1,7045036),[2,2,307,5737]),((7158059,1,7158058),[2,659,5431]),((7461299,1,7461298),[2,13,286973])]

private theorem pack13_ok : pack13.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack14 : List Packet := [((8386949,1,8386948),[2,2,2096737]),((8558549,1,8558548),[2,2,17,43,2927]),((8748739,1,972082),[2,486041]),((9032099,1,9032098),[2,31,145679]),((10064339,1,10064338),[2,19,59,67,67]),((10296593,1,2574148),[2,2,397,1621]),((10674299,1,10674298),[2,83,64303]),((11741729,1,733858),[2,37,47,211]),((11930099,1,11930098),[2,41,73,1993]),((12257849,1,6128924),[2,2,1532231]),((12748163,1,12748162),[2,7,910583]),((13520779,1,4506926),[2,293,7691]),((16011449,1,4002862),[2,727,2753]),((16166149,1,5388716),[2,2,23,58573]),((16773899,1,16773898),[2,8386949]),((17160989,1,17160988),[2,2,13,330019]),((19399379,1,19399378),[2,53,197,929]),((20281169,1,10140584),[2,2,2,67,18919]),((20785049,1,5196262),[2,389,6679]),((21871849,1,3645308),[2,2,911327]),((23401349,1,23401348),[2,2,5850337]),((23483459,1,23483458),[2,11741729]),((24337403,1,24337402),[2,1361,8941]),((28120949,1,28120948),[2,2,7030237])]

private theorem pack14_ok : pack14.all (packetCheck primes witnesses)=true := by decide +kernel

private def pack15 : List Packet := [((29099069,1,29099068),[2,2,7274767]),((30284099,1,30284098),[2,13,541,2153]),((33801949,1,11267316),[2,2,3,3,3,104327]),((40562339,1,40562338),[2,20281169]),((43459649,1,21729824),[2,2,2,2,2,673,1009]),((46802699,1,46802698),[2,23401349]),((63740819,1,63740818),[2,71,448879]),((70450379,1,70450378),[2,199,177011]),((74364289,1,4647768),[2,2,2,3,31,6247]),((121687019,1,121687018),[2,79,79,9749]),((159352049,1,79676024),[2,2,2,739,13477]),((191222459,1,191222458),[2,7,1097,12451]),((202811699,1,202811698),[2,421,240869]),((257414849,1,128707424),[2,2,2,2,2,4022107]),((290990699,1,290990698),[2,29,631,7951]),((514829699,1,514829698),[2,257414849]),((608435099,1,608435098),[2,1459,208511]),((669278609,1,334639304),[2,2,2,41829913]),((956112299,1,956112298),[2,431,881,1259]),((2230928699,1,2230928698),[2,2521,442469])]

private theorem pack15_ok : pack15.all (packetCheck primes witnesses)=true := by decide +kernel

def packets : List Packet := ((((pack0 ++ pack1) ++ (pack2 ++ pack3)) ++ ((pack4 ++ pack5) ++ (pack6 ++ pack7))) ++ (((pack8 ++ pack9) ++ (pack10 ++ pack11)) ++ ((pack12 ++ pack13) ++ (pack14 ++ pack15))))

def rows : List Row := packets.map Prod.fst

theorem checks : packets.all (packetCheck primes witnesses)=true :=
  (all_join (all_join (all_join (all_join pack0_ok pack1_ok) (all_join pack2_ok pack3_ok)) (all_join (all_join pack4_ok pack5_ok) (all_join pack6_ok pack7_ok))) (all_join (all_join (all_join pack8_ok pack9_ok) (all_join pack10_ok pack11_ok)) (all_join (all_join pack12_ok pack13_ok) (all_join pack14_ok pack15_ok))))

private def tag0 : List Tag := [(46,9,0),(38,37,1),(874,9,0),(34,3,0),(782,11,0),(646,3,0),(14858,83,0),(26,5,2),(598,3,0),(494,17,0),(11362,3,0),(442,9,0),(10166,5,0),(8398,27,0),(193154,193153,1),(22,3,0),(506,5,0),(418,3,0),(9614,9613,1),(374,373,1),(8602,3,0),(7106,5,0),(163438,3,0),(286,3,0)]

private theorem tag0_ok : tag0.all (tagCheck primes rows)=true := by decide +kernel

private def tag1 : List Tag := [(6578,6577,1),(5434,3,0),(124982,124981,1),(4862,4861,1),(111826,9,0),(92378,92377,1),(2124694,9,0),(14,13,1),(322,3,0),(266,5,0),(6118,3,0),(238,3,0),(5474,13,0),(4522,3,0),(104006,5,0),(182,181,1),(4186,27,0),(3458,3457,1),(79534,9,0),(3094,3,0),(71162,71161,1),(58786,3,0),(1352078,257,0),(154,9,0)]

private theorem tag1_ok : tag1.all (tagCheck primes rows)=true := by decide +kernel

private def tag2 : List Tag := [(3542,3541,1),(2926,9,0),(67298,173,0),(2618,2617,1),(60214,3,0),(49742,49741,1),(1144066,3,0),(2002,3,0),(46046,5,0),(38038,3,0),(874874,874873,1),(34034,34033,1),(782782,3,0),(646646,5,0),(14872858,3,0),(10,3,2),(230,229,1),(190,27,0),(4370,17,0),(170,13,2),(3910,3,0),(3230,3229,1),(74290,3,0),(130,3,0)]

private theorem tag2_ok : tag2.all (tagCheck primes rows)=true := by decide +kernel

private def tag3 : List Tag := [(2990,49,0),(2470,3,0),(56810,56809,1),(2210,47,2),(50830,3,0),(41990,199,0),(965770,3,0),(110,109,1),(2530,9,0),(2090,2089,1),(48070,9,0),(1870,3,0),(43010,41,0),(35530,3,0),(817190,47,0),(1430,1429,1),(32890,3,0),(27170,101,0),(624910,3,0),(24310,9,0),(559130,43,0),(461890,27,0),(10623470,41,0),(70,3,0)]

private theorem tag3_ok : tag3.all (tagCheck primes rows)=true := by decide +kernel

private def tag4 : List Tag := [(1610,1609,1),(1330,3,0),(30590,169,0),(1190,29,0),(27370,9,0),(22610,23,0),(520030,9,0),(910,9,0),(20930,20929,1),(17290,9,0),(397670,547,0),(15470,31,0),(355810,3,0),(293930,41,0),(6760390,3,0),(770,769,1),(17710,3,0),(14630,14629,1),(336490,3,0),(13090,3,0),(301070,37,0),(248710,3,0),(5720330,5720329,1),(10010,10009,1)]

private theorem tag4_ok : tag4.all (tagCheck primes rows)=true := by decide +kernel

private def tag5 : List Tag := [(230230,27,0),(190190,43,0),(4374370,9,0),(170170,3,0),(3913910,479,0),(3233230,3,0),(74364290,74364289,1),(50,7,2),(1150,3,0),(950,13,0),(21850,3,0),(850,3,0),(19550,113,0),(16150,3,0),(371450,13,0),(650,11,0),(14950,9,0),(12350,53,0),(284050,9,0),(11050,3,0),(254150,7,0),(209950,3,0),(4828850,157,0),(550,9,0)]

private theorem tag5_ok : tag5.all (tagCheck primes rows)=true := by decide +kernel

private def tag6 : List Tag := [(12650,7,0),(10450,243,0),(240350,240349,1),(9350,9349,1),(215050,3,0),(177650,59,0),(4085950,3,0),(7150,3,0),(164450,164449,1),(135850,3,0),(3124550,17,0),(121550,197,0),(2795650,3,0),(2309450,2309449,1),(53117350,3,0),(350,349,1),(8050,3,0),(6650,61,0),(152950,3,0),(5950,9,0),(136850,136849,1),(113050,27,0),(2600150,241,0),(4550,4549,1)]

private theorem tag6_ok : tag6.all (tagCheck primes rows)=true := by decide +kernel

private def tag7 : List Tag := [(104650,3,0),(86450,11,0),(1988350,3,0),(77350,3,0),(1779050,181,0),(1469650,3,0),(33801950,33801949,1),(3850,3,0),(88550,73,0),(73150,3,0),(1682450,1682449,1),(65450,65449,1),(1505350,9,0),(1243550,29,0),(28601650,9,0),(50050,9,0),(1151150,59,0),(950950,9,0),(21871850,21871849,1),(850850,850849,1),(19569550,3,0),(16166150,16166149,1),(371821450,3,0),(6,5,1)]

private theorem tag7_ok : tag7.all (tagCheck primes rows)=true := by decide +kernel

private def tag8 : List Tag := [(138,137,1),(114,113,1),(2622,2621,1),(102,101,1),(2346,5,0),(1938,13,0),(44574,841,0),(78,7,0),(1794,11,0),(1482,1481,1),(34086,5,0),(1326,25,0),(30498,30497,1),(25194,7,0),(579462,149,0),(66,5,0),(1518,37,0),(1254,7,0),(28842,151,0),(1122,19,0),(25806,5,0),(21318,21317,1),(490314,490313,1),(858,857,1)]

private theorem tag8_ok : tag8.all (tagCheck primes rows)=true := by decide +kernel

private def tag9 : List Tag := [(19734,7,0),(16302,16301,1),(374946,5,0),(14586,5,0),(335478,335477,1),(277134,431,0),(6374082,7,0),(42,41,1),(966,5,0),(798,797,1),(18354,18353,1),(714,23,0),(16422,16421,1),(13566,5,0),(312018,509,0),(546,5,0),(12558,29,0),(10374,11,0),(238602,11,0),(9282,9281,1),(213486,5,0),(176358,176357,1),(4056234,43,0),(462,461,1)]

private theorem tag9_ok : tag9.all (tagCheck primes rows)=true := by decide +kernel

private def tag10 : List Tag := [(10626,625,0),(8778,67,0),(201894,201893,1),(7854,7853,1),(180642,29,0),(149226,25,0),(3432198,691,0),(6006,5,0),(138138,107,0),(114114,114113,1),(2624622,47,0),(102102,102101,1),(2348346,5,0),(1939938,1939937,1),(44618574,59,0),(30,29,1),(690,13,0),(570,569,1),(13110,13109,1),(510,509,1),(11730,37,0),(9690,9689,1),(222870,43,0),(390,389,1)]

private theorem tag10_ok : tag10.all (tagCheck primes rows)=true := by decide +kernel

private def tag11 : List Tag := [(8970,8969,1),(7410,31,0),(170430,7,0),(6630,7,0),(152490,31,0),(125970,103,0),(2897310,821,0),(330,7,0),(7590,7589,1),(6270,6269,1),(144210,13,0),(5610,71,0),(129030,19,0),(106590,7,0),(2451570,419,0),(4290,4289,1),(98670,98669,1),(81510,81509,1),(1874730,1874729,1),(72930,233,0),(1677390,7,0),(1385670,31,0),(31870410,71,0),(210,11,0)]

private theorem tag11_ok : tag11.all (tagCheck primes rows)=true := by decide +kernel

private def tag12 : List Tag := [(4830,11,0),(3990,3989,1),(91770,163,0),(3570,43,0),(82110,47,0),(67830,67829,1),(1560090,1019,0),(2730,2729,1),(62790,37,0),(51870,51869,1),(1193010,17,0),(46410,11,0),(1067430,11,0),(881790,839,0),(20281170,20281169,1),(2310,2309,1),(53130,53129,1),(43890,43889,1),(1009470,227,0),(39270,107,0),(903210,113,0),(746130,746129,1),(17160990,17160989,1),(30030,30029,1)]

private theorem tag12_ok : tag12.all (tagCheck primes rows)=true := by decide +kernel

private def tag13 : List Tag := [(690690,690689,1),(570570,570569,1),(13123110,29,0),(510510,61,0),(11741730,11741729,1),(9699690,53,0),(223092870,37,0),(150,149,1),(3450,3449,1),(2850,7,0),(65550,11,0),(2550,2549,1),(58650,223,0),(48450,48449,1),(1114350,1114349,1),(1950,1949,1),(44850,7,0),(37050,37049,1),(852150,852149,1),(33150,33149,1),(762450,101,0),(629850,11,0),(14486550,7,0),(1650,17,0)]

private theorem tag13_ok : tag13.all (tagCheck primes rows)=true := by decide +kernel

private def tag14 : List Tag := [(37950,137,0),(31350,23,0),(721050,7,0),(28050,7,0),(645150,645149,1),(532950,532949,1),(12257850,12257849,1),(21450,89,0),(493350,307,0),(407550,151,0),(9373650,1657,0),(364650,353,0),(8386950,8386949,1),(6928350,6928349,1),(159352050,159352049,1),(1050,1049,1),(24150,19,0),(19950,19949,1),(458850,458849,1),(17850,13,0),(410550,571,0),(339150,229,0),(7800450,29,0),(13650,13649,1)]

private theorem tag14_ok : tag14.all (tagCheck primes rows)=true := by decide +kernel

private def tag15 : List Tag := [(313950,313949,1),(259350,223,0),(5965050,41,0),(232050,232049,1),(5337150,83,0),(4408950,179,0),(101405850,421,0),(11550,11549,1),(265650,211,0),(219450,31,0),(5047350,53,0),(196350,41,0),(4516050,31,0),(3730650,13,0),(85804950,359,0),(150150,53,0),(3453450,283,0),(2852850,2852849,1),(65615550,43,0),(2552550,271,0),(58708650,151,0),(48498450,41,0),(1115464350,2521,0),(18,17,1)]

private theorem tag15_ok : tag15.all (tagCheck primes rows)=true := by decide +kernel

private def tag16 : List Tag := [(414,7,0),(342,11,0),(7866,5,0),(306,5,0),(7038,31,0),(5814,5813,1),(133722,49,0),(234,233,1),(5382,5381,1),(4446,5,0),(102258,293,0),(3978,41,0),(91494,91493,1),(75582,11,0),(1738386,5,0),(198,197,1),(4554,29,0),(3762,3761,1),(86526,25,0),(3366,5,0),(77418,77417,1),(63954,31,0),(1470942,1470941,1),(2574,31,0)]

private theorem tag16_ok : tag16.all (tagCheck primes rows)=true := by decide +kernel

private def tag17 : List Tag := [(59202,53,0),(48906,5,0),(1124838,7,0),(43758,49,0),(1006434,1006433,1),(831402,29,0),(19122246,5,0),(126,5,3),(2898,2897,1),(2394,2393,1),(55062,55061,1),(2142,2141,1),(49266,5,0),(40698,40697,1),(936054,936053,1),(1638,1637,1),(37674,101,0),(31122,31121,1),(715806,5,0),(27846,5,0),(640458,640457,1),(529074,317,0),(12168702,1361,0),(1386,5,0)]

private theorem tag17_ok : tag17.all (tagCheck primes rows)=true := by decide +kernel

private def tag18 : List Tag := [(31878,127,0),(26334,17,0),(605682,73,0),(23562,23561,1),(541926,25,0),(447678,447677,1),(10296594,10296593,1),(18018,43,0),(414414,414413,1),(342342,342341,1),(7873866,5,0),(306306,5,0),(7045038,7045037,1),(5819814,5819813,1),(133855722,1181,0),(90,89,1),(2070,2069,1),(1710,1709,1),(39330,67,0),(1530,11,0),(35190,7,0),(29070,41,0),(668610,668609,1),(1170,7,0)]

private theorem tag18_ok : tag18.all (tagCheck primes rows)=true := by decide +kernel

private def tag19 : List Tag := [(26910,71,0),(22230,22229,1),(511290,511289,1),(19890,19889,1),(457470,457469,1),(377910,7,0),(8691930,37,0),(990,23,0),(22770,22769,1),(18810,7,0),(432630,89,0),(16830,16829,1),(387090,387089,1),(319770,23,0),(7354710,61,0),(12870,17,0),(296010,343,0),(244530,244529,1),(5624190,5624189,1),(218790,137,0),(5032170,19,0),(4157010,47,0),(95611230,7,0),(630,17,0)]

private theorem tag19_ok : tag19.all (tagCheck primes rows)=true := by decide +kernel

private def tag20 : List Tag := [(14490,14489,1),(11970,11969,1),(275310,275309,1),(10710,10709,1),(246330,246329,1),(203490,11,0),(4680270,11,0),(8190,19,0),(188370,188369,1),(155610,155609,1),(3579030,659,0),(139230,29,0),(3202290,227,0),(2645370,151,0),(60843510,6241,0),(6930,169,0),(159390,159389,1),(131670,353,0),(3028410,557,0),(117810,117809,1),(2709630,13,0),(2238390,37,0),(51482970,157,0),(90090,90089,1)]

private theorem tag20_ok : tag20.all (tagCheck primes rows)=true := by decide +kernel

private def tag21 : List Tag := [(2072070,233,0),(1711710,41,0),(39369330,1811,0),(1531530,1109,0),(35225190,199,0),(29099070,29099069,1),(669278610,669278609,1),(450,449,1),(10350,79,0),(8550,83,0),(196650,29,0),(7650,7649,1),(175950,175949,1),(145350,145349,1),(3343050,647,0),(5850,5849,1),(134550,157,0),(111150,111149,1),(2556450,7,0),(99450,7,0),(2287350,41,0),(1889550,43,0),(43459650,43459649,1),(4950,49,0)]

private theorem tag21_ok : tag21.all (tagCheck primes rows)=true := by decide +kernel

private def tag22 : List Tag := [(113850,17,0),(94050,94049,1),(2163150,31,0),(84150,13,0),(1935450,73,0),(1598850,7,0),(36773550,449,0),(64350,229,0),(1480050,311,0),(1222650,401,0),(28120950,28120949,1),(1093950,23,0),(25160850,7,0),(20785050,20785049,1),(478056150,431,0),(3150,47,0),(72450,13,0),(59850,97,0),(1376550,347,0),(53550,53549,1),(1231650,43,0),(1017450,1017449,1),(23401350,23401349,1),(40950,40949,1)]

private theorem tag22_ok : tag22.all (tagCheck primes rows)=true := by decide +kernel

private def tag23 : List Tag := [(941850,361,0),(778050,778049,1),(17895150,313,0),(696150,696149,1),(16011450,16011449,1),(13226850,397,0),(304217550,1459,0),(34650,34649,1),(796950,29,0),(658350,658349,1),(15142050,13,0),(589050,589049,1),(13548150,71,0),(11191950,281,0),(257414850,257414849,1),(450450,17,0),(10360350,241,0),(8558550,8558549,1),(196846650,1901,0),(7657650,89,0),(176125950,15451,0),(145495350,29,0),(3346393050,52627,0),(4,3,1)]

private theorem tag23_ok : tag23.all (tagCheck primes rows)=true := by decide +kernel

private def tag24 : List Tag := [(92,7,0),(76,3,0),(1748,1747,1),(68,67,1),(1564,3,0),(1292,1291,1),(29716,3,0),(52,3,0),(1196,5,0),(988,3,0),(22724,31,0),(884,883,1),(20332,81,0),(16796,5,0),(386308,9,0),(44,43,1),(1012,3,0),(836,5,0),(19228,3,0),(748,9,0),(17204,17203,1),(14212,9,0),(326876,625,0),(572,571,1)]

private theorem tag24_ok : tag24.all (tagCheck primes rows)=true := by decide +kernel

private def tag25 : List Tag := [(13156,3,0),(10868,10867,1),(249964,3,0),(9724,3,0),(223652,139,0),(184756,3,0),(4249388,31,0),(28,3,3),(644,643,1),(532,9,0),(12236,5,0),(476,25,0),(10948,3,0),(9044,9043,1),(208012,3,0),(364,3,0),(8372,11,0),(6916,3,0),(159068,73,0),(6188,23,0),(142324,3,0),(117572,117571,1),(2704156,3,0),(308,307,1)]

private theorem tag25_ok : tag25.all (tagCheck primes rows)=true := by decide +kernel

private def tag26 : List Tag := [(7084,9,0),(5852,5851,1),(134596,27,0),(5236,3,0),(120428,120427,1),(99484,3,0),(2288132,1279,0),(4004,4003,1),(92092,3,0),(76076,25,0),(1749748,3,0),(68068,27,0),(1565564,1565563,1),(1293292,9,0),(29745716,5,0),(20,19,1),(460,27,0),(380,379,1),(8740,9,0),(340,3,0),(7820,7,0),(6460,3,0),(148580,148579,1),(260,7,0)]

private theorem tag26_ok : tag26.all (tagCheck primes rows)=true := by decide +kernel

private def tag27 : List Tag := [(5980,3,0),(4940,11,0),(113620,3,0),(4420,9,0),(101660,277,0),(83980,9,0),(1931540,1931539,1),(220,3,0),(5060,5059,1),(4180,3,0),(96140,127,0),(3740,3739,1),(86020,3,0),(71060,71059,1),(1634380,3,0),(2860,3,0),(65780,7,0),(54340,3,0),(1249820,1249819,1),(48620,48619,1),(1118260,27,0),(923780,37,0),(21246940,9,0),(140,139,1)]

private theorem tag27_ok : tag27.all (tagCheck primes rows)=true := by decide +kernel

private def tag28 : List Tag := [(3220,3,0),(2660,2659,1),(61180,3,0),(2380,3,0),(54740,19,0),(45220,3,0),(1040060,1040059,1),(1820,17,0),(41860,9,0),(34580,151,0),(795340,729,0),(30940,3,0),(711620,439,0),(587860,3,0),(13520780,13520779,1),(1540,81,0),(35420,35419,1),(29260,9,0),(672980,17,0),(26180,47,0),(602140,3,0),(497420,13,0),(11440660,3,0),(20020,3,0)]

private theorem tag28_ok : tag28.all (tagCheck primes rows)=true := by decide +kernel

private def tag29 : List Tag := [(460460,47,0),(380380,3,0),(8748740,8748739,1),(340340,340339,1),(7827820,3,0),(6466460,59,0),(148728580,3,0),(100,9,0),(2300,121,0),(1900,9,0),(43700,89,0),(1700,1699,1),(39100,3,0),(32300,32299,1),(742900,3,0),(1300,3,0),(29900,29,0),(24700,3,0),(568100,7,0),(22100,49,0),(508300,3,0),(419900,599,0),(9657700,3,0),(1100,7,0)]

private theorem tag29_ok : tag29.all (tagCheck primes rows)=true := by decide +kernel

private def tag30 : List Tag := [(25300,27,0),(20900,20899,1),(480700,9,0),(18700,3,0),(430100,29,0),(355300,3,0),(8171900,1873,0),(14300,79,0),(328900,3,0),(271700,23,0),(6249100,3,0),(243100,9,0),(5591300,7,0),(4618900,9,0),(106234700,1979,0),(700,3,0),(16100,17,0),(13300,3,0),(305900,11,0),(11900,73,0),(273700,81,0),(226100,226099,1),(5200300,9,0),(9100,27,0)]

private theorem tag30_ok : tag30.all (tagCheck primes rows)=true := by decide +kernel

private def tag31 : List Tag := [(209300,209299,1),(172900,9,0),(3976700,137,0),(154700,154699,1),(3558100,3,0),(2939300,11,0),(67603900,3,0),(7700,7699,1),(177100,3,0),(146300,146299,1),(3364900,3,0),(130900,3,0),(3010700,3010699,1),(2487100,3,0),(57203300,61,0),(100100,31,0),(2302300,9,0),(1901900,1901899,1),(43743700,27,0),(1701700,3,0),(39139100,2113,0),(32332300,3,0),(743642900,83,0),(12,11,1)]

private theorem tag31_ok : tag31.all (tagCheck primes rows)=true := by decide +kernel

private def tag32 : List Tag := [(276,25,0),(228,227,1),(5244,49,0),(204,7,0),(4692,4691,1),(3876,125,0),(89148,239,0),(156,5,0),(3588,17,0),(2964,2963,1),(68172,68171,1),(2652,11,0),(60996,5,0),(50388,50387,1),(1158924,1158923,1),(132,131,1),(3036,5,0),(2508,23,0),(57684,37,0),(2244,2243,1),(51612,7,0),(42636,5,0),(980628,79,0),(1716,5,0)]

private theorem tag32_ok : tag32.all (tagCheck primes rows)=true := by decide +kernel

private def tag33 : List Tag := [(39468,61,0),(32604,32603,1),(749892,749891,1),(29172,31,0),(670956,5,0),(554268,7,0),(12748164,12748163,1),(84,83,1),(1932,1931,1),(1596,5,0),(36708,11,0),(1428,1427,1),(32844,32843,1),(27132,13,0),(624036,5,0),(1092,1091,1),(25116,5,0),(20748,20747,1),(477204,61,0),(18564,19,0),(426972,426971,1),(352716,5,0),(8112468,11,0),(924,13,0)]

private theorem tag33_ok : tag33.all (tagCheck primes rows)=true := by decide +kernel

private def tag34 : List Tag := [(21252,79,0),(17556,5,0),(403788,403787,1),(15708,113,0),(361284,13,0),(298452,298451,1),(6864396,5,0),(12012,12011,1),(276276,25,0),(228228,241,0),(5249244,17,0),(204204,37,0),(4696692,4696691,1),(3879876,125,0),(89237148,29,0),(60,59,1),(1380,7,0),(1140,17,0),(26220,157,0),(1020,1019,1),(23460,23459,1),(19380,19379,1),(445740,7,0),(780,19,0)]

private theorem tag34_ok : tag34.all (tagCheck primes rows)=true := by decide +kernel

private def tag35 : List Tag := [(17940,17939,1),(14820,7,0),(340860,340859,1),(13260,13259,1),(304980,304979,1),(251940,251939,1),(5794620,359,0),(660,659,1),(15180,43,0),(12540,12539,1),(288420,379,0),(11220,13,0),(258060,151,0),(213180,29,0),(4903140,773,0),(8580,23,0),(197340,197339,1),(163020,163019,1),(3749460,7,0),(145860,7,0),(3354780,131,0),(2771340,23,0),(63740820,63740819,1),(420,419,1)]

private theorem tag35_ok : tag35.all (tagCheck primes rows)=true := by decide +kernel

private def tag36 : List Tag := [(9660,13,0),(7980,79,0),(183540,53,0),(7140,121,0),(164220,11,0),(135660,293,0),(3120180,103,0),(5460,53,0),(125580,17,0),(103740,227,0),(2386020,37,0),(92820,101,0),(2134860,19,0),(1763580,1763579,1),(40562340,40562339,1),(4620,31,0),(106260,59,0),(87780,61,0),(2018940,13,0),(78540,78539,1),(1806420,41,0),(1492260,283,0),(34321980,269,0),(60060,19,0)]

private theorem tag36_ok : tag36.all (tagCheck primes rows)=true := by decide +kernel

private def tag37 : List Tag := [(1381380,73,0),(1141140,1141139,1),(26246220,109,0),(1021020,1021019,1),(23483460,23483459,1),(19399380,19399379,1),(446185740,41,0),(300,13,0),(6900,6899,1),(5700,41,0),(131100,31,0),(5100,5099,1),(117300,7,0),(96900,11,0),(2228700,121,0),(3900,7,0),(89700,19,0),(74100,74099,1),(1704300,1704299,1),(66300,167,0),(1524900,1524899,1),(1259700,7,0),(28973100,43,0),(3300,3299,1)]

private theorem tag37_ok : tag37.all (tagCheck primes rows)=true := by decide +kernel

private def tag38 : List Tag := [(75900,71,0),(62700,7,0),(1442100,97,0),(56100,56099,1),(1290300,1290299,1),(1065900,1065899,1),(24515700,13,0),(42900,42899,1),(986700,7,0),(815100,17,0),(18747300,2551,0),(729300,47,0),(16773900,16773899,1),(13856700,61,0),(318704100,7,0),(2100,2099,1),(48300,48299,1),(39900,17,0),(917700,67,0),(35700,29,0),(821100,821099,1),(678300,678299,1),(15600900,89,0),(27300,27299,1)]

private theorem tag38_ok : tag38.all (tagCheck primes rows)=true := by decide +kernel

private def tag39 : List Tag := [(627900,293,0),(518700,518699,1),(11930100,11930099,1),(464100,1849,0),(10674300,10674299,1),(8817900,2099,0),(202811700,202811699,1),(23100,23099,1),(531300,531299,1),(438900,438899,1),(10094700,79,0),(392700,392699,1),(9032100,9032099,1),(7461300,7461299,1),(171609900,137,0),(300300,300299,1),(6906900,19,0),(5705700,5705699,1),(131231100,3187,0),(5105100,1237,0),(117417300,67,0),(96996900,163,0),(2230928700,2230928699,1),(36,5,0)]

private theorem tag39_ok : tag39.all (tagCheck primes rows)=true := by decide +kernel

private def tag40 : List Tag := [(828,827,1),(684,683,1),(15732,15731,1),(612,13,0),(14076,25,0),(11628,7,0),(267444,11,0),(468,467,1),(10764,47,0),(8892,17,0),(204516,5,0),(7956,5,0),(182988,7,0),(151164,151163,1),(3476772,73,0),(396,5,0),(9108,7,0),(7524,7523,1),(173052,131,0),(6732,53,0),(154836,5,0),(127908,13,0),(2941884,7,0),(5148,5147,1)]

private theorem tag40_ok : tag40.all (tagCheck primes rows)=true := by decide +kernel

private def tag41 : List Tag := [(118404,167,0),(97812,7,0),(2249676,25,0),(87516,5,0),(2012868,449,0),(1662804,1662803,1),(38244492,83,0),(252,251,1),(5796,5,0),(4788,4787,1),(110124,13,0),(4284,4283,1),(98532,37,0),(81396,5,0),(1872108,127,0),(3276,25,0),(75348,75347,1),(62244,67,0),(1431612,31,0),(55692,55691,1),(1280916,5,0),(1058148,1058147,1),(24337404,24337403,1),(2772,17,0)]

private theorem tag41_ok : tag41.all (tagCheck primes rows)=true := by decide +kernel

private def tag42 : List Tag := [(63756,5,0),(52668,52667,1),(1211364,751,0),(47124,47123,1),(1083852,1083851,1),(895356,5,0),(20593188,67,0),(36036,5,0),(828828,643,0),(684684,684683,1),(15747732,41,0),(612612,612611,1),(14090076,25,0),(11639628,43,0),(267711444,31,0),(180,179,1),(4140,4139,1),(3420,13,0),(78660,7,0),(3060,7,0),(70380,70379,1),(58140,47,0),(1337220,13,0),(2340,2339,1)]

private theorem tag42_ok : tag42.all (tagCheck primes rows)=true := by decide +kernel

private def tag43 : List Tag := [(53820,53819,1),(44460,23,0),(1022580,47,0),(39780,39779,1),(914940,53,0),(755820,271,0),(17383860,4241,0),(1980,1979,1),(45540,13,0),(37620,37619,1),(865260,865259,1),(33660,97,0),(774180,7,0),(639540,43,0),(14709420,1543,0),(25740,7,0),(592020,592019,1),(489060,479,0),(11248380,1553,0),(437580,467,0),(10064340,10064339,1),(8314020,7,0),(191222460,191222459,1),(1260,1259,1)]

private theorem tag43_ok : tag43.all (tagCheck primes rows)=true := by decide +kernel

private def tag44 : List Tag := [(28980,28979,1),(23940,37,0),(550620,641,0),(21420,21419,1),(492660,492659,1),(406980,167,0),(9360540,1129,0),(16380,11,0),(376740,11,0),(311220,17,0),(7158060,7158059,1),(278460,278459,1),(6404580,347,0),(5290740,31,0),(121687020,121687019,1),(13860,13859,1),(318780,191,0),(263340,71,0),(6056820,487,0),(235620,19,0),(5419260,29,0),(4476780,4476779,1),(102965940,113,0),(180180,180179,1)]

private theorem tag44_ok : tag44.all (tagCheck primes rows)=true := by decide +kernel

private def tag45 : List Tag := [(4144140,911,0),(3423420,3423419,1),(78738660,103,0),(3063060,3063059,1),(70450380,70450379,1),(58198140,5297,0),(1338557220,1171,0),(900,29,0),(20700,7,0),(17100,17099,1),(393300,393299,1),(15300,15299,1),(351900,19,0),(290700,149,0),(6686100,343,0),(11700,11699,1),(269100,59,0),(222300,7,0),(5112900,11,0),(198900,198899,1),(4574700,239,0),(3779100,181,0),(86919300,149,0),(9900,19,0)]

private theorem tag45_ok : tag45.all (tagCheck primes rows)=true := by decide +kernel

private def tag46 : List Tag := [(227700,227699,1),(188100,79,0),(4326300,37,0),(168300,31,0),(3870900,3870899,1),(3197700,983,0),(73547100,59,0),(128700,41,0),(2960100,919,0),(2445300,67,0),(56241900,7,0),(2187900,49,0),(50321700,29,0),(41570100,131,0),(956112300,956112299,1),(6300,6299,1),(144900,144899,1),(119700,119699,1),(2753100,17,0),(107100,107099,1),(2463300,79,0),(2034900,61,0),(46802700,46802699,1),(81900,81899,1)]

private theorem tag46_ok : tag46.all (tagCheck primes rows)=true := by decide +kernel

private def tag47 : List Tag := [(1883700,1883699,1),(1556100,653,0),(35790300,349,0),(1392300,563,0),(32022900,59,0),(26453700,3797,0),(608435100,608435099,1),(69300,529,0),(1593900,1593899,1),(1316700,1316699,1),(30284100,30284099,1),(1178100,169,0),(27096300,361,0),(22383900,23,0),(514829700,514829699,1),(900900,601,0),(20720700,181,0),(17117100,2459,0),(393693300,29,0),(15315300,37,0),(352251900,127,0),(290990700,290990699,1),(6692786100,53,0)]

private theorem tag47_ok : tag47.all (tagCheck primes rows)=true := by decide +kernel

def tags : List Tag := (((((tag0 ++ (tag1 ++ tag2)) ++ (tag3 ++ (tag4 ++ tag5))) ++ ((tag6 ++ (tag7 ++ tag8)) ++ (tag9 ++ (tag10 ++ tag11)))) ++ (((tag12 ++ (tag13 ++ tag14)) ++ (tag15 ++ (tag16 ++ tag17))) ++ ((tag18 ++ (tag19 ++ tag20)) ++ (tag21 ++ (tag22 ++ tag23))))) ++ ((((tag24 ++ (tag25 ++ tag26)) ++ (tag27 ++ (tag28 ++ tag29))) ++ ((tag30 ++ (tag31 ++ tag32)) ++ (tag33 ++ (tag34 ++ tag35)))) ++ (((tag36 ++ (tag37 ++ tag38)) ++ (tag39 ++ (tag40 ++ tag41))) ++ ((tag42 ++ (tag43 ++ tag44)) ++ (tag45 ++ (tag46 ++ tag47))))))

theorem tag_valid : tags.all (tagCheck primes rows)=true :=
  (all_join (all_join (all_join (all_join (all_join tag0_ok (all_join tag1_ok tag2_ok)) (all_join tag3_ok (all_join tag4_ok tag5_ok))) (all_join (all_join tag6_ok (all_join tag7_ok tag8_ok)) (all_join tag9_ok (all_join tag10_ok tag11_ok)))) (all_join (all_join (all_join tag12_ok (all_join tag13_ok tag14_ok)) (all_join tag15_ok (all_join tag16_ok tag17_ok))) (all_join (all_join tag18_ok (all_join tag19_ok tag20_ok)) (all_join tag21_ok (all_join tag22_ok tag23_ok))))) (all_join (all_join (all_join (all_join tag24_ok (all_join tag25_ok tag26_ok)) (all_join tag27_ok (all_join tag28_ok tag29_ok))) (all_join (all_join tag30_ok (all_join tag31_ok tag32_ok)) (all_join tag33_ok (all_join tag34_ok tag35_ok)))) (all_join (all_join (all_join tag36_ok (all_join tag37_ok tag38_ok)) (all_join tag39_ok (all_join tag40_ok tag41_ok))) (all_join (all_join tag42_ok (all_join tag43_ok tag44_ok)) (all_join tag45_ok (all_join tag46_ok tag47_ok))))))

theorem keys : tags.map Prod.fst=(divisorsOf factors).filter eligible := by decide +kernel

theorem witness_primes : ∀w∈witnesses,w.1.Prime := by
  have mem : ∀w∈witnesses,w.1∈primes := by decide +kernel
  exact fun w h=>prime_known _ (mem w h)

end ThresholdTwentyFive

namespace ThresholdTwentyFive
open OneSuccessor ThresholdSieve CensusFamilies SuccessorClassification FastShiftEvidence

theorem classified (n : ℕ) : Erdos1052.IsUnitaryPerfect n ∧ Test n 25 ↔ n∈five := by
  constructor
  · rintro ⟨hn,test⟩
    let a:=n.factorization 2
    by_cases low : a≤13
    · have mem:=(FixedExponentPrefix.through_thirteen n).mp ⟨hn,low⟩
      exact (by decide +kernel : ∀k∈FixedExponentPrefix.four,k∈five) n mem
    obtain ⟨p,largest,shift⟩:=test
    obtain ⟨pp,root,_⟩:=Nat.mem_primeFactors.mp largest.1
    have ap : 0<a:=exponent_pos hn
    have dvd:=successor_dvd pp ap root shift
    have val : 4*oddLCM 25=6692786100 := by decide +kernel
    rw [val] at dvd
    let v:=n.factorization p
    have component:=seed_dvd_number hn ap
    have vp : 0<v:=pp.factorization_pos_of_dvd hn.2.ne' (root.trans component)
    have oddSeed : Odd (seed n):=Nat.odd_iff.mpr (by
      have pw:=dvd_pow_self 2 ap.ne'
      change (2^a+1)%2=1
      omega)
    have odd:=oddSeed.of_dvd_nat root
    obtain ⟨o,row⟩:=certified_cover tag_valid keys prime_known pp odd vp dvd (by decide) (by decide)
    have exp:=(Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hn.2.ne').mpr component p
    obtain ⟨⟨r,fs⟩,mem,eq⟩:=List.mem_map.mp row
    change r=(p,v,o) at eq
    subst r
    have result:=checked_row prime_known witness_primes (by omega : 13<a) pp largest exp (List.all_eq_true.mp checks _ mem)
    change wanted a p v at result
    rcases result with small|⟨fourteen,rfl,one⟩|⟨eighteen,rfl,one⟩
    · exact (low small).elim
    · exact (FixedComponentExclusions.fourteen hn fourteen one).elim
    · rw [at_eighteen hn eighteen one CensusNumbers.last]
      decide +kernel
  · intro known
    obtain ⟨hn,p,largest,bounds⟩:=(SuccessorClassification.classified n).mpr known
    exact ⟨hn,p,largest,fun q mem odd=>(bounds q mem odd).trans (by decide)⟩

theorem every_threshold {B n : ℕ} (lower : 11≤B) (upper : B≤25) :
    Erdos1052.IsUnitaryPerfect n ∧ Test n B ↔ n∈five := by
  constructor
  · rintro ⟨hn,p,largest,bounds⟩
    exact (classified n).mp ⟨hn,p,largest,fun q mem odd=>(bounds q mem odd).trans upper⟩
  · intro known
    obtain ⟨hn,p,largest,bounds⟩:=(SuccessorClassification.classified n).mpr known
    exact ⟨hn,p,largest,fun q mem odd=>(bounds q mem odd).trans lower⟩

end ThresholdTwentyFive

#print axioms FixedExponentPrefix.through_thirteen
#print axioms FixedComponentExclusions.fourteen
#print axioms PrimitiveGrowthCriterion.original_iff
#print axioms LogarithmicSuccessor.threshold_lower
#print axioms FullLogSuccessor.original_iff
#print axioms ThresholdTwentyFive.classified
#print axioms ThresholdTwentyFive.every_threshold
