import NonterminalSeedOrders

/-! At odd index h with squarefree (25^h+1)/2, every index divisor is the exact order of a prime with an ordinary successor. At h itself these primitive primes have product at least two to the totient of h. This file uses the earlier public order theorem and the elementary valuation bound. -/

namespace OddSeedSuccessors

/-- If a divisor of `5^e+1` is one below `K*5^v`, its five-exponent
is constrained by its remaining cofactor. This uses no primality hypothesis. -/
theorem valuation_square {p K v e : ℕ} (shape : p+1=K*5^v)
    (two : 2≤K) (root : p ∣ 5^e+1) : 5^(v*v) ≤ K^e := by
  by_cases vz : v=0
  · subst v
    simp only [Nat.zero_mul, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  let q := e/v
  let r := e%v
  have split : e=v*q+r := (Nat.div_add_mod e v).symm
  have shift := congrArg (fun n : ℕ => (n:ZMod p)) shape
  push_cast at shift
  have one : (K:ZMod p)*5^v=1 := by simpa using shift.symm
  have signed := (ZMod.natCast_eq_zero_iff (5^e+1) p).mpr root
  push_cast at signed
  have neg : (5:ZMod p)^e = -1 := by linear_combination signed
  have wrap : (K:ZMod p)^q*(5:ZMod p)^e=(5:ZMod p)^r := by
    calc (K:ZMod p)^q*5^e = (K:ZMod p)^q*((5^v)^q*5^r) := by
           conv_lhs => rw [split,pow_add,pow_mul]
         _ = ((K:ZMod p)*5^v)^q*5^r := by rw [mul_pow, mul_assoc]
         _ = _ := by rw [one,one_pow,one_mul]
  rw [neg] at wrap
  have divides : p ∣ 5^r+K^q := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -wrap
  have pos : 0<5^r+K^q := by positivity
  have size := Nat.le_of_dvd pos divides
  have lower := Nat.pow_lt_pow_right (by decide : 1 < (5:ℕ)) (Nat.mod_lt e (Nat.pos_of_ne_zero vz))
  change 5^r < 5^v at lower
  have twice := Nat.mul_le_mul_right (5^v) two
  have block : 5^v ≤ K^q := by omega
  calc 5^(v*v) = (5^v)^v := pow_mul _ _ _
       _ ≤ (K^q)^v := Nat.pow_le_pow_left block v
       _ = K^(q*v) := (pow_mul _ _ _).symm
       _ ≤ K^e := Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact Nat.mul_div_le e v)
end OddSeedSuccessors

namespace PrimitiveMass
open Polynomial
open scoped Classical

noncomputable def block (d : ℕ) := ((cyclotomic d ℤ).eval (-25)).natAbs

theorem cyclotomic_lower {d : ℕ} (pos : 0<d) : 24^d.totient≤block d := by
  have prim := Complex.isPrimitiveRoot_exp d pos.ne'
  have dist (z : ℂ) (mem : z∈primitiveRoots d ℂ) : (24:ℝ)≤‖(-25:ℂ)-z‖ := by
    have normZ := ((mem_primitiveRoots pos).mp mem).norm'_eq_one pos.ne'
    have lower := norm_sub_norm_le (-25 : ℂ) z
    rw [normZ] at lower
    norm_num at lower
    exact lower
  have realBound : (24:ℝ)^d.totient≤‖(cyclotomic d ℂ).eval (-25)‖ := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots prim,eval_prod,norm_prod]
    calc (24:ℝ)^d.totient = ∏_∈primitiveRoots d ℂ,(24:ℝ) := by simp [Complex.card_primitiveRoots]
         _ ≤ _ := by
           apply Finset.prod_le_prod (fun _ _ => by norm_num)
           intro z mem
           simpa using dist z mem
  have cast : (cyclotomic d ℂ).eval (-25)=(((cyclotomic d ℤ).eval (-25):ℤ):ℂ) := by
    simpa [map_cyclotomic] using eval_map_apply (Int.castRingHom ℂ) (p:=cyclotomic d ℤ) (-25)
  rw [cast,Complex.norm_intCast,←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast] at realBound
  exact_mod_cast realBound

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

private theorem radical_lower {d : ℕ} (od : Odd d) : 5^d.primeFactors.card≤4*d := by
  let S:=d.primeFactors.erase 3
  have qq (p : ℕ) (mem : p∈S) : 5≤p := by
    obtain ⟨p3,md⟩ := Finset.mem_erase.mp mem
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp md
    have odd := Nat.odd_iff.mp od
    have n2 : p≠2 := by rintro rfl; omega
    have oddp := Nat.odd_iff.mp (pp.odd_of_ne_two n2)
    have := pp.two_le
    omega
  have lower : 5^S.card≤∏p∈S,p := by
    calc 5^S.card = ∏_∈S,5 := by simp
         _ ≤ _ := Finset.prod_le_prod' qq
  have positive := Nat.odd_iff.mp od
  have upper := Nat.le_of_dvd (by omega : 0<d) (Nat.prod_primeFactors_dvd d)
  by_cases three : 3∈d.primeFactors
  · have size := Finset.card_erase_add_one three
    have prod := Finset.mul_prod_erase d.primeFactors (fun p : ℕ => p) three
    change 3*(∏p∈S,p)=_ at prod
    rw [←size,pow_succ]
    change 5^S.card*5≤4*d
    omega
  · have same : S=d.primeFactors := Finset.erase_eq_of_notMem three
    rw [same] at lower
    omega

noncomputable def period (d : ℕ) := orderOf (5:ZMod d)

theorem period_totient {d v : ℕ} (od : Odd d) (vp : 0<v) (divs : d∣5^v-1) :
    0<period d ∧ period d∣v ∧ d≤period d*d.totient := by
  have vpow : (0:ℕ)<5^v := by positivity
  have one := (ZMod.natCast_eq_zero_iff (5^v-1) d).mpr divs
  rw [Nat.cast_sub (by omega : 1≤5^v),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at one
  have gv : period d∣v := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp one)
  have gp := Nat.pos_of_dvd_of_pos gv vp
  have pp : 0<(5:ℕ)^(period d) := by positivity
  have mult : d∣5^(period d)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (by omega : 1≤5^(period d)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one _)
  have mod4 : 5^(period d)%4=1 := by rw [Nat.pow_mod]; simp
  have both := (Nat.coprime_two_left.mpr od).pow_left 2
  have divisor : 4*d∣5^(period d)-1 := both.mul_dvd_of_dvd_of_dvd (by omega) mult
  have gt := Nat.one_lt_pow (by omega : period d≠0) (by decide : 1<(5:ℕ))
  have lim := Nat.le_of_dvd (by omega : 0<5^(period d)-1) divisor
  have strict := (radical_lower od).trans_lt (by omega : 4*d<5^(period d))
  have size := (Nat.pow_lt_pow_iff_right (by decide : 1<(5:ℕ))).mp strict
  exact ⟨gp,gv,(totient_bound d).trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Terminal primes of full order contribute at most twelve to the power
of the totient, even if the exponent contains arbitrarily many primes. -/
theorem terminal_product {d : ℕ} (od : Odd d) (T : Finset ℕ)
    (info : ∀p∈T, p.Prime ∧ p∣25^d+1 ∧ d∣p-1 ∧ ∃v : ℕ, p+1=2*5^v) :
    (∏p∈T,p)≤12^d.totient := by
  classical
  rcases T.eq_empty_or_nonempty with empty|nonempty
  · rw [empty,Finset.prod_empty]
    exact Nat.one_le_pow _ _ (by decide)
  let v (p : ℕ) := if m : p∈T then ((info p m).2.2.2).choose else 0
  have shape (p : ℕ) (m : p∈T) : p+1=2*5^(v p) := by
    simpa only [v,dif_pos m] using ((info p m).2.2.2).choose_spec
  have values (p : ℕ) (m : p∈T) : 0<v p ∧ period d∣v p ∧ v p*v p≤d ∧ d≤period d*d.totient := by
    obtain ⟨pp,root,rd,_⟩ := info p m
    have form := shape p m
    have positive : 0<v p := by
      by_contra! eq
      rw [show v p=0 by omega,pow_zero] at form
      have := pp.two_le
      omega
    have powPos : 0<(5:ℕ)^(v p) := by positivity
    have strip : 2*(5^(v p)-1)=p-1 := by omega
    have modD := (Nat.coprime_two_right.mpr od).dvd_of_dvd_mul_left
      (show d∣2*(5^(v p)-1) by rw [strip]; exact rd)
    obtain ⟨_,multiple,tot⟩ := period_totient od positive modD
    have lift : p∣5^(2*d)+1 := by simpa only [pow_mul,show (5:ℕ)^2=25 by decide] using root
    have cost := OddSeedSuccessors.valuation_square form (by decide) lift
    have scaled := (Nat.pow_le_pow_left (by decide : 4≤5) (v p*v p)).trans cost
    rw [show (4:ℕ)=2^2 by decide,←pow_mul] at scaled
    have square := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp scaled
    exact ⟨positive,multiple,by omega,tot⟩
  let L:=T.sup v
  obtain ⟨w,wm,mx⟩ := Finset.exists_mem_eq_sup T nonempty v
  change L=v w at mx
  obtain ⟨wp,wmul,wsq,wt⟩ := values w wm
  have gp := Nat.pos_of_dvd_of_pos wmul wp
  have counted : T.card≤L/period d := by
    calc T.card ≤ (Finset.Icc 1 (L/period d)).card := by
           apply Finset.card_le_card_of_injOn (fun p => v p/period d)
           · intro p pm
             obtain ⟨pos,mult,_,_⟩ := values p pm
             exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos mult) gp,
               Nat.div_le_div_right (Finset.le_sup pm)⟩
           · intro p pm q qm eq
             have ep := Nat.div_mul_cancel (values p pm).2.1
             have eq' := Nat.div_mul_cancel (values q qm).2.1
             have same : v p=v q := ep.symm.trans ((congrArg (·*period d) eq).trans eq')
             have a := shape p pm
             have b := shape q qm
             rw [same] at a
             omega
         _ = _ := by simp
  have slots := (Nat.le_div_iff_mul_le gp).mp counted
  have total : L*T.card≤d.totient := by
    have occupied := Nat.mul_le_mul_left L slots
    have limit : L*L≤d := by simpa only [mx] using wsq
    apply Nat.le_of_mul_le_mul_right _ gp
    calc (L*T.card)*period d = L*(T.card*period d) := Nat.mul_assoc _ _ _
         _ ≤ L*L := occupied
         _ ≤ d := limit
         _ ≤ d.totient*period d := by simpa only [Nat.mul_comm] using wt
  calc (∏p∈T,p) ≤ ∏_∈T,12^L := by
         apply Finset.prod_le_prod'
         intro p pm
         have form := shape p pm
         have positive := (values p pm).1
         have two : 2≤2^(v p) := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) positive
         have bigger := Nat.mul_le_mul_right (5^(v p)) two
         rw [←mul_pow] at bigger
         have comp := (Nat.pow_le_pow_left (by decide : 2*5≤12) (v p)).trans
           (Nat.pow_le_pow_right (by decide) (Finset.le_sup (f:=v) pm))
         exact (Nat.le_succ p).trans (form.trans_le (bigger.trans comp))
       _ = 12^(L*T.card) := by simp [pow_mul]
       _ ≤ 12^d.totient := Nat.pow_le_pow_right (by decide) total

end PrimitiveMass

namespace AllDivisorOrders
open Polynomial
open NonterminalOrders (roots rank)
open scoped Classical

private noncomputable def value (d : ℕ) := (cyclotomic d ℤ).eval (-25)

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

private theorem block_dvd {d : ℕ} (od : Odd d) : PrimitiveMass.block d∣25^d+1 := by
  have top := (evalRingHom (-25:ℤ)).map_dvd (cyclotomic.dvd_X_pow_sub_one d ℤ)
  change value d ∣ (X^d-1 : ℤ[X]).eval (-25) at top
  simp only [eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at top
  have sign : -(25:ℤ)^d-1= -((25^d+1:ℕ):ℤ) := by push_cast; ring
  rw [sign,Int.dvd_neg,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at top
  exact top

private theorem terminal_shape {p : ℕ} (four : p%4=1)
    (none : ¬∃r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1) : ∃v : ℕ, p+1=2*5^v := by
  let m:=(p+1)/2
  have eq : 2*m=p+1 := by dsimp [m]; omega
  have odd : m%2=1 := by dsimp [m]; omega
  obtain ⟨v,c,no5,factor⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m≠0 by omega) 5 (by decide)
  by_cases trivial : c=1
  · exact ⟨v,by rw [trivial,mul_one] at factor; omega⟩
  · have cd : c∣m := factor ▸ dvd_mul_left _ _
    have md : m∣p+1 := eq ▸ dvd_mul_left _ _
    have q := Nat.minFac_dvd c
    exact (none ⟨c.minFac,Nat.minFac_prime trivial,fun e => by have := (e ▸ q).trans cd; omega,
      fun e => no5 (e ▸ q),q.trans (cd.trans md)⟩).elim

noncomputable def primitiveRootsWithChildren (d : ℕ) := (roots d).filter (fun p => rank p=d)

/-- At every odd index, including mixed repeated prime factors, the
nonterminal primitive primes have product at least two to its totient. -/
theorem mass {d : ℕ} (od : Odd d) (sq : Squarefree ((25^d+1)/2)) :
    2^d.totient≤∏p∈primitiveRootsWithChildren d,p := by
  classical
  let U:=primitiveRootsWithChildren d
  have primeU (p : ℕ) (m : p∈U) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1).1
  by_cases one : d=1
  · subst d
    have first : 13∈U := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨by decide,by decide,by decide⟩,⟨7,by decide,by decide,by decide,by decide⟩⟩,
      orderOf_eq_one_iff.mpr (by decide)⟩
    have bound := Nat.le_of_dvd (Finset.prod_pos (s:=U) (f:=fun p : ℕ => p) (fun p m => (primeU p m).pos))
      (Finset.dvd_prod_of_mem (fun p : ℕ => p) first)
    exact (by decide : 2^Nat.totient 1≤13).trans bound
  let P:=(PrimitiveMass.block d).primeFactors
  let A:=P∩U
  let T:=P\A
  have zero := Nat.odd_iff.mp od
  have blockSquare := (full_square sq).squarefree_of_dvd (block_dvd od)
  have dbig : 0<d := by omega
  have part : (∏p∈T,p)*(∏p∈A,p)=PrimitiveMass.block d :=
    (Finset.prod_sdiff (show A⊆P from Finset.inter_subset_left) (f:=fun p : ℕ => p)).trans
      (Nat.prod_primeFactors_of_squarefree blockSquare)
  have info (p : ℕ) (m : p∈T) : p.Prime ∧ p∣25^d+1 ∧ d∣p-1 ∧ ∃v : ℕ, p+1=2*5^v := by
    obtain ⟨pm,absent⟩ := Finset.mem_sdiff.mp m
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have pv : (p:ℤ)∣value d := by rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]; exact dv
    obtain ⟨source,ord⟩ := exact_order pp od sq pv
    have not2 : p≠2 := by
      rintro rfl
      exact one (ord.symm.trans (orderOf_eq_one_iff.mpr (by decide)))
    have parity : 25^d%4=1 := by rw [Nat.pow_mod]; simp
    have double : 2*((25^d+1)/2)=25^d+1 := by omega
    have pd := (pp.dvd_mul.mp (show p∣2*((25^d+1)/2) by rw [double]; exact source)).resolve_left
      (fun v => not2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v))
    have four := OddSeedLeaves.root_mod_four pp pd
    let _ : Fact p.Prime := ⟨pp⟩
    have z := (ZMod.natCast_eq_zero_iff (25^d+1) p).mpr source
    push_cast at z
    have unit : (-25:ZMod p)^d=1 := by rw [od.neg_pow]; linear_combination -z
    have nz : (-25:ZMod p)≠0 := by intro bad; rw [bad,zero_pow dbig.ne'] at unit; exact zero_ne_one unit
    have multiple : d∣p-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
    have powPos : 0<(25:ℕ)^d := by positivity
    exact ⟨pp,source,multiple,terminal_shape four (fun child => absent (Finset.mem_inter.mpr
      ⟨pm,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,by omega⟩,child⟩,ord⟩⟩))⟩
  have terminals := PrimitiveMass.terminal_product od T info
  have kept := Finset.prod_le_prod_of_subset_of_one_le' (f:=fun p : ℕ => p)
    (show A⊆U from Finset.inter_subset_right) (fun p m _ => (primeU p m).pos)
  have scale : 0<(12:ℕ)^d.totient := by positivity
  apply Nat.le_of_mul_le_mul_left _ scale
  calc 12^d.totient*2^d.totient = 24^d.totient := by rw [←mul_pow]; norm_num
       _ ≤ PrimitiveMass.block d := PrimitiveMass.cyclotomic_lower dbig
       _ = _ := part.symm
       _ ≤ 12^d.totient*(∏p∈U,p) := Nat.mul_le_mul terminals kept

/-- Every divisor, with all its multiplicities, occurs as a nonterminal
order in the full seed. -/
theorem divisor {d h : ℕ} (oh : Odd h) (sq : Squarefree ((25^h+1)/2)) (dh : d∣h) :
    ∃p∈roots h, rank p=d := by
  obtain ⟨k,eq⟩ := dh
  have both := Nat.odd_mul.mp (eq ▸ oh : Odd (d*k))
  have lift : 25^d+1∣25^h+1 := by simpa [eq,pow_mul] using both.2.nat_add_dvd_pow_add_pow ((25:ℕ)^d) 1
  have four : 25^d%4=1 := by rw [Nat.pow_mod]; simp
  have smallSeed := (full_square sq).squarefree_of_dvd
    ((Nat.div_dvd_of_dvd (by omega : 2∣25^d+1)).trans lift)
  have bound := mass both.1 smallSeed
  have dp := Nat.odd_iff.mp both.1
  have positive := Nat.totient_pos.mpr (by omega : 0<d)
  have more := Nat.one_lt_pow positive.ne' (by decide : 1<(2:ℕ))
  have some : (primitiveRootsWithChildren d).Nonempty := by
    by_contra! empty
    rw [empty,Finset.prod_empty] at bound
    omega
  obtain ⟨p,pm⟩ := some
  obtain ⟨mem,ord⟩ := Finset.mem_filter.mp pm
  exact ⟨p,(NonterminalOrders.cover_iff both.1 oh smallSeed).mpr ⟨k,eq⟩ mem,ord⟩

/-- In particular the divisor count of the index cannot exceed the
number of roots which have ordinary successors. -/
theorem count {h : ℕ} (oh : Odd h) (sq : Squarefree ((25^h+1)/2)) :
    h.divisors.card≤(roots h).card := by
  classical
  have pick (d : h.divisors) := divisor oh sq (Nat.mem_divisors.mp d.property).1
  let f (d : h.divisors) : roots h := ⟨(pick d).choose,(pick d).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f:=f)
  intro d e same
  have a : rank (f d).val=d.val := (pick d).choose_spec.2
  have b : rank (f e).val=e.val := (pick e).choose_spec.2
  exact Subtype.ext (a.symm.trans ((congrArg (fun p : roots h => rank p.val) same).trans b))

end AllDivisorOrders

#print axioms PrimitiveMass.cyclotomic_lower

#print axioms PrimitiveMass.period_totient

#print axioms PrimitiveMass.terminal_product

#print axioms AllDivisorOrders.mass

#print axioms AllDivisorOrders.divisor

#print axioms AllDivisorOrders.count
