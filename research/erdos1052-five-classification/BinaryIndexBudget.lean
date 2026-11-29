import EvenComponentBudget

/-! Five-unit costs of divisors of the exponent of two.

For a unitary perfect number with sole repeated odd prime 5, write a and e for
its exponents of two and five. When e>2 and e is 2 modulo 4, write s for the
binary-rooted five-unit count from TwoSeed.Budget. The odd integer a/2 has
at most 2s+2 prime factors with multiplicity. Twice its number of distinct
prime factors at least 23 is at most s. In particular an upper bound on its
largest prime factor, together with s, gives an effective bound for a.

The exact two-component balances are the research team's TwoSeed results.
The path and geometric tail inequalities are adammcarter's formalization
of the Graham argument. The small odd-factor and source results used through
the imports are due to their registered authors. The new exponent bounds,
Aurifeuillian half obstruction, and divisor quotient argument are by
kaleidoKurt's research team.
https://www.fq.math.ca/Scanned/27-4/graham.pdf
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3768
-/


/- A pure binary component cannot realize the lower Aurifeuillian factor of
`4^(2h+1)+1` at normalized mass tending to one. -/

namespace AurifPure
open TwoSeed

def term (h i : ℕ) := 1 + 2 ^ i * (2 ^ h - 1)

private theorem periodic (h : ℕ) : (2 : ZMod 11)^h = 2^(h%10) := by
  calc (2 : ZMod 11)^h = 2^(h%10)*((2 : ZMod 11)^10)^(h/10) := by
         rw [←pow_mul,←pow_add,Nat.mod_add_div]
       _ = 2^(h%10) := by rw [show (2 : ZMod 11)^10=1 by decide]; simp

private theorem composite_mod_eleven {h : ℕ} (large : 10 ≤ h) (res : h%10≠0) :
    ∃ i : ℕ, 0 < i ∧ i ≤ h+1 ∧ ¬ (term h i).Prime := by
  have table : ∀r : Fin 10, r.val≠0 → ∃j : Fin 11, 0 < j.val ∧
      1+(2 : ZMod 11)^j.val*((2 : ZMod 11)^r.val-1)=0 := by decide +kernel
  obtain ⟨j, jp, zero⟩ := table ⟨h%10,Nat.mod_lt _ (by decide)⟩ res
  have pos : 1 ≤ 2^h := Nat.one_le_pow _ 2 (by decide)
  have dvd : 11∣term h j.val := (ZMod.natCast_eq_zero_iff _ _).mp (by
    simp only [term,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub pos,periodic h]
    exact zero)
  refine ⟨j.val,jp,by have := j.isLt; omega,?_⟩
  intro pr
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) pr).mp dvd
  have bottom := Nat.pow_le_pow_right (by decide : 0<2) large
  have mult := Nat.le_mul_of_pos_left (2^h-1) (by positivity : 0<2^j.val)
  simp only [term] at eq
  norm_num at bottom
  omega

private theorem composite_multiple_five {h : ℕ} (large : 10 ≤ h) (res : h%10=0) :
    ∃ i : ℕ, 0 < i ∧ i ≤ h+1 ∧ ¬ (term h i).Prime := by
  obtain ⟨t, ht⟩ : ∃t : ℕ,h=5*(t+1) := ⟨h/5-1,by omega⟩
  let i := 2*t+1
  let d := 2^(t+1)+1
  have pos : 1 ≤ 2^h := Nat.one_le_pow _ 2 (by decide)
  have dd : d∣term h i := by
    apply Int.natCast_dvd_natCast.mp
    simp only [d,term,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_sub pos]
    let x : ℤ := 2^t
    have a : (2:ℤ)^(t+1)=2*x := by simp [x,pow_succ,mul_comm]
    have b : (2:ℤ)^i=2*x^2 := by
      simp only [i,x,pow_add,pow_one,show 2*t=t*2 by omega,pow_mul]; ring
    have c : (2:ℤ)^h=(2*x)^5 := by rw [ht,Nat.mul_comm 5,pow_mul,a]
    rw [a,b,c]
    exact ⟨32*x^6-16*x^5+8*x^4-4*x^3+2*x^2-2*x+1,by ring⟩
  refine ⟨i,by dsimp [i];omega,by dsimp [i];omega,?_⟩
  intro pr
  have alt := pr.eq_one_or_self_of_dvd d dd
  have lo : 0<2^(t+1) := by positivity
  have hi := Nat.pow_le_pow_right (by decide : 0<2) (show t+2≤h by omega)
  have mult := Nat.le_mul_of_pos_left (2^h-1) (by positivity : 0<2^i)
  simp only [term,d] at alt
  rw [show t+2=(t+1)+1 by omega,pow_succ] at hi
  omega

theorem composite_term {h : ℕ} (large : 10≤h) :
    ∃ i : ℕ, 0 < i ∧ i ≤ h+1 ∧ ¬ (term h i).Prime := by
  by_cases h0 : h%10=0
  · exact composite_multiple_five large h0
  · exact composite_mod_eleven large h0

end AurifPure


/- The lower Aurifeuillian divisor always requires a five contribution. -/

namespace AurifPure
open TwoSeed

theorem factor_le {F : Finset ℕ} {U K p : ℕ} (hF : ∀ q ∈ F, 0 < q)
    (E : U * up F = K * down F) (hp : p ∈ F) : U*(p+1) ≤ K*p := by
  let T := F.erase p
  have pn : p ∉ T := Finset.notMem_erase p F
  have de : F = insert p T := (Finset.insert_erase hp).symm
  have un : up F = (p+1)*up T := by rw [de]; exact Finset.prod_insert pn
  have dn : down F = p*down T := by rw [de]; exact Finset.prod_insert pn
  rw [un,dn] at E
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < down T from pos_down (fun x hx => hF x (Finset.mem_of_mem_erase hx)))
  calc U*(p+1)*down T ≤ U*(p+1)*up T := Nat.mul_le_mul_left _ (down_le T)
       _ = K*p*down T := by simpa [Nat.mul_assoc] using E

theorem owns {U k c : ℕ} {F : Finset ℕ} (ps : ∀q∈F,q.Prime)
    (E : U*up F=2^k*down F) (pr : c.Prime) (odd : c≠2) (d : c∣U*up F) : c∈F := by
  rw [E] at d
  have not_two : ¬ c∣2^k := fun v => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    (pr.dvd_of_dvd_pow v))
  obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp ((pr.dvd_mul.mp d).resolve_left not_two)
  exact (Nat.prime_dvd_prime_iff_eq pr (ps q hq)).mp dq ▸ hq

theorem no_pure_lower {F : Finset ℕ} {h : ℕ} (large : 10≤h) (ps : ∀p∈F,p.Prime ∧ p≠2) :
    term h (h+1)*up F ≠ 2^(2*h+1)*down F := by
  intro E
  let B := 2^h
  let t := B-1
  have bpos : 1≤B := Nat.one_le_pow _ 2 (by decide)
  have tt : B=t+1 := by dsimp [t];omega
  have tpos : 0<t := by
    have lb := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at lb
    dsimp [B] at tt;omega
  let U := term h (h+1)
  have src : U=1+2*(t+1)*t := by simp only [U,term,pow_succ]; change 1+B*2*t=_;rw [tt];ring
  have exp : 2^(2*h+1)=2*(t+1)^2 := by rw [show 2*h=h*2 by omega,pow_succ,pow_mul];change B^2*2=_;rw [tt];ring
  have all1 (p : ℕ) (m : p∈F) : t+1≤p := by
    have v := factor_le (fun q hq => (ps q hq).1.pos) E m
    change U*(p+1)≤_ at v
    rw [src,exp] at v
    by_contra! low
    have lim := Nat.mul_le_mul_left (2*t+1) (show p≤t by omega)
    nlinarith only [v,lim,tpos]
  have receive (p q : ℕ) (pm : p∈F) (qp : q.Prime) (q2 : q≠2) (d : q∣p+1) : q∈F :=
    owns (fun r hr => (ps r hr).1) E qp q2
      ((d.trans (Finset.dvd_prod_of_mem (fun z => z+1) pm)).mul_left _)
  have all2 (p : ℕ) (pm : p∈F) : 2*t+1≤p := by
    by_contra! small
    have odd := (ps p pm).1.odd_of_ne_two (ps p pm).2
    have two : 2∣p+1 := by obtain ⟨j,hj⟩ := odd;omega
    have unique {q : ℕ} (qp : q.Prime) (d : q∣p+1) : q=2 := by
      by_contra q2
      have cop := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
      have dbl := Nat.le_of_dvd (Nat.succ_pos p) (cop.mul_dvd_of_dvd_of_dvd two d)
      have lo := all1 q (receive p q pm qp q2 d)
      omega
    have powe := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (Nat.succ_ne_zero p) unique
    let j := (p+1).primeFactorsList.length
    change p+1=2^j at powe
    have lb := all1 p pm
    by_cases jj : j≤h
    · have ub : 2^j≤B := Nat.pow_le_pow_right (by decide) jj
      omega
    · have lo := Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤j by omega)
      rw [pow_succ] at lo
      change B*2≤2^j at lo
      omega
  have recover (x : ℕ) (xl : 1<x) (xh : x≤U) (own : ∀q,q.Prime → q∣x → q∈F) : x∈F := by
    have prime : x.Prime := by
      by_contra np
      have mp := Nat.minFac_prime (by omega : x≠1)
      have min := all2 _ (own _ mp (Nat.minFac_dvd x))
      have sq := (Nat.pow_le_pow_left min 2).trans (Nat.minFac_sq_le_self (by omega) np)
      rw [src] at xh
      nlinarith only [sq,xh,tpos]
    exact own _ prime (dvd_refl x)
  have high (i : ℕ) (lo : 0 < i) (hi : i≤h+1) : 1<term h i ∧ term h i≤U ∧ ¬ 2∣term h i := by
    have le := Nat.mul_le_mul_right t (Nat.pow_le_pow_right (by decide : 0<2) hi)
    have ev : 2∣2^i := dvd_pow_self 2 (by omega)
    have l := Nat.mul_pos (by positivity : 0<2^i) tpos
    change 1<1+2^i*t ∧ 1+2^i*t≤1+2^(h+1)*t ∧ ¬ 2∣1+2^i*t
    have d := ev.mul_right t
    omega
  have descending : ∀j, j≤h → term h (h+1-j)∈F := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      obtain ⟨lo,hi,odd⟩ := high (h+1) (by omega) (by omega)
      exact recover _ lo hi (fun q qp d => owns (fun r hr => (ps r hr).1) E qp
        (fun e => odd (e ▸ d)) (d.mul_right _))
    | succ j ih =>
      intro jh
      let i := h+1-(j+1)
      have lt : 0 < i := by dsimp [i];omega
      obtain ⟨lo,hi,odd⟩ := high i lt (by dsimp [i];omega)
      have prev := ih (by omega)
      have eq : h+1-j=i+1 := by dsimp [i];omega
      rw [eq] at prev
      have dbl : term h (i+1)+1=2*term h i := by unfold term;rw [pow_succ];ring
      refine recover _ lo hi (fun q qp d => receive _ _ prev qp (fun e => odd (e ▸ d)) ?_)
      rw [dbl]
      exact d.mul_left _
  obtain ⟨i,lo,hi,nprime⟩ := composite_term large
  have prime := descending (h+1-i) (by omega)
  rw [show h+1-(h+1-i)=i by omega] at prime
  exact nprime (ps _ prime).1

end AurifPure


/- Each Aurifeuillian half at an odd index at least 21 needs a five unit in
its own binary-rooted component. -/

namespace AurifPure
open TwoSeed

def half (h : ℕ) (upper : Bool) : ℕ :=
  if upper then 1+2^(h+1)*(2^h+1) else term h (h+1)

theorem binary_cap {a e : ℕ} {P F G : Finset ℕ} (ps : ∀p∈P,p.Prime ∧ p≠2)
    (sp : Parts a e P F G) (ev : e%4=2) : mass F ≤ 13/8 := by
  have ah := submass (groups ps sp ev)
  have small : mass {7,13}=16/13 := by norm_num [mass,wt,Finset.prod_insert]
  rw [small] at ah
  have af := submass (Finset.empty_subset F)
  have empty : mass ∅=1 := by simp [mass]
  rw [empty] at af
  obtain ⟨left,right⟩ := identities ps sp
  have prod : ((1+1/(2:ℚ)^a)*mass F)*((1+1/(5:ℚ)^e)*mass G)=2 := by
    rw [left,right,pow_succ (2:ℚ)]; field_simp
  have x : (1:ℚ)≤1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have y : (1:ℚ)≤1+1/(5:ℚ)^e := le_add_of_nonneg_right (by positivity)
  have lx := mul_le_mul_of_nonneg_right x (by linarith : 0 ≤ mass F)
  have ly := mul_le_mul_of_nonneg_right y (by linarith : 0 ≤ mass G)
  simp only [one_mul] at lx ly
  have b := mul_le_mul lx ly (by linarith) (by linarith : 0 ≤ (1+1/(2:ℚ)^a)*mass F)
  rw [prod] at b
  have c := mul_le_mul_of_nonneg_left ah (by linarith : 0 ≤ mass F)
  linarith

theorem pure_size {F : Finset ℕ} {U i : ℕ} (ps : ∀p∈F,0<p)
    (cap : mass F≤13/8) (E : U*up F=2^i*down F) : U≤2^i ∧ 8*2^i≤13*U := by
  have dn := pos_down ps
  have dlo := Nat.mul_le_mul_left U (down_le F)
  rw [E] at dlo
  refine ⟨Nat.le_of_mul_le_mul_right dlo dn,?_⟩
  rw [mass_eq ps] at cap
  have cf := (div_le_div_iff₀ (by exact_mod_cast dn : (0:ℚ)<down F) (by norm_num : (0:ℚ)<8)).mp cap
  have cfn : up F*8≤13*down F := by exact_mod_cast cf
  have z := Nat.mul_le_mul_left U cfn
  rw [←Nat.mul_assoc,E] at z
  apply Nat.le_of_mul_le_mul_right _ dn
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z

theorem pure_half_impossible {F : Finset ℕ} {h i : ℕ} (large : 10≤h)
    (ps : ∀p∈F,p.Prime ∧ p≠2) (cap : mass F≤13/8) (side : Bool) :
    half h side*up F≠2^i*down F := by
  intro E
  obtain ⟨low,high⟩ := pure_size (fun p hp => (ps p hp).1.pos) cap E
  let B := 2^h
  have bl : 8≤B := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤h by omega)
  have base : 2^(2*h)=B^2 := by rw [Nat.mul_comm 2,pow_mul]
  have up_eq : half h true=1+2*B*(B+1) := by change 1+2^(h+1)*(B+1)=_;rw [pow_succ]; change 1+B*2*(B+1)=_;ring
  have lo_eq : half h false=1+2*B*(B-1) := by change 1+2^(h+1)*(B-1)=_;rw [pow_succ]; change 1+B*2*(B-1)=_;ring
  have low_large : B^2<half h false := by
    rw [lo_eq]
    have r := Nat.sub_add_cancel (by omega : 1≤B)
    nlinarith [Nat.mul_le_mul_left (B-1) (show 2≤B by omega)]
  have upper_large : 2*B^2<half h true := by rw [up_eq];nlinarith
  have both (side : Bool) : 13*half h side < 32*B^2 := by
    have blsq := Nat.mul_le_mul_left B bl
    cases side with
    | false => rw [lo_eq]; have sub := Nat.sub_add_cancel (by omega : 1≤B);nlinarith
    | true => rw [up_eq];nlinarith
  have lim : i≤2*h+1 := by
    by_contra! big
    have l := Nat.pow_le_pow_right (by decide : 0<2) (show 2*h+1+1 ≤ i by omega)
    rw [pow_succ,pow_succ,base] at l
    have u := both side
    omega
  cases side with
  | false =>
    have il : 2*h < i := by
      by_contra! hle
      have l := Nat.pow_le_pow_right (by decide : 0<2) hle
      rw [base] at l
      omega
    rw [show i=2*h+1 by omega] at E
    exact no_pure_lower large ps E
  | true =>
    have l := Nat.pow_le_pow_right (by decide : 0<2) lim
    rw [pow_succ,base] at l
    omega

end AurifPure


/- Disjoint obstructed divisors charge distinct units of five. -/

namespace AurifPure
open TwoSeed

theorem charge (L : List ℕ) {R a s : ℕ} {F : Finset ℕ}
    (ps : ∀p∈F,p.Prime ∧ p≠2) (D : L.prod∣R) (E : R*up F=2^a*5^s*down F)
    (blocked : ∀d∈L, ∀T ⊆ F, ∀ i : ℕ, d*up T≠2^i*down T) : L.length ≤ s := by
  induction L generalizing R a s F with
  | nil => simp
  | cons d L ih =>
    obtain ⟨v,hv⟩ := D
    have ed : d*(L.prod*v)*up F=2^a*5^s*down F := by
      simpa only [hv,List.prod_cons,Nat.mul_assoc] using E
    obtain ⟨A,B,X,Y,_,cover,ex,ey,xy⟩ := split F ps d (L.prod*v) (2^a*5^s) ed
    have ax : X∣2^a*5^s := xy ▸ dvd_mul_right X Y
    have ay : Y∣2^a*5^s := xy ▸ dvd_mul_left Y X
    obtain ⟨i,j,rfl⟩ := smooth ax
    obtain ⟨u,w,rfl⟩ := smooth ay
    have eq : 2^(i+u)*5^(j+w)=2^a*5^s := by simpa [pow_add,mul_mul_mul_comm] using xy
    have v5eq := congrArg (fun t : ℕ => t.factorization 5) eq
    simp only [v5] at v5eq
    have sa : A⊆F := cover ▸ Finset.subset_union_left
    have sb : B⊆F := cover ▸ Finset.subset_union_right
    have jp : 0<j := by
      by_contra! zero
      have e0 : j=0 := by omega
      exact blocked d (by simp) A sa i (by simpa [e0] using ex)
    have next := ih (fun q hq => ps q (sb hq)) (dvd_mul_right L.prod v) ey
      (fun t ht S ss k => blocked t (by simp [ht]) S (ss.trans sb) k)
    simp only [List.length_cons]
    omega

theorem half_product (h : ℕ) : half h false*half h true=4^(2*h+1)+1 := by
  let b := 2^h
  have pos : 1≤b := Nat.one_le_pow _ 2 (by decide)
  have sub := Nat.sub_add_cancel pos
  have hx : 4^(2*h+1)=4*b^4 := by
    rw [pow_succ,show 4^(2*h)=(2^2)^(2*h) by norm_num,←pow_mul]
    rw [show 2*(2*h)=h*4 by omega,pow_mul]
    change b^4*4=_;ring
  rw [hx];change (1+2^(h+1)*(b-1))*(1+2^(h+1)*(b+1))=_
  rw [pow_succ];change (1+b*2*(b-1))*(1+b*2*(b+1))=_
  let t := b-1
  change (1+b*2*t)*(1+b*2*(b+1))=_
  have bt : b=t+1 := sub.symm
  rw [bt];ring

end AurifPure


/- Quotients of nested binary sources force independent contributions of five. -/

namespace AurifPure
open TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def UniqueSource (F : Finset ℕ) : Prop :=
  ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q

theorem pure_tail {F : Finset ℕ} {U i M : ℕ} (ps : ∀p∈F,p.Prime ∧ p≠2)
    (E : U*up F=2^i*down F) (uniq : UniqueSource F) (ml : 4 ≤ M)
    (terminal : ∀p∈F, (∃j : ℕ,p+1=2^j) → M ≤ p) :
    mass F  ≤  ((M : ℚ)+1)/(M-3) := by
  classical
  let β (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  have g1 (p : ℕ) (mem : g p∈F) : g p≠1 := (ps _ mem).1.ne_one
  have child (p : ℕ) (pm : p∈F) (non : g p≠1) : g p∈F := by
    obtain ⟨pr,g2,_⟩ := (hg p).2.2.1 non
    exact owns (fun q hq => (ps q hq).1) E pr g2
      (((hg p).1.trans (Finset.dvd_prod_of_mem (fun z => z+1) pm)).mul_left _)
  have dbl (p : ℕ) (pm : p∈F) (gm : g p∈F) : 2*g p ≤ p+1 :=
    two_mul_le (ps _ gm).1 (ps _ gm).2 (ps _ pm).1 (ps _ pm).2 (hg p).1
  have h := path_bound g β F.card F rfl (fun p hp => (ps p hp).1.pos)
    (fun p hp gm => by have z := dbl p hp gm;have m := (ps _ gm).1.two_le;omega)
    (fun p hp q hq gm eq => uniq _ hp _ hq _ gm (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (ps p hp).1.two_le)
    (fun p hp gm => B_step (ps _ gm).1.two_le (dbl p hp gm))
  let L := F.filter (fun p => g p∉F)
  have leaf (p : ℕ) (hp : p∈L) : ∃j : ℕ,p+1=2^j := by
    obtain ⟨pm,ng⟩ := Finset.mem_filter.mp hp
    have g0 : g p=1 := by by_contra gc;exact ng (child p pm gc)
    exact two_pow_of_no_odd_prime (fun c cp c2 dd => by simpa using (hg p).2.1 g0 c cp c2 dd)
  apply h.trans (tail_bound L.card L M rfl ml (fun p hp => terminal _ (Finset.mem_filter.mp hp).1 (leaf p hp)) ?_)
  intro p hp q hq lq
  obtain ⟨u,pu⟩ := leaf p hp
  obtain ⟨v,qv⟩ := leaf q hq
  have exp : u<v := by
    by_contra! le
    have z := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ v by omega)
  rw [pow_succ] at z
  omega

private theorem large_terminal {p d u : ℕ} (large : 1<d) (res : d%3=1)
    (pr : p.Prime) (above : 4^d < p) (eq : p+1=2^u) : 8*4^d-1 ≤ p := by
  have base : 2^(2*d)=4^d := by rw [pow_mul];norm_num
  have g : 2*d < u := by
    by_contra! le
    have z := Nat.pow_le_pow_right (by decide : 0<2) le
    rw [base] at z
    omega
  have up := (Nat.prime_of_pow_sub_one_prime (a:=2) (by omega : u≠1)
    (show (2^u-1).Prime from (show 2^u-1=p by omega) ▸ pr)).2
  have odd := Nat.odd_iff.mp (up.odd_of_ne_two (by omega))
  have ne : u≠2*d+1 := by
    intro e
    have z := up.eq_one_or_self_of_dvd 3 (by omega : 3∣u)
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show 2*d+3 ≤ u by omega)
  rw [pow_add,base] at z
  norm_num at z
  omega

theorem interval_requires_five {F : Finset ℕ} {d q U i : ℕ}
    (ps : ∀p∈F,p.Prime ∧ p≠2) (uniq : UniqueSource F) (cap : mass F ≤ 13/8)
    (large : 1<d) (res : d%3=1) (ql : 3 ≤ q)
    (equation : U*(4^d+1)=(4^d)^q+1) : U*up F≠2^i*down F := by
  intro E
  let x := 4^d
  let t := 2*d*(q-1)
  let y := x^(q-1)
  have x4 : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0<4) (show 1 ≤ d by omega)
  have ylb : x^2 ≤ y := Nat.pow_le_pow_right (by omega) (show 2 ≤ q-1 by omega)
  have yexp : 2^t=y := by simp only [t,y,x,pow_mul];norm_num
  have key : U*(x+1)=x*y+1 := by
    change U*(x+1)=x^q+1 at equation
    rw [show q=(q-1)+1 by omega,pow_succ] at equation
    simpa only [y,Nat.mul_comm] using equation
  obtain ⟨lo,hi⟩ := pure_size (fun p hp => (ps p hp).1.pos) cap E
  have Ul : y<2*U := by
    by_contra! opp
    have z := Nat.mul_le_mul_right (x+1) opp
    have xl := Nat.mul_le_mul_right y x4
    nlinarith only [z,key,xl]
  have Uu : U<y := by
    by_contra! opp
    have z := Nat.mul_le_mul_right (x+1) opp
    nlinarith only [z,key,ylb,x4]
  have it : i=t := by
    rcases lt_trichotomy i t with small|eq|big
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ t by omega)
      rw [pow_succ,yexp] at z;omega
    · exact eq
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show t+1 ≤ i by omega)
      rw [pow_succ,yexp] at z;omega
  rw [it,yexp] at E
  have above (p : ℕ) (pm : p∈F) : x<p := by
    have z := factor_le (fun p hp => (ps p hp).1.pos) E pm
    by_contra! small
    have z1 := Nat.mul_le_mul_left (y-U) small
    have diff := Nat.sub_add_cancel (Nat.le_of_lt Uu)
    nlinarith [show p*((y-U)+U)=p*y by rw [diff],show x*((y-U)+U)=x*y by rw [diff]]
  have baseE : U*up F=2^t*down F := by rw [yexp];exact E
  have tc := pure_tail ps baseE uniq (show 4 ≤ 8*x-1 by omega) (fun p pm w => by
    obtain ⟨j,eq⟩ := w
    exact large_terminal large res (ps p pm).1 (above p pm) eq)
  have dn := pos_down (fun p hp => (ps p hp).1.pos)
  rw [mass_eq (fun p hp => (ps p hp).1.pos)] at tc
  have bottom : 1 ≤ 8*x := by omega
  push_cast [Nat.cast_sub bottom] at tc
  have cap' : up F*(8*x-4)  ≤  down F*(8*x) := by
    have big : 4  ≤  8*x := by omega
    have rr : (4:ℚ) ≤ x := by exact_mod_cast x4
    have z := (div_le_div_iff₀ (by exact_mod_cast dn : 0<(down F:ℚ)) (by linarith)).mp tc
    exact_mod_cast (show ((up F*(8*x-4):ℕ):ℚ)  ≤  ((down F*(8*x):ℕ):ℚ) by
      push_cast [Nat.cast_sub big];linarith)
  have sc := Nat.mul_le_mul_left U cap'
  rw [←Nat.mul_assoc,E] at sc
  have z : y*(8*x-4)  ≤  U*(8*x) := Nat.le_of_mul_le_mul_right (b := U*(8*x))
    (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sc) dn
  have corr := Nat.mul_le_mul_right (x+1) z
  have sub := Nat.sub_add_cancel (by omega : 4 ≤ 8*x)
  have strong := Nat.mul_le_mul_left x ylb
  nlinarith [show y*(8*x-4+4)=y*(8*x) by rw [sub],
    show x*y*(8*x-4+4)=x*y*(8*x) by rw [sub],
    show 8*x*(U*(x+1))=8*x*(x*y+1) by rw [key]]

end AurifPure


/- Count successive source quotients using the prime factors of the binary index. -/

namespace AurifPure
open TwoSeed

private def Good (x : ℕ) := 1 < x ∧ Odd x ∧ x%3=1
private def Leftover (x : ℕ) := x=1 ∨ 1 < x ∧ Odd x ∧ x%3=2

private theorem pack (L : List ℕ) (ok : ∀x∈L,1 < x ∧ Odd x ∧ x%3≠0) :
    ∃T : List ℕ, ∃r : ℕ, (∀x∈T,Good x) ∧ Leftover r ∧ T.prod*r=L.prod ∧
      L.length ≤ 2*T.length+(if r=1 then 0 else 1) := by
  induction L with
  | nil => exact ⟨[],1,by simp,Or.inl rfl,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨T,r,good,left,prod,count⟩ := ih (fun y hy => ok y (by simp [hy]))
    obtain ⟨xl,xo,x3⟩ := ok x (by simp)
    by_cases one : x%3=1
    · exact ⟨x::T,r,by simpa using And.intro (show Good x from ⟨xl,xo,one⟩) good,
        left,by simpa [Nat.mul_assoc] using congrArg (x*·) prod,by simp;omega⟩
    have two : x%3=2 := by omega
    rcases left with rfl|⟨rl,ro,r3⟩
    · refine ⟨T,x,good,Or.inr ⟨xl,xo,two⟩,?_,?_⟩
      · simp only [mul_one] at prod
        simp [prod,Nat.mul_comm]
      · simp at count; simp [show x≠1 by omega];omega
    · refine ⟨(x*r)::T,1,?_,Or.inl rfl,?_,?_⟩
      · simp only [List.forall_mem_cons];refine ⟨⟨by nlinarith,xo.mul ro,?_⟩,good⟩
        rw [Nat.mul_mod,two,r3]
      · simp only [List.prod_cons,mul_one];rw [←prod];ring
      · simp [show r≠1 by omega] at count; simp;omega

private def ratio (d q : ℕ) := (4^(d*q)+1)/(4^d+1)

private theorem ratio_id {d q : ℕ} (odd : Odd q) : ratio d q*(4^d+1)=4^(d*q)+1 := by
  apply Nat.div_mul_cancel
  simpa [pow_mul] using odd.nat_add_dvd_pow_add_pow (x:=4^d) (y:=1)

private def blocked (F : Finset ℕ) (U : ℕ) :=
  ∀ T ⊆ F, ∀ i : ℕ, U*up T≠2^i*down T

private theorem ratios {F : Finset ℕ} (ps : ∀p∈F,p.Prime ∧ p≠2)
    (un : UniqueSource F) (cap : mass F ≤ 13/8) (T : List ℕ) {r d : ℕ}
    (dg : Good d) (good : ∀x∈T,Good x) (left : Leftover r) :
    ∃Z : List ℕ, (∀u∈Z,blocked F u) ∧ Z.prod*(4^d+1)=4^(d*(T.prod*r))+1 ∧
      Z.length = T.length+(if r=1 then 0 else 1) := by
  have step (d q : ℕ) (dg : Good d) (ql : 1 < q) (qo : Odd q) : blocked F (ratio d q) := by
    intro S ss i
    have uniqueS : UniqueSource S := fun x hx y hy c hc => un x (ss hx) y (ss hy) c (ss hc)
    have oddq := Nat.odd_iff.mp qo
    exact interval_requires_five (fun p hp => ps p (ss hp)) uniqueS ((submass ss).trans cap)
      dg.1 dg.2.2 (by omega : 3≤q) (by simpa [pow_mul] using ratio_id (d:=d) qo)
  induction T generalizing d with
  | nil =>
    rcases left with rfl|⟨rl,ro,_⟩
    · exact ⟨[],by simp,by simp,by simp⟩
    · exact ⟨[ratio d r],by simpa using step d r dg rl ro,by simpa using ratio_id (d:=d) ro,
        by simp [show r≠1 by omega]⟩
  | cons x T ih =>
    obtain ⟨xl,xo,x3⟩ := good x (by simp)
    have combined : Good (d*x) := ⟨by have := dg.1;nlinarith,dg.2.1.mul xo,by rw [Nat.mul_mod,dg.2.2,x3]⟩
    obtain ⟨Z,b,prod,len⟩ := ih combined (fun y hy => good y (by simp [hy]))
    refine ⟨ratio d x::Z,by simpa using And.intro (step d x dg xl xo) b,?_,by simp [len];omega⟩
    simp only [List.prod_cons]
    calc ratio d x*Z.prod*(4^d+1) = Z.prod*(ratio d x*(4^d+1)) := by ring
         _ = 4^((d*x)*(T.prod*r))+1 := by rw [ratio_id xo,prod]
         _ = 4^(d*(x*T.prod*r))+1 := by ring_nf

theorem omega_of_balance {k u s : ℕ} {F : Finset ℕ}
    (ko : Odd k) (n3 : ¬3∣k) (ps : ∀p∈F,p.Prime ∧ p≠2) (n5 : 5∉F)
    (un : UniqueSource F) (cap : mass F ≤ 13/8)
    (E : (4^k+1)*up F=2^u*5^(s+1)*down F) :
    k.primeFactorsList.length ≤ 2*s+2 := by
  have oddk := Nat.odd_iff.mp ko
  have k0 : k≠0 := by omega
  have ok (p : ℕ) (hp : p∈k.primeFactorsList) : 1 < p ∧ Odd p ∧ p%3≠0 := by
    obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList k0).mp hp
    exact ⟨pr.one_lt,pr.odd_of_ne_two (by rintro rfl;omega),
      fun eq => n3 ((Nat.dvd_of_mod_eq_zero eq).trans dv)⟩
  obtain ⟨T,r,good,left,prod,count⟩ := pack _ ok
  rw [Nat.prod_primeFactorsList k0] at prod
  cases T with
  | nil => simp only [List.length_nil] at count;split at count <;> omega
  | cons d T =>
    have dg := good d (by simp)
    obtain ⟨Z,b,zprod,zlen⟩ := ratios ps un cap T dg (fun q hq =>good q (by simp [hq])) left
    have prodk : d*(T.prod*r)=k := by simpa only [List.prod_cons,Nat.mul_assoc] using prod
    rw [prodk] at zprod
    have dv : 5∣4^d+1 := by simpa using dg.2.1.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
    have dw : (5::Z).prod∣4^k+1 := by
      obtain ⟨v,hv⟩ := dv
      rw [←zprod,hv,List.prod_cons];exact ⟨v,by ring⟩
    have five : blocked F 5 := by
      intro S ss i eq
      have hit := owns (fun q hq => (ps q (ss hq)).1) eq (by decide : Nat.Prime 5)
        (by decide) (dvd_mul_right 5 _)
      exact n5 (ss hit)
    have charged := charge (5::Z) ps dw E (by simpa only [List.forall_mem_cons,blocked] using And.intro five b)
    simp only [List.length_cons] at count charged
    split at count <;> rename_i rh <;> simp [rh] at zlen <;> omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem odd_index_factor_count {n : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2 < n.factorization 5) (he : n.factorization 5%4=2) (b : Budget n F G) :
    (padicValNat 2 n/2).primeFactorsList.length ≤ 2*units 5 F+2 := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨ps,no5,E⟩ := setup hn hs
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (pm : p∈F) := ps p (sub pm)
  have n5 : 5∉F := fun hh => no5 (sub hh)
  have ne5 (q : ℕ) (qm : q∈F) : q≠5 := fun eq => n5 (eq ▸ qm)
  have cap := binary_cap ps b.partition he
  obtain ⟨_,_,same,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have un : UniqueSource F := fun p hp r hr c hc => same c (PF c hc).1 (PF c hc).2
    (by simpa using ne5 c hc) p (sub hp) r (sub hr)
  have n3 : ¬3∣a/2 := by
    intro three
    have root13 : 13∣2^a+1 := (by decide : 13∣2^6+1).trans (by
      simpa only [Nat.add_comm] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=6) (e:=a) (by omega))
    have seed13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul he)
    exact S_sq ps (hK5 e) E (by decide : Nat.Prime 13) (by decide) (by decide)
      ((mul_dvd_mul root13 seed13).mul_right _)
  obtain ⟨u,j,eq⟩ := b.partition.left
  have v := value (fun q hq => ⟨(PF q hq).1,ne5 q hq⟩) (by decide : Nat.Prime 5)
    (by positivity) (by positivity : 0 < 2^u*5^j) eq
  have seeds := seed_units ps E ha he
  rw [v5,seeds.1] at v
  have base : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  apply omega_of_balance (Nat.odd_iff.mpr (by omega : (a/2)%2=1)) n3 PF n5 un cap
  rw [base,show units 5 F+1=j by omega]
  exact eq

end AurifPure


/- The half containing the seed factor five still needs a distinct marked
supplier after division by that seed factor. -/
namespace AurifPure
open TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem band {h : ℕ} (large : 10 ≤ h) (s : Bool) :
    15*2^(2*h+1)<16*half h s ∧ 32*half h s<35*2^(2*h+1) := by
  let b := 2^h
  have hi : 128 ≤ b := Nat.pow_le_pow_right (by decide : 0<2) (show 7 ≤ h by omega)
  have y : 2^(2*h+1)=2*b^2 := by rw [pow_succ,show 2*h=h*2 by omega,pow_mul];change b^2*2=_;ring
  have bpower : 2^(h+1)=b*2 := by rw [pow_succ]
  have bb := Nat.mul_le_mul_left b hi
  rw [y]
  cases s with
  | false =>
    change _<16*(1+2^(h+1)*(b-1)) ∧ 32*(1+2^(h+1)*(b-1))<_
    rw [bpower];have z := Nat.sub_add_cancel (by omega : 1≤b)
    constructor <;> nlinarith [show b*(b-1+1)=b*b by rw [z]]
  | true =>
    change _<16*(1+2^(h+1)*(b+1)) ∧ 32*(1+2^(h+1)*(b+1))<_
    rw [bpower];constructor <;> nlinarith

theorem reduced_half_impossible {F : Finset ℕ} {h i U : ℕ} (large : 10 ≤ h)
    (ps : ∀p∈F,p.Prime ∧ p≠2) (uniq : UniqueSource F) (n7 : 7∉F) (cap : mass F ≤ 13/8)
    (s : Bool) (div : 5*U=half h s) : U*up F≠2^i*down F := by
  intro E
  obtain ⟨lo,hi⟩ := pure_size (fun p hp => (ps p hp).1.pos) cap E
  obtain ⟨hl,hh⟩ := band large s
  rw [←div] at hl hh
  have ii : i+2=2*h+1 := by
    rcases lt_trichotomy (i+2) (2*h+1) with small|eq|big
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show i+3≤2*h+1 by omega)
      rw [pow_add] at z;norm_num at z;omega
    · exact eq
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show 2*h+1+1 ≤ i+2 by omega)
      rw [pow_succ,pow_add (2:ℕ) i 2] at z;norm_num at z;omega
  have bi : 2^(2*h+1)=4*2^i := by rw [←ii,pow_add];ring
  rw [bi] at hl hh
  have n3 : 3∉F := by
    intro three
    have z := factor_le (fun p hp => (ps p hp).1.pos) E three
    omega
  have bound := pure_tail ps E uniq (M:=31) (by decide) (fun p pm ⟨j,e⟩ => by
    by_contra! bad
    rcases mersenne_small (ps p pm).1 e (by omega) with rfl|rfl|rfl|rfl <;> contradiction)
  norm_num at bound
  have dn := pos_down (fun p hp => (ps p hp).1.pos)
  rw [mass_eq (fun p hp => (ps p hp).1.pos)] at bound
  have z := (div_le_div_iff₀ (by exact_mod_cast dn : 0<(down F:ℚ)) (by norm_num : (0:ℚ)<7)).mp bound
  have nat : up F*7≤8*down F := by exact_mod_cast z
  have sc := Nat.mul_le_mul_left U nat
  rw [←Nat.mul_assoc,E] at sc
  have att : 7*2^i ≤ 8*U := Nat.le_of_mul_le_mul_right (b:=8*U)
    (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sc) dn
  omega

private def primitivePart (p : ℕ) := (4^p+1)/5
private def pieces (p : ℕ) : List ℕ :=
  let x := half (p/2) false
  let y := half (p/2) true
  if 5∣x then [x/5,y] else [x,y/5]

private theorem part_eq {p : ℕ} (po : Odd p) : primitivePart p*5=4^p+1 :=
  Nat.div_mul_cancel (by simpa using po.nat_add_dvd_pow_add_pow (x:=4) (y:=1))

private theorem no_five_part {p : ℕ} (prime : p.Prime) (large : 23 ≤ p) : ¬5∣primitivePart p := by
  intro dv
  have p5 : ¬5∣p := fun f => (by omega : p≠5) ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp f).symm
  have po := prime.odd_of_ne_two (by omega)
  have odd := Nat.odd_iff.mp po
  have d25 : 25∣4^p+1 := by rw [←part_eq po];exact mul_dvd_mul dv (dvd_refl 5)
  have period : (4:ℕ)^p ≡ 4^(p%10) [MOD 25] := by
    calc 4^p = 4^(p%10)*(4^10)^(p/10) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
         _ ≡ 4^(p%10)*1^(p/10) [MOD 25] := (Nat.ModEq.refl _).mul ((by decide : (4:ℕ)^10 ≡ 1 [MOD 25]).pow _)
         _ = _ := by simp
  change 4^p%25=4^(p%10)%25 at period
  have cs : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by omega
  rcases cs with e|e|e|e <;> rw [e] at period <;> norm_num at period <;> omega

private theorem parts_coprime {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (pl : 23 ≤ p)
    (ql : 23 ≤ q) (ne : p≠q) : (primitivePart p).Coprime (primitivePart q) := by
  by_contra nc
  obtain ⟨c,cp,dp,dq⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have first (u : ℕ) (uo : Odd u) : primitivePart u∣4^u+1 := by rw [←part_eq uo];exact dvd_mul_right _ _
  have lift (u : ℕ) (uo : Odd u) (dv : c∣primitivePart u) : c∣16^u-1 := by
    apply (dv.trans (first u uo)).trans
    have pos : 1≤4^u := Nat.one_le_pow _ 4 (by decide)
    have eq : 16^u=(4^u)^2 := by rw [show (16:ℕ)=4^2 by decide,←pow_mul,Nat.mul_comm 2,pow_mul]
    rw [eq];refine ⟨4^u-1,?_⟩
    have sub := Nat.sub_add_cancel pos
    have pow := Nat.sub_add_cancel (Nat.one_le_pow 2 _ (by positivity : 0<4^u))
    nlinarith [show 4^u*(4^u-1+1)=4^u*4^u by rw [sub]]
  have h := Nat.dvd_gcd (lift p (pp.odd_of_ne_two (by omega)) dp) (lift q (qq.odd_of_ne_two (by omega)) dq)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,((Nat.coprime_primes pp qq).mpr ne).gcd_eq_one] at h
  change c∣3*5 at h
  rcases cp.dvd_mul.mp h with c3|c5
  · have eq := (Nat.prime_dvd_prime_iff_eq cp (by decide)).mp c3
    subst c
    have d := dp.trans (first p (pp.odd_of_ne_two (by omega)))
    have m := ((by decide : 4 ≡ 1 [MOD 3]).pow p)
    simp only [one_pow] at m
    change 4^p%3=1 at m
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq cp (by decide)).mp c5
    exact no_five_part pp pl (eq ▸ dp)

private theorem piece_facts {p : ℕ} (pp : p.Prime) (pl : 23 ≤ p) :
    (pieces p).length=2 ∧ (pieces p).prod=primitivePart p ∧
    ∀w∈pieces p, ∃side : Bool, w=half (p/2) side ∨ 5*w=half (p/2) side := by
  have po := pp.odd_of_ne_two (by omega)
  have pod := Nat.odd_iff.mp po
  have pair := half_product (p/2)
  rw [show 2*(p/2)+1=p by omega, ←part_eq po] at pair
  let x := half (p/2) false
  let y := half (p/2) true
  change x*y=primitivePart p*5 at pair
  have divides : 5∣x*y := pair ▸ dvd_mul_left _ _
  let L := if 5∣x then [x/5,y] else [x,y/5]
  change L.length=2 ∧ L.prod=primitivePart p ∧ ∀w∈L,∃side : Bool,w=half (p/2) side ∨ 5*w=half (p/2) side
  by_cases dx : 5∣x
  · have id := Nat.div_mul_cancel dx
    simp only [L,dx,if_true,List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one,
      List.mem_cons,List.mem_nil_iff,or_false,true_and]
    constructor
    · apply Nat.eq_of_mul_eq_mul_right (by decide : 0<5)
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        (show (x/5*5)*y=primitivePart p*5 by rw [id,pair])
    · rintro w (rfl|rfl)
      · exact ⟨false,Or.inr (by simpa only [Nat.mul_comm] using id)⟩
      · exact ⟨true,Or.inl rfl⟩
  · have dy := ((by decide : Nat.Prime 5).dvd_mul.mp divides).resolve_left dx
    have id := Nat.div_mul_cancel dy
    simp only [L,dx,if_false,List.length_cons,List.length_nil,List.prod_cons,List.prod_nil,mul_one,
      List.mem_cons,List.mem_nil_iff,or_false,true_and]
    constructor
    · apply Nat.eq_of_mul_eq_mul_right (by decide : 0<5)
      simpa only [Nat.mul_assoc] using (show x*(y/5*5)=primitivePart p*5 by rw [id,pair])
    · rintro w (rfl|rfl)
      · exact ⟨false,Or.inl rfl⟩
      · exact ⟨true,Or.inr (by simpa only [Nat.mul_comm] using id)⟩

private theorem flat_pieces (L : List ℕ) (all : ∀p∈L,p.Prime ∧ 23 ≤ p) :
    (L.flatMap pieces).length=2*L.length ∧ (L.flatMap pieces).prod=(L.map primitivePart).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨lp,pp,_⟩ := piece_facts (all p (by simp)).1 (all p (by simp)).2
    obtain ⟨lr,pr⟩ := ih (fun q hq => all q (by simp [hq]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.prod_append,List.map_cons,List.prod_cons,
      lp,pp,lr,pr,and_true];omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem distinct_of_balance {F H : Finset ℕ} {k i s : ℕ}
    (ko : Odd k) (ps : ∀p∈F,p.Prime ∧ p≠2) (n5 : 5∉F) (n7 : 7∉F)
    (un : UniqueSource F) (cap : mass F ≤ 13/8) (E : (4^k+1)*up F=2^i*5^(s+1)*down F)
    (good : ∀p∈H,p.Prime ∧ 23 ≤ p ∧ p∣k) : 2*H.card ≤ s := by
  classical
  let L := H.toList.flatMap pieces
  obtain ⟨lc,pc⟩ := flat_pieces H.toList (fun p hp => by
    have t := good p (Finset.mem_toList.mp hp);exact ⟨t.1,t.2.1⟩)
  change L.length=2*H.toList.length at lc
  rw [Finset.length_toList] at lc
  change L.prod=(H.toList.map primitivePart).prod at pc
  rw [Finset.prod_map_toList] at pc
  have parts (p : ℕ) (hp : p∈H) : primitivePart p∣4^k+1 := by
    obtain ⟨pr,lg,d⟩ := good p hp
    have po := pr.odd_of_ne_two (by omega)
    have lift := one_add_pow_dvd_of_odd_mul (z:=4) (mod_of_dvd_odd d (Nat.odd_iff.mp ko))
    apply (show primitivePart p∣4^p+1 by rw [←part_eq po];exact dvd_mul_right _ _).trans
    simpa only [Nat.add_comm] using lift
  have dv := Finset.prod_dvd_of_isRelPrime (t:=H) (s:=primitivePart)
    (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
      (parts_coprime (good p hp).1 (good q hq).1 (good p hp).2.1 (good q hq).2.1 ne)) parts
  have no : Nat.Coprime 5 (∏p∈H,primitivePart p) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (no_five_part (good p hp).1 (good p hp).2.1))
  have div : (5::L).prod∣4^k+1 := by
    rw [List.prod_cons,pc]
    exact no.mul_dvd_of_dvd_of_dvd (by simpa using ko.nat_add_dvd_pow_add_pow (x:=4) (y:=1)) dv
  have cnt := charge (5::L) ps div E (fun w hw T sub v pure => by
    rcases List.mem_cons.mp hw with rfl|mem
    · have hit := owns (fun q hq => (ps q (sub hq)).1) pure (by decide : Nat.Prime 5)
        (by decide) (dvd_mul_right 5 _)
      exact n5 (sub hit)
    · obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp mem
      have gp := good p (Finset.mem_toList.mp pm)
      obtain ⟨side,eq|eq⟩ := (piece_facts gp.1 gp.2.1).2.2 w inside
      · subst w
        exact pure_half_impossible (by omega : 10 ≤ p/2) (fun r hr => ps r (sub hr)) ((submass sub).trans cap)
          side pure
      · exact reduced_half_impossible (by omega : 10 ≤ p/2) (fun r hr => ps r (sub hr))
          (fun p hp q hq c hc => un p (sub hp) q (sub hq) c (sub hc)) (fun mem => n7 (sub mem))
          ((submass sub).trans cap) side eq pure)
  simp only [List.length_cons,lc] at cnt
  omega

theorem large_prime_factor_count {n : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2 < n.factorization 5) (he : n.factorization 5%4=2) (b : Budget n F G) :
    2*((padicValNat 2 n/2).primeFactors.filter (fun p => 23 ≤ p)).card ≤ units 5 F := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  obtain ⟨ps,no5,E⟩ := setup hn hs
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (pm : p∈F) := ps p (sub pm)
  have n5 : 5∉F := fun hh => no5 (sub hh)
  have n7 : 7∉F := fun hh => Finset.disjoint_left.mp b.partition.dis hh (groups ps b.partition he (by simp))
  have ne5 (q : ℕ) (qm : q∈F) : q≠5 := fun eq => n5 (eq ▸ qm)
  obtain ⟨_,_,same,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have un : UniqueSource F := fun p hp r hr c hc => same c (PF c hc).1 (PF c hc).2
    (by simpa using ne5 c hc) p (sub hp) r (sub hr)
  obtain ⟨u,j,eq⟩ := b.partition.left
  have v := value (fun q hq => ⟨(PF q hq).1,ne5 q hq⟩) (by decide : Nat.Prime 5)
    (by positivity) (by positivity : 0 < 2^u*5^j) eq
  have seeds := seed_units ps E ha he
  rw [v5,seeds.1] at v
  have base : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  apply distinct_of_balance (Nat.odd_iff.mpr (by omega : (a/2)%2=1)) PF n5 n7 un (binary_cap ps b.partition he)
  · rw [base,show units 5 F+1=j by omega];exact eq
  · intro p hp
    obtain ⟨prime,lg⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors prime,lg,Nat.dvd_of_mem_primeFactors prime⟩

end AurifPure


namespace AurifPure
open TwoSeed

private theorem limited_product {Q : ℕ} (L : List ℕ) (h : ∀p∈L,p ≤ Q) :
    L.prod ≤ Q^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have first := h p (by simp)
    have rest := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm Q] using Nat.mul_le_mul first rest

theorem effective_bound_with_largest_prime {n S Q : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2 < n.factorization 5) (he : n.factorization 5%4=2) (b : Budget n F G)
    (cost : units 5 F ≤ S) (qpos : 0 < Q)
    (bound : ∀p,p.Prime → p∣padicValNat 2 n/2 → p ≤ Q) :
    padicValNat 2 n ≤ 2*Q^(2*S+2) := by
  let k := padicValNat 2 n/2
  have ha := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have nz : k≠0 := by dsimp [k];omega
  have size := limited_product k.primeFactorsList (fun p hp => by
    obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList nz).mp hp
    exact bound p pr d)
  rw [Nat.prod_primeFactorsList nz] at size
  have lo := odd_index_factor_count hn hs el he b
  change k.primeFactorsList.length ≤ 2*units 5 F+2 at lo
  have z := size.trans (Nat.pow_le_pow_right qpos (show k.primeFactorsList.length ≤ 2*S+2 by omega))
  dsimp [k] at z;omega

end AurifPure

#print axioms AurifPure.odd_index_factor_count
#print axioms AurifPure.large_prime_factor_count
#print axioms AurifPure.effective_bound_with_largest_prime
