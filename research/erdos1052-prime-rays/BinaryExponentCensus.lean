import OneSuccessorClassification
import Mathlib.Algebra.BigOperators.ModEq

/-! At binary exponent at most fifteen, all unitary perfect numbers are
6, 60, 90 or 87360. At exponents sixteen and eighteen the full component
at three is three. At sixteen the Fermat prime 65537 has even exponent.

The increasing-component census starts from the classical unitary product,
in the registered R1 by @adammcarter. Its general soundness theorem is
in our public OneSuccessorClassification.lean. Here explicit prime-factor
hints, divisor menus and independent arithmetic blocks close exponent fourteen.
Each finite calculation is checked by Lean's kernel. -/

/- When one more odd component is available than there are forced bases,
an additional component has a successor supported on the old numerator
and the forced bases. This allows enumeration of divisors in place of
enumeration of a long interval. -/
namespace CompletionChoices
open ComponentCensus

theorem support_count (S : Finset ℕ) (info : Candidate S) :
    (mass S).primeFactors.card ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert x S h ih =>
    have c : Candidate S:=fun y hy=>info y (Finset.mem_insert_of_mem hy)
    have hx:=info x (Finset.mem_insert_self x S)
    have k:=isPrimePow_iff_card_primeFactors_eq_one.mp hx.2.2
    have ps : 0 < mass S:=Finset.prod_pos (fun y hy=>by have := (c y hy).1;omega)
    rw [show mass (insert x S)=x*mass S by simp [mass,h],
      Nat.primeFactors_mul (by omega) ps.ne',Finset.card_insert_of_notMem h]
    have := Finset.card_union_le x.primeFactors (mass S).primeFactors
    have := ih c
    omega

theorem tail_support {S : Finset ℕ} {N D x : ℕ} (info : Candidate S)
    (mem : x∈S) (bal : N*mass S=D*up S) (cop : N.Coprime D)
    (size : S.card≤D.primeFactors.card+1) (unused : x.Coprime D) :
    D.primeFactors=(mass (S.erase x)).primeFactors := by
  let T:=S.erase x
  have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id mem
  have div : D∣mass S:=cop.symm.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right D _)
  have dt : D∣mass T:=unused.symm.dvd_of_dvd_mul_left (mx ▸ div)
  have child : Candidate T:=fun y h=>info y (Finset.mem_of_mem_erase h)
  have pos : 0 < mass T:=Finset.prod_pos (fun y h=>by have :=(child y h).1;omega)
  have sub:=Nat.primeFactors_mono dt pos.ne'
  have count:=Finset.card_erase_add_one mem
  have bound:=support_count T child
  exact Finset.eq_of_subset_of_card_le sub (by
    change (S.erase x).card+1=S.card at count
    dsimp only [T] at bound
    omega)

theorem one_spare_divisor {S : Finset ℕ} {N D x H : ℕ} (info : Candidate S)
    (mem : x∈S) (bal : N*mass S=D*up S) (cop : N.Coprime D)
    (np : 0<N) (dp : 0<D) (bound : x+1≤H)
    (size : S.card≤D.primeFactors.card+1) (unused : x.Coprime D) :
    x+1 ∣ N*D^(Nat.log 2 H+1) := by
  have eq:=tail_support info mem bal cop size unused
  have mx : x*mass (S.erase x)=mass S:=Finset.mul_prod_erase _ id mem
  have Tinfo : Candidate (S.erase x):=fun y m=>info y (Finset.mem_of_mem_erase m)
  have ux : (x+1)*up (S.erase x)=up S:=Finset.mul_prod_erase _ (fun x : ℕ=>x+1) mem
  have posT : 0 < mass (S.erase x):=Finset.prod_pos (fun y m=>by have :=(Tinfo y m).1;omega)
  have sh : x+1∣N*mass (S.erase x):=by
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).symm.dvd_of_dvd_mul_left
    rw [show x*(N*mass (S.erase x))=N*mass S by rw [←mx];ring,bal,←ux]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have pos : 0<N*D^(Nat.log 2 H+1):=Nat.mul_pos np (Nat.pow_pos dp)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.succ_ne_zero _) pos.ne').mp
  intro q qp
  by_cases zero : (x+1).factorization q=0
  · rw [zero];omega
  have proj:=Nat.ordProj_dvd (x+1) q
  by_cases inD : q∣D
  · have exp : (x+1).factorization q≤Nat.log 2 H:=Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left qp.two_le _).trans ((Nat.le_of_dvd (Nat.succ_pos _) proj).trans bound))
    have lift : q^((x+1).factorization q)∣D^(Nat.log 2 H+1):=
      (pow_dvd_pow_of_dvd inD _).trans (pow_dvd_pow D (by omega))
    exact (qp.pow_dvd_iff_le_factorization pos.ne').mp (dvd_mul_of_dvd_right lift _)
  · have out : ¬q∣mass (S.erase x):=fun h=>inD (Nat.dvd_of_mem_primeFactors
      (eq ▸ Nat.mem_primeFactors.mpr ⟨qp,h,posT.ne'⟩))
    have dis:=(qp.coprime_iff_not_dvd.mpr out).pow_left ((x+1).factorization q)
    have inN:=dis.dvd_of_dvd_mul_right (proj.trans sh)
    exact (qp.pow_dvd_iff_le_factorization pos.ne').mp (dvd_mul_of_dvd_left inN _)

abbrev Factors := List (ℕ×ℕ)

def value (fs : Factors) : ℕ := (fs.map fun (p,k)=>p^k).prod

def divisorsThrough : Factors → ℕ → List ℕ
  | [],_ => [1]
  | (p,k)::fs,h => (List.range (min k (Nat.log p h)+1)).flatMap fun e=>
      let u:=p^e
      if u≤h then (divisorsThrough fs (h/u)).map (u*·) else []

theorem divisor_mem {fs : Factors} {d h : ℕ} (pos : 0<d) (le : d≤h)
    (primes : ∀t∈fs,t.1.Prime) (dvd : d∣value fs) : d∈divisorsThrough fs h := by
  induction fs generalizing d h with
  | nil => simpa [divisorsThrough] using Nat.dvd_one.mp dvd
  | cons t fs ih =>
    obtain ⟨p,k⟩:=t
    have pp : p.Prime:=primes _ (List.mem_cons_self ..)
    change d∣p^k*value fs at dvd
    obtain ⟨u,v,hu,hv,eq⟩:=Nat.dvd_mul.mp dvd
    obtain ⟨e,ek,powe⟩:=(Nat.dvd_prime_pow pp).mp hu
    rw [powe] at eq
    have vp : 0<v:=Nat.pos_of_mul_pos_left (eq ▸ pos)
    have up : 0<p^e:=Nat.pow_pos pp.pos
    have ule : p^e≤h :=(Nat.le_mul_of_pos_right _ vp).trans (eq ▸ le)
    have expo : e≤Nat.log p h:=Nat.le_log_of_pow_le pp.one_lt ule
    apply List.mem_flatMap.mpr
    refine ⟨e,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [if_pos ule]
    refine List.mem_map.mpr ⟨v,ih vp ((Nat.le_div_iff_mul_le up).mpr ?_)
      (fun t m=>primes t (List.mem_cons_of_mem _ m)) hv,eq⟩
    rwa [Nat.mul_comm,eq]

def factors (n t : ℕ) : Factors :=
  n.primeFactorsList.dedup.map fun p=>(p,n.factorization p*t)

theorem factor_primes (n t : ℕ) : ∀v∈factors n t,v.1.Prime := by
  intro v h
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
  exact Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp)

theorem value_factors (n t : ℕ) (np : 0<n) : value (factors n t)=n^t := by
  let L:=n.primeFactorsList.dedup
  have ns : L.toFinset=n.primeFactors:=by
    ext p
    exact List.mem_toFinset.trans (List.mem_dedup.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm)
  have nodup : L.Nodup := List.nodup_dedup _
  have prod := List.prod_toFinset (fun p=>p^(n.factorization p*t)) nodup
  rw [ns] at prod
  change ((L.map (fun p=>(p,n.factorization p*t))).map
    (fun (p,k)=>p^k)).prod=n^t
  simp only [List.map_map]
  calc ((L.map fun p=>p^(n.factorization p*t)).prod) = ∏p∈n.primeFactors,p^(n.factorization p*t) := prod.symm
       _ = (∏p∈n.primeFactors,p^n.factorization p)^t := by simp only [pow_mul,Finset.prod_pow]
       _ = n^t := by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self np.ne']

def extra (N D H : ℕ) : List ℕ :=
  (divisorsThrough (factors N 1 ++ factors D (Nat.log 2 H+1)) H).map (·-1)

theorem extra_mem {S : Finset ℕ} {N D x H : ℕ} (info : Candidate S)
    (mem : x∈S) (bal : N*mass S=D*up S) (cop : N.Coprime D)
    (np : 0<N) (dp : 0<D) (bound : x+1≤H)
    (size : S.card≤D.primeFactors.card+1) (unused : x.Coprime D) :
    x∈extra N D H := by
  apply List.mem_map.mpr
  refine ⟨x+1,divisor_mem (Nat.succ_pos _) bound ?_ ?_,by omega⟩
  · intro v h
    exact (List.mem_append.mp h).elim (factor_primes _ _ v) (factor_primes _ _ v)
  · have eq : value (factors N 1 ++ factors D (Nat.log 2 H+1))=N*D^(Nat.log 2 H+1) := by
      rw [value,List.map_append,List.prod_append]
      change value (factors N 1)*value (factors D _)=_
      rw [value_factors _ _ np,value_factors _ _ dp,pow_one]
    rw [eq]
    exact one_spare_divisor info mem bal cop np dp bound size unused

end CompletionChoices

/- The rational balance, cardinality and next-component estimates from the
published threshold-eleven census, exposed for the refined enumeration. -/
namespace CensusEquations
open ComponentCensus
open CompletionChoices (support_count)

theorem positive {S : Finset ℕ} (info : Candidate S) : 0 < mass S :=
  Finset.prod_pos (fun x m=>by have := (info x m).1; omega)

theorem strict_mass {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S) : mass S<up S := by
  exact Finset.prod_lt_prod_of_nonempty (fun x m=>by have := (info x m).1; omega)
    (fun x _=>Nat.lt_succ_self x) ne

theorem shortfall (S : Finset ℕ) (x : ℕ) (small : ∀y∈S,x≤y) :
    (x+1)*up S ≤ (x+1)*mass S + S.card*up S := by
  induction S using Finset.induction_on with
  | empty => simp [up,mass]
  | insert y S absent ih =>
    have childBound:=ih (fun z m=>small z (Finset.mem_insert_of_mem m))
    have xy:=small y (Finset.mem_insert_self y S)
    have first:=Nat.mul_le_mul_left y childBound
    have second:=Nat.mul_le_mul_right (up S) (show x+1≤y+1 by omega)
    simp only [up,mass,Finset.prod_insert absent,Finset.card_insert_of_notMem absent]
    change (x+1)*((y+1)*up S) ≤ (x+1)*(y*mass S)+(S.card+1)*((y+1)*up S)
    nlinarith only [first,second,Nat.zero_le (S.card*up S)]

theorem budget {S : Finset ℕ} (info : Candidate S) {N D : ℕ}
    (np : 0<N) (bal : N*mass S=D*up S) : S.card≤N.factorization 2 := by
  have two : 2^S.card∣up S := by
    rw [up,←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun x m=>even_iff_two_dvd.mp (info x m).2.1.add_one)
  have cop : (mass S).Coprime 2 := Nat.coprime_prod_left_iff.mpr
    (fun x m=>Nat.coprime_two_right.mpr (info x m).2.1)
  have inN : 2^S.card∣N := (cop.pow_right S.card).symm.dvd_of_dvd_mul_right
    (bal ▸ dvd_mul_of_dvd_right two D)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization np.ne').mp inN

theorem next_bound {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S) {N D : ℕ}
    (dp : 0<D) (bal : N*mass S=D*up S) :
    D<N ∧ (S.min' ne+1)*(N-D)≤S.card*N := by
  let x:=S.min' ne
  have short:=shortfall S x (fun y m=>Finset.min'_le S y m)
  have strict:=strict_mass ne info
  have np : D<N := by
    by_contra! h
    have low:=Nat.mul_le_mul_right (mass S) h
    have high:=Nat.mul_lt_mul_of_pos_left strict dp
    omega
  refine ⟨np,?_⟩
  have h:=Nat.mul_le_mul_left D short
  have lifted : (x+1)*N*mass S≤((x+1)*D+S.card*N)*mass S := by
    calc (x+1)*N*mass S = D*((x+1)*up S) := by rw [Nat.mul_assoc,bal]; ring
         _ ≤ _ := h
         _ = ((x+1)*D)*mass S+S.card*(D*up S) := by ring
         _ = _ := by rw [←bal]; ring
  have plain:=Nat.le_of_mul_le_mul_right lifted (positive info)
  change (x+1)*(N-D)≤S.card*N
  rw [Nat.mul_sub_left_distrib]
  omega

theorem choice_mem {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S)
    {N D b lo hi : ℕ} (np : D<N) (bal : N*mass S=D*up S) (dvd : D∣mass S)
    (count : S.card≤b) (low : lo≤S.min' ne) (high : S.min' ne≤hi) :
    S.min' ne∈choices b N D lo hi := by
  let x:=S.min' ne
  have xm : x∈S:=Finset.min'_mem _ _
  have xp:=(info x xm).1
  let T:=S.erase x
  have tc:=Finset.card_erase_add_one xm
  have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id xm
  have ux : (x+1)*up T=up S:=Finset.mul_prod_erase _ (fun y : ℕ=>y+1) xm
  unfold choices
  split
  next one =>
    have empty : T=∅:=Finset.card_eq_zero.mp (by dsimp [T]; omega)
    rw [empty] at mx ux
    simp only [mass,Finset.prod_empty,mul_one] at mx
    simp only [up,Finset.prod_empty,mul_one] at ux
    change x=mass S at mx
    change x+1=up S at ux
    rw [←mx,←ux] at bal
    have step : D=x*(N-D) := by
      have sub : N-D+D=N := by omega
      nlinarith only [bal,congrArg (x*·) sub]
    exact List.mem_singleton.mpr ((Nat.div_eq_of_eq_mul_left (by omega) step).symm)
  next _ =>
    split
    next saturated =>
      obtain ⟨p,k,prime,positiveK,repr⟩:=(isPrimePow_nat_iff x).mp (info x xm).2.2
      have must : p∣D := by
        by_contra bad
        have cop:=prime.coprime_iff_not_dvd.mpr bad
        have dt : D∣mass T:= (cop.pow_left k).symm.dvd_of_dvd_mul_left
          (by rw [repr,mx];exact dvd)
        have it : Candidate T:=fun y m=>info y (Finset.mem_of_mem_erase m)
        have size:= (Finset.card_le_card (Nat.primeFactors_mono dt (positive it).ne')).trans
          (support_count T it)
        change (S.erase x).card+1=S.card at tc
        dsimp [T] at size
        omega
      have pp : p∈D.primeFactorsList.eraseDups := List.mem_eraseDups.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Nat.mem_primeFactors.mpr
          ⟨prime,must,fun z=>by rw [z] at dvd;exact (positive info).ne' (zero_dvd_iff.mp dvd)⟩))
      have limit : k≤Nat.log 2 hi := Nat.le_log_of_pow_le (by decide)
        ((Nat.pow_le_pow_left prime.two_le k).trans (repr ▸ high : p^k≤hi))
      exact List.mem_flatMap.mpr ⟨p,pp,List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),repr⟩⟩
    next _ =>
      exact List.mem_range'.mpr ⟨x-lo,by omega,by simp;omega⟩

theorem reduce_balance {V W X Y : ℕ} (vp : 0<V) (eq : V*X=W*Y) :
    (V/V.gcd W)*X=(W/V.gcd W)*Y := by
  let g:=V.gcd W
  have gp : 0<g:=Nat.gcd_pos_of_pos_left _ vp
  apply Nat.eq_of_mul_eq_mul_left gp
  calc g*(V/g*X)=(V/g*g)*X := by ring
       _ =V*X := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left V W)]
       _ =W*Y := eq
       _ =(W/g*g)*Y := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right V W)]
       _ = _ := by ring

end CensusEquations

/- A composable decision procedure for excluding a fixed binary exponent.
It uses the one-spare-component divisor rule and allows separately checked
subtrees to be reused in the final kernel check. -/
namespace ComponentRefutation
open ComponentCensus CompletionChoices

structure Stage where
  z : ℕ
  lo : ℕ
  N : ℕ
  D : ℕ
deriving DecidableEq

def feasible (s : Stage) : Prop := ∃S : Finset ℕ,
  Candidate S ∧ ((S:Set ℕ).Pairwise Nat.Coprime) ∧ s.z.Coprime (mass S) ∧
  (∀x∈S,s.lo≤x) ∧ 0<s.N ∧ 0<s.D ∧ s.N.Coprime s.D ∧ s.N*mass S=s.D*up S

def advance (s : Stage) (x : ℕ) : Stage :=
  let v:=s.N*x
  let w:=s.D*(x+1)
  let g:=v.gcd w
  ⟨s.z*x,x+1,v/g,w/g⟩

def residues : List ℕ := (List.range 210).filter fun r=>decide
  (r%2=1 ∧ r%3=1 ∧ 0<r%5 ∧ r%5<4 ∧ 0<r%7 ∧ r%7<6)

def wheel (lo hi : ℕ) : List ℕ :=
  (List.range' (lo/210) (hi/210+1-lo/210)).flatMap fun k=>residues.map (210*k+·)

private theorem wheel_mem {S : Finset ℕ} {s : Stage} {x hi : ℕ} (m : x∈S)
    (inf : Candidate S) (initial : s.z.Coprime (mass S)) (bal : s.N*mass S=s.D*up S)
    (small : 105∣s.z) (free : s.N.Coprime 105) (lo : s.lo≤x) (ub : x≤hi) :
    x∈wheel s.lo hi := by
  have rightDiv : x∣mass S:=Finset.dvd_prod_of_mem id m
  have shiftDiv : x+1∣s.N*mass S:=by
    rw [bal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v : ℕ=>v+1) m) _
  have first : (105:ℕ).Coprime x:=(initial.coprime_dvd_left small).coprime_dvd_right rightDiv
  have second : (105:ℕ).Coprime (x+1):=
    (Nat.coprime_mul_iff_right.mpr ⟨free.symm,initial.coprime_dvd_left small⟩).coprime_dvd_right shiftDiv
  have away (p : ℕ) (pp : p.Prime) (inSmall : p∣105) :
      x%p≠0 ∧ (x+1)%p≠0 :=
    ⟨fun e=>(pp.coprime_iff_not_dvd.mp (first.coprime_dvd_left inSmall)) (Nat.dvd_of_mod_eq_zero e),
     fun e=>(pp.coprime_iff_not_dvd.mp (second.coprime_dvd_left inSmall)) (Nat.dvd_of_mod_eq_zero e)⟩
  have h3:=away 3 (by decide) (by decide)
  have h5:=away 5 (by decide) (by decide)
  have h7:=away 7 (by decide) (by decide)
  have odd:=Nat.odd_iff.mp (inf x m).2.1
  have res : x%210∈residues:=List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),
    decide_eq_true (by omega)⟩
  have l : s.lo/210 ≤ x/210:=Nat.div_le_div_right lo
  have u : x/210 ≤ hi/210:=Nat.div_le_div_right ub
  apply List.mem_flatMap.mpr
  refine ⟨x/210,List.mem_range'.mpr ⟨x/210-s.lo/210,by omega,by simp;omega⟩,?_⟩
  exact List.mem_map.mpr ⟨x%210,res,by omega⟩

def menu (s : Stage) (b hi : ℕ) : List ℕ :=
  if b≠1 ∧ b=s.D.primeFactors.card+1 then
    s.D.primeFactorsList.eraseDups.flatMap (fun p=>(List.range (Nat.log p hi+1)).map (p^·)) ++
      extra s.N s.D (hi+1)
  else if b≠1 ∧ b≠s.D.primeFactors.card ∧ 105∣s.z ∧ s.N.Coprime 105 then wheel s.lo hi
  else choices b s.N s.D s.lo hi

def eligible (s t : Stage) (x hi : ℕ) : Bool := decide
  (s.lo≤x ∧ x≤hi ∧ x%2=1 ∧ x.Coprime s.z ∧ t.D.Coprime t.z ∧
   s.D.primeFactors.card≤t.N.factorization 2+(if x.Coprime s.D then 0 else 1) ∧
   x.primeFactors.card=1)

def check (known : Stage → Bool) : ℕ → Stage → Bool
  | 0,s => known s
  | fuel+1,s =>
    if known s then true
    else if s.N=s.D then false
    else if s.N<s.D ∨ ¬s.D.Coprime s.z then true
    else
      let b:=s.N.factorization 2
      if b<s.D.primeFactors.card then true
      else
        let hi:=b*s.N/(s.N-s.D)-1
        if hi<s.lo then true else (menu s b hi).all fun x=>
          let t:=advance s x
          if eligible s t x hi then check known fuel t else true

private theorem menu_mem {S : Finset ℕ} {s : Stage} {b hi : ℕ}
    (ne : S.Nonempty) (inf : Candidate S) (strict : s.D<s.N)
    (bal : s.N*mass S=s.D*up S) (dv : s.D∣mass S) (dp : 0<s.D)
    (cop : s.N.Coprime s.D) (initial : s.z.Coprime (mass S)) (card : S.card≤b)
    (lower : s.lo≤S.min' ne) (upper : S.min' ne≤hi) : S.min' ne∈menu s b hi := by
  unfold menu
  split
  next shape =>
    let x:=S.min' ne
    have mem : x∈S:=Finset.min'_mem _ _
    obtain ⟨p,k,pp,kp,repr⟩:=(isPrimePow_nat_iff x).mp (inf x mem).2.2
    by_cases divides : p∣s.D
    · apply List.mem_append_left
      apply List.mem_flatMap.mpr
      have pm:=Nat.mem_primeFactors.mpr ⟨pp,divides,dp.ne'⟩
      have bound:=Nat.le_log_of_pow_le pp.one_lt (repr ▸ upper : p^k≤hi)
      exact ⟨p,List.mem_eraseDups.mpr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp pm),
        List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),repr⟩⟩
    · apply List.mem_append_right
      have dis : x.Coprime s.D:=repr ▸ (pp.coprime_iff_not_dvd.mpr divides).pow_left k
      exact extra_mem inf mem bal cop (by omega) dp (by omega) (by omega) dis
  next _ =>
    split
    next h => exact wheel_mem (Finset.min'_mem _ _) inf initial bal h.2.2.1 h.2.2.2 lower upper
    next _ => exact CensusEquations.choice_mem ne inf strict bal dv card lower upper

theorem sound (known : Stage → Bool) (prior : ∀s,known s=true → ¬feasible s)
    (fuel : ℕ) (s : Stage) (chk : check known fuel s=true) : ¬feasible s := by
  induction fuel generalizing s with
  | zero => exact prior s chk
  | succ fuel ih =>
    intro feas
    by_cases seen : known s=true
    · exact prior s seen feas
    obtain ⟨S,info,pair,initial,floor,np,dp,cop,bal⟩:=feas
    have ne : S.Nonempty:=by
      by_contra! em
      rw [em] at bal
      simp only [mass,up,Finset.prod_empty,mul_one] at bal
      simp [check,seen,bal] at chk
    obtain ⟨strict,bound⟩:=CensusEquations.next_bound ne info dp bal
    let b:=s.N.factorization 2
    let hi:=b*s.N/(s.N-s.D)-1
    let x:=S.min' ne
    let T:=S.erase x
    let t:=advance s x
    have xm : x∈S:=Finset.min'_mem _ _
    have dv : s.D∣mass S:=cop.symm.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right _ _)
    have dz:=initial.symm.coprime_dvd_left dv
    have size : S.card≤b:=CensusEquations.budget info np bal
    have dc:=(Finset.card_le_card (Nat.primeFactors_mono dv (CensusEquations.positive info).ne')).trans
      (support_count S info)
    have lim:=bound.trans (Nat.mul_le_mul_right s.N size)
    have ud:=(Nat.le_div_iff_mul_le (by omega : 0<s.N-s.D)).mpr lim
    have top : x≤hi:=by dsimp only [x,hi];omega
    have selected:=menu_mem ne info strict bal dv dp cop initial size (floor x xm) top
    have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id xm
    have ux : (x+1)*up T=up S:=Finset.mul_prod_erase _ (fun x : ℕ=>x+1) xm
    have childInfo : Candidate T:=fun y m=>info y (Finset.mem_of_mem_erase m)
    have zFactors:=Nat.coprime_mul_iff_right.mp (mx.symm ▸ initial : s.z.Coprime (x*mass T))
    have xTail : x.Coprime (mass T):=Nat.coprime_prod_right_iff.mpr (fun y m=>
      pair xm (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm)
    have tailCop : t.z.Coprime (mass T):=Nat.coprime_mul_iff_left.mpr ⟨zFactors.2,xTail⟩
    have lower : ∀y∈T,t.lo≤y:=fun y m=>lt_of_le_of_ne (Finset.min'_le S y
      (Finset.mem_of_mem_erase m)) (Finset.ne_of_mem_erase m).symm
    have vx : 0<s.N*x:=Nat.mul_pos np (by have :=(info x xm).1;omega)
    have wy : 0<s.D*(x+1):=Nat.mul_pos dp (Nat.succ_pos _)
    have gp:=Nat.gcd_pos_of_pos_left (s.D*(x+1)) vx
    have nt : 0<t.N:=Nat.div_pos (Nat.le_of_dvd vx (Nat.gcd_dvd_left _ _)) gp
    have dt : 0<t.D:=Nat.div_pos (Nat.le_of_dvd wy (Nat.gcd_dvd_right _ _)) gp
    have ct : t.N.Coprime t.D:=Nat.coprime_div_gcd_div_gcd gp
    have raw : (s.N*x)*mass T=(s.D*(x+1))*up T:=by simpa only [Nat.mul_assoc,mx,ux] using bal
    have bt : t.N*mass T=t.D*up T:=CensusEquations.reduce_balance vx raw
    have td : t.D∣mass T:=ct.symm.dvd_of_dvd_mul_left (bt ▸ dvd_mul_right _ _)
    have newBudget:=CensusEquations.budget childInfo nt bt
    have quick : s.D.primeFactors.card≤t.N.factorization 2+(if x.Coprime s.D then 0 else 1) := by
      split
      next u =>
        have dd : s.D∣mass T:=u.symm.dvd_of_dvd_mul_left (mx ▸ dv)
        have rem:=(Finset.card_le_card (Nat.primeFactors_mono dd (CensusEquations.positive childInfo).ne')).trans
          (support_count T childInfo)
        omega
      next _ =>
        have cnt:=Finset.card_erase_add_one xm
        change (S.erase x).card+1=S.card at cnt
        dsimp only [T] at newBudget
        omega
    have allowed : eligible s t x hi=true:=decide_eq_true ⟨floor x xm,top,Nat.odd_iff.mp (info x xm).2.1,
      zFactors.1.symm,tailCop.symm.coprime_dvd_left td,quick,isPrimePow_iff_card_primeFactors_eq_one.mp (info x xm).2.2⟩
    simp only [check,if_neg seen,if_neg strict.ne',if_neg (show ¬(s.N<s.D ∨ ¬s.D.Coprime s.z) by omega),
      if_neg (show ¬s.N.factorization 2<s.D.primeFactors.card by dsimp [b] at size;omega),
      if_neg (show ¬s.N.factorization 2*s.N/(s.N-s.D)-1<s.lo by change ¬hi<s.lo;have :=floor x xm;omega)] at chk
    have step:=List.all_eq_true.mp chk x selected
    change (if eligible s t x hi=true then check known fuel t else true)=true at step
    rw [if_pos allowed] at step
    exact ih t step ⟨T,childInfo,pair.mono (Finset.erase_subset _ _),tailCop,lower,nt,dt,ct,bt⟩

theorem initial {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (exp : n.factorization 2=a) :
    feasible ⟨1,3,2^(a+1),2^a+1⟩ := by
  obtain ⟨info,pair,_,bal,_⟩:=CensusFamilies.data hn
  rw [exp] at bal
  have ap : 0<a:=exp ▸ CensusFamilies.exponent_pos hn
  have odd : Odd (2^a+1):=Nat.odd_iff.mpr (by have :=dvd_pow_self 2 ap.ne';omega)
  exact ⟨_,info,pair,Nat.coprime_one_left _,
    fun x m=>by have :=(info x m).1;have :=Nat.odd_iff.mp (info x m).2.1;change 3≤x;omega,
    Nat.two_pow_pos _,Nat.succ_pos _,(Nat.coprime_two_left.mpr odd).pow_left _,bal⟩

/-- The menu is complete for any proved bound on the number of components. -/
abbrev completeMenu := @menu_mem

end ComponentRefutation

namespace FourteenRemainder
open ComponentRefutation
set_option maxRecDepth 70000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 100000

def first : Stage := ⟨1365,14,3328,3277⟩
/-- Check all branches outside the simple 3, 5, 7, 13 prefix. -/
theorem outside : check (fun s=>decide (s=first)) 16 ⟨1,3,32768,16385⟩=true := by decide +kernel
end FourteenRemainder

/- Fuelled, kernel-reducible versions of the two trial-division recursions.
The fallback is the original Mathlib function. The computed factor list,
every menu and the entire census have precisely their original meanings. -/
namespace FastCensusArithmetic
open ComponentCensus CompletionChoices ComponentRefutation

def trial (n : ℕ) : ℕ→ℕ→ℕ
  | 0,k=>Nat.minFacAux n k
  | f+1,k=>if n<k*k then n else if k∣n then k else trial n f (k+2)

theorem trial_eq (n f k : ℕ) : trial n f k=Nat.minFacAux n k := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    rw [trial,Nat.minFacAux]
    split <;> rename_i h
    · rfl
    · split <;> first | rfl | exact ih _

def minimum (n : ℕ) := if 2∣n then 2 else trial n 8192 3
theorem minimum_eq (n : ℕ) : minimum n=n.minFac := by simp only [minimum,trial_eq,Nat.minFac]

def extract : ℕ→ℕ→List ℕ
  | 0,n=>n.primeFactorsList
  | f+1,n=> if n<2 then [] else let p:=minimum n; p::extract f (n/p)

theorem extract_eq (f n : ℕ) : extract f n=n.primeFactorsList := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    cases n with
    | zero => simp [extract]
    | succ n =>
      cases n with
      | zero => simp [extract]
      | succ n =>
        rw [extract,if_neg (by omega),minimum_eq]
        dsimp only
        rw [ih,Nat.primeFactorsList]

def pf (n : ℕ) := extract 64 n
theorem pf_eq (n : ℕ) : pf n=n.primeFactorsList:=extract_eq .. 
def count (n : ℕ) := (pf n).toFinset.card
theorem count_eq (n : ℕ) : count n=n.primeFactors.card:=by rw [count,pf_eq];rfl

def twoAux : ℕ→ℕ→ℕ
  | 0,n=>n.factorization 2
  | f+1,n=>if n=0 then 0 else if 2∣n then twoAux f (n/2)+1 else 0

theorem twoAux_eq (f n : ℕ) : twoAux f n=n.factorization 2 := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [twoAux]
    split
    next z => simp [z]
    next nz =>
      split
      next even =>
        have back:=Nat.div_mul_cancel even
        have dp : n/2≠0:=fun h=>nz (by simpa [h] using back.symm)
        calc twoAux f (n/2)+1=(n/2).factorization 2+1:=by rw [ih]
             _ = ((n/2)*2).factorization 2:=by
               rw [Nat.factorization_mul dp (by decide),Finsupp.add_apply]
               rw [Nat.Prime.factorization_self Nat.prime_two]
             _ = n.factorization 2:=congrArg (fun t : ℕ=>t.factorization 2) back
      next odd => exact (Nat.factorization_eq_zero_of_not_dvd odd).symm

def height (n : ℕ) := twoAux 64 n
theorem height_eq (n : ℕ) : height n=n.factorization 2:=twoAux_eq .. 

def powers (n t : ℕ) : Factors :=
  let ps:=pf n
  ps.dedup.map fun p=>(p,ps.count p*t)

theorem powers_eq (n t : ℕ) : powers n t=factors n t := by
  simp only [powers,factors,pf_eq,Nat.primeFactorsList_count_eq]

def choose (s : Stage) (b hi : ℕ) : List ℕ :=
  let k:=count s.D
  if b≠1 ∧ b=k+1 then
    (pf s.D).eraseDups.flatMap (fun p=>(List.range (Nat.log p hi+1)).map (p^·)) ++
    (divisorsThrough (powers s.N 1 ++ powers s.D (Nat.log 2 (hi+1)+1)) (hi+1)).map (·-1)
  else if b≠1 ∧ b≠k ∧ 105∣s.z ∧ s.N.Coprime 105 then wheel s.lo hi
  else if b=1 then [s.D/(s.N-s.D)]
  else if b=k then
    (pf s.D).eraseDups.flatMap (fun p=>(List.range (Nat.log 2 hi+1)).map (p^·))
  else List.range' s.lo (hi+1-s.lo)

theorem choose_eq (s : Stage) (b hi : ℕ) : choose s b hi=menu s b hi := by
  simp only [choose,menu,choices,extra,pf_eq,count_eq,powers_eq]

def valid (s t : Stage) (x hi : ℕ) : Bool := decide
  (s.lo≤x ∧ x≤hi ∧ x%2=1 ∧ x.Coprime s.z ∧ t.D.Coprime t.z ∧
   count s.D≤height t.N+(if x.Coprime s.D then 0 else 1) ∧ count x=1)
theorem valid_eq (s t : Stage) (x hi : ℕ) : valid s t x hi=eligible s t x hi := by
  simp only [valid,eligible,count_eq,height_eq]

def run (known : Stage→Bool) : ℕ→Stage→Bool
  | 0,s=>known s
  | f+1,s=>
    if known s then true else if s.N=s.D then false
    else if s.N<s.D ∨ ¬s.D.Coprime s.z then true else
      let b:=height s.N
      if b<count s.D then true else
        let hi:=b*s.N/(s.N-s.D)-1
        if hi<s.lo then true else (choose s b hi).all fun x=>
          let t:=advance s x
          if valid s t x hi then run known f t else true

theorem run_eq (known : Stage→Bool) (f : ℕ) (s : Stage) :
    run known f s=check known f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih => simp only [run,check,count_eq,choose_eq,valid_eq,height_eq,ih]

theorem sound (known : Stage→Bool) (prior : ∀s,known s=true → ¬feasible s)
    (f : ℕ) (s : Stage) (h : run known f s=true) : ¬feasible s :=
  ComponentRefutation.sound known prior f s ((run_eq known f s) ▸ h)

end FastCensusArithmetic

/- After the chosen components have used the entire available factor of
three, each remaining component is one modulo three. The exact balance
then fixes the parity of their number. -/
namespace CensusParity
open ComponentCensus ComponentRefutation FastCensusArithmetic

theorem pow_two_mod_three (k : ℕ) : 2^k%3=(if k%2=0 then 1 else 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

theorem card_residue {s : Stage} {S : Finset ℕ} (initial : s.z.Coprime (mass S))
    (bal : s.N*mass S=s.D*up S) (three : 3∣s.z) (unused : ¬3∣s.N) :
    s.N%3=(s.D%3*(if S.card%2=0 then 1 else 2))%3 := by
  have dis : (3:ℕ).Coprime (mass S):=initial.coprime_dvd_left three
  have noShift : (3:ℕ).Coprime (s.N*mass S):=
    Nat.coprime_mul_iff_right.mpr ⟨Nat.prime_three.coprime_iff_not_dvd.mpr unused,dis⟩
  have residue (x : ℕ) (m : x∈S) : x ≡ 1 [MOD 3] := by
    have dv : x∣mass S:=Finset.dvd_prod_of_mem id m
    have sh : x+1∣s.N*mass S:=bal ▸ dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun y:ℕ=>y+1) m) _
    have nz:=Nat.prime_three.coprime_iff_not_dvd.mp (dis.coprime_dvd_right dv)
    have ns:=Nat.prime_three.coprime_iff_not_dvd.mp (noShift.coprime_dvd_right sh)
    change x%3=1
    omega
  have first : mass S ≡ 1 [MOD 3]:=Nat.ModEq.prod_one residue
  have last : up S ≡ 2^S.card [MOD 3]:=by
    simpa only [up,Finset.prod_const] using
      (Nat.ModEq.prod (f:=fun y:ℕ=>y+1) (g:=fun _=>2) fun x m=>(residue x m).add_right 1)
  have eq : s.N*1 ≡ s.D*(2^S.card) [MOD 3]:=
    (first.mul_left s.N).symm.trans (bal ▸ last.mul_left s.D)
  change (s.N*1)%3=(s.D*(2^S.card))%3 at eq
  rwa [mul_one,Nat.mul_mod,pow_two_mod_three] at eq

def budget (s : Stage) : ℕ :=
  let b:=height s.N
  if 3∣s.z ∧ ¬3∣s.N ∧ s.N%3≠(s.D%3*(if b%2=0 then 1 else 2))%3 then b-1 else b

theorem card_le {s : Stage} {S : Finset ℕ} (info : Candidate S)
    (initial : s.z.Coprime (mass S)) (np : 0<s.N) (bal : s.N*mass S=s.D*up S) :
    S.card≤budget s := by
  have small:=CensusEquations.budget info np bal
  rw [←height_eq] at small
  dsimp only [budget]
  by_cases h : 3∣s.z ∧ ¬3∣s.N ∧ s.N%3≠(s.D%3*(if height s.N%2=0 then 1 else 2))%3
  · rw [if_pos h]
    have ne : S.card≠height s.N:=fun e=>h.2.2 (e ▸ card_residue initial bal h.1 h.2.1)
    omega
  · rw [if_neg h];exact small

end CensusParity

/- Classify completions with a prescribed list of allowed odd products.
The parity constraint reduces the cardinality before constructing a
menu. A final remaining component is tested by its linear equation. -/
namespace CensusTraversal
open ComponentRefutation ComponentCensus CompletionChoices

def outside (ends : List ℕ) (s : Stage) : Prop := ∃S : Finset ℕ,
  Candidate S ∧ ((S:Set ℕ).Pairwise Nat.Coprime) ∧ s.z.Coprime (mass S) ∧
  (∀x∈S,s.lo≤x) ∧ 0<s.N ∧ 0<s.D ∧ s.N.Coprime s.D ∧
  s.N*mass S=s.D*up S ∧ s.z*mass S∉ends

theorem nil_iff (s : Stage) : outside [] s ↔ feasible s := by
  simp only [outside,feasible,List.not_mem_nil,not_false_eq_true,and_true]

def lastDead (ends : List ℕ) (s : Stage) : Bool :=
  let u:=s.D/(s.N-s.D)
  decide (s.N*u≠s.D*(u+1) ∨ u<s.lo ∨ u%2≠1 ∨ ¬u.Coprime s.z ∨
    s.z*u∈ends ∨ u.primeFactors.card≠1)

private theorem last_live {ends : List ℕ} {s : Stage} {S : Finset ℕ}
    (ne : S.Nonempty) (one : S.card≤1) (info : Candidate S)
    (initial : s.z.Coprime (mass S)) (floor : ∀x∈S,s.lo≤x) (strict : s.D<s.N)
    (bal : s.N*mass S=s.D*up S) (out : s.z*mass S∉ends) : lastDead ends s=false := by
  obtain ⟨x,eq⟩:=Finset.card_eq_one.mp (le_antisymm one (Finset.card_pos.mpr ne))
  subst S
  have mem:=Finset.mem_singleton_self x
  have hx:=info x mem
  have low:=floor x mem
  simp only [mass,up,Finset.prod_singleton] at initial bal out
  have h : x*(s.N-s.D)=s.D:=by
    rw [Nat.mul_sub_left_distrib,Nat.mul_comm x s.N,Nat.mul_comm x s.D]
    rw [Nat.mul_add,mul_one] at bal
    omega
  have quotient : s.D/(s.N-s.D)=x:=by
    conv_lhs => lhs;rw [←h]
    exact Nat.mul_div_cancel x (by omega)
  unfold lastDead
  dsimp only
  rw [quotient]
  apply decide_eq_false
  rintro (bad|bad|bad|bad|bad|bad)
  · exact bad bal
  · exact (not_lt.mpr low) bad
  · exact bad (Nat.odd_iff.mp hx.2.1)
  · exact bad initial.symm
  · exact out bad
  · exact bad (isPrimePow_iff_card_primeFactors_eq_one.mp hx.2.2)

def certify (ends : List ℕ) (known : Stage→Bool) : ℕ→Stage→Bool
  | 0,s=>known s
  | f+1,s=>
    if known s then true else if s.N=s.D then decide (s.z∈ends)
    else if s.N<s.D ∨ ¬s.D.Coprime s.z then true else
      let b:=CensusParity.budget s
      if b=0 then true else if b=1 then lastDead ends s else
        let hi:=b*s.N/(s.N-s.D)-1
        if hi<s.lo ∨ b<s.D.primeFactors.card then true else
          (menu s b hi).all fun x=>
            let t:=advance s x
            if eligible s t x hi then certify ends known f t else true

theorem sound (ends : List ℕ) (known : Stage→Bool)
    (prior : ∀s,known s=true → ¬outside ends s)
    (fuel : ℕ) (s : Stage) (chk : certify ends known fuel s=true) : ¬outside ends s := by
  induction fuel generalizing s with
  | zero => exact prior s chk
  | succ fuel ih =>
    intro actual
    by_cases seen : known s=true
    · exact prior s seen actual
    obtain ⟨S,info,pair,initial,floor,np,dp,cop,bal,out⟩:=actual
    have ne : S.Nonempty:=by
      by_contra! em
      rw [em] at bal out
      simp only [mass,up,Finset.prod_empty,mul_one] at bal out
      simp [certify,seen,bal,out] at chk
    obtain ⟨strict,bound⟩:=CensusEquations.next_bound ne info dp bal
    let b:=CensusParity.budget s
    let hi:=b*s.N/(s.N-s.D)-1
    let x:=S.min' ne
    let T:=S.erase x
    let t:=advance s x
    have xm : x∈S:=Finset.min'_mem _ _
    have dv : s.D∣mass S:=cop.symm.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right _ _)
    have dz:=initial.symm.coprime_dvd_left dv
    have size : S.card≤b:=CensusParity.card_le info initial np bal
    have dc:=(Finset.card_le_card (Nat.primeFactors_mono dv (CensusEquations.positive info).ne')).trans
      (support_count S info)
    have lim:=bound.trans (Nat.mul_le_mul_right s.N size)
    have ud:=(Nat.le_div_iff_mul_le (by omega : 0<s.N-s.D)).mpr lim
    have top : x≤hi:=by dsimp only [x,hi];omega
    have nonzero : b≠0:=by have :=Finset.card_pos.mpr ne;omega
    have stop : ¬(s.N<s.D ∨ ¬s.D.Coprime s.z):=by omega
    by_cases one : b=1
    · have alive:=last_live ne (one ▸ size) info initial floor strict bal out
      simp only [certify,if_neg seen,if_neg strict.ne',if_neg stop] at chk
      change (if b=0 then _ else if b=1 then _ else _)=true at chk
      rw [if_neg nonzero,if_pos one,alive] at chk
      contradiction
    have selected:=completeMenu ne info strict bal dv dp cop initial size (floor x xm) top
    have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id xm
    have ux : (x+1)*up T=up S:=Finset.mul_prod_erase _ (fun x : ℕ=>x+1) xm
    have childInfo : Candidate T:=fun y m=>info y (Finset.mem_of_mem_erase m)
    have zFactors:=Nat.coprime_mul_iff_right.mp (mx.symm ▸ initial : s.z.Coprime (x*mass T))
    have xTail : x.Coprime (mass T):=Nat.coprime_prod_right_iff.mpr (fun y m=>
      pair xm (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm)
    have tailCop : t.z.Coprime (mass T):=Nat.coprime_mul_iff_left.mpr ⟨zFactors.2,xTail⟩
    have lower : ∀y∈T,t.lo≤y:=fun y m=>lt_of_le_of_ne (Finset.min'_le S y
      (Finset.mem_of_mem_erase m)) (Finset.ne_of_mem_erase m).symm
    have vx : 0<s.N*x:=Nat.mul_pos np (by have :=(info x xm).1;omega)
    have wy : 0<s.D*(x+1):=Nat.mul_pos dp (Nat.succ_pos _)
    have gp:=Nat.gcd_pos_of_pos_left (s.D*(x+1)) vx
    have nt : 0<t.N:=Nat.div_pos (Nat.le_of_dvd vx (Nat.gcd_dvd_left _ _)) gp
    have dt : 0<t.D:=Nat.div_pos (Nat.le_of_dvd wy (Nat.gcd_dvd_right _ _)) gp
    have ct : t.N.Coprime t.D:=Nat.coprime_div_gcd_div_gcd gp
    have raw : (s.N*x)*mass T=(s.D*(x+1))*up T:=by simpa only [Nat.mul_assoc,mx,ux] using bal
    have bt : t.N*mass T=t.D*up T:=CensusEquations.reduce_balance vx raw
    have td : t.D∣mass T:=ct.symm.dvd_of_dvd_mul_left (bt ▸ dvd_mul_right _ _)
    have cb:=CensusEquations.budget childInfo nt bt
    have quick : s.D.primeFactors.card≤t.N.factorization 2+(if x.Coprime s.D then 0 else 1) := by
      split
      next u =>
        have dd : s.D∣mass T:=u.symm.dvd_of_dvd_mul_left (mx ▸ dv)
        have rem:=(Finset.card_le_card (Nat.primeFactors_mono dd (CensusEquations.positive childInfo).ne')).trans
          (support_count T childInfo)
        omega
      next _ =>
        have cnt:=Finset.card_erase_add_one xm
        change (S.erase x).card+1=S.card at cnt
        dsimp only [T] at cb
        omega
    have allowed : eligible s t x hi=true:=decide_eq_true ⟨floor x xm,top,Nat.odd_iff.mp (info x xm).2.1,
      zFactors.1.symm,tailCop.symm.coprime_dvd_left td,quick,isPrimePow_iff_card_primeFactors_eq_one.mp (info x xm).2.2⟩
    have range : ¬(hi<s.lo ∨ b<s.D.primeFactors.card):=by have :=floor x xm;omega
    simp only [certify,if_neg seen,if_neg strict.ne',if_neg stop] at chk
    change (if b=0 then _ else if b=1 then _ else if hi<s.lo ∨ b<s.D.primeFactors.card then _ else _)=true at chk
    rw [if_neg nonzero,if_neg one,if_neg range] at chk
    have step:=List.all_eq_true.mp chk x selected
    change (if eligible s t x hi=true then certify ends known fuel t else true)=true at step
    rw [if_pos allowed] at step
    have same : t.z*mass T=s.z*mass S:=by change s.z*x*mass T=_;rw [Nat.mul_assoc,mx]
    exact ih t step ⟨T,childInfo,pair.mono (Finset.erase_subset _ _),tailCop,lower,nt,dt,ct,bt,same ▸ out⟩

theorem excluded (known : Stage→Bool) (prior : ∀s,known s=true → ¬feasible s)
    (fuel : ℕ) (s : Stage) (chk : certify [] known fuel s=true) : ¬feasible s :=
  fun h=>sound [] known (fun t hit v=>prior t hit ((nil_iff t).mp v)) fuel s chk ((nil_iff s).mpr h)

end CensusTraversal

/- Kernel evaluation of the census. The Euclidean algorithm uses a
structural counter. The known large residual primes use ordinary proved
primality certificates. Each operation agrees with the original one. -/
namespace CensusHints
open ComponentCensus ComponentRefutation CompletionChoices CensusTraversal

def euclid : ℕ→ℕ→ℕ→ℕ
  | 0,m,n=>m.gcd n
  | f+1,m,n=>if m=0 then n else euclid f (n%m) m

theorem euclid_eq (f m n : ℕ) : euclid f m n=m.gcd n := by
  induction f generalizing m n with
  | zero => rfl
  | succ f ih => rw [euclid,Nat.gcd];split <;> first | rfl | exact ih _ _

def cop (m n : ℕ) := euclid 96 m n=1
instance (m n : ℕ) : Decidable (cop m n) := inferInstanceAs (Decidable (euclid 96 m n=1))
theorem cop_eq (m n : ℕ) : cop m n=m.Coprime n := by rw [cop,euclid_eq]

def hints : List ℕ := [41761,65537,353641,81523681,1824841,139921,106261,100801,85201]
theorem hint_prime {n : ℕ} (h : n∈hints) : n.Prime := by
  simp only [hints,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1

def splitSmall (n : ℕ) := if 2∣n then 2 else FastCensusArithmetic.trial n 64 3
theorem splitSmall_eq (n : ℕ) : splitSmall n=n.minFac:=by
  simp only [splitSmall,FastCensusArithmetic.trial_eq,Nat.minFac]

def chain : ℕ→ℕ→List ℕ
  | 0,n=>n.primeFactorsList
  | f+1,n=>if 40000<n ∧ n∈hints then [n] else if n<2 then [] else
    let p:=splitSmall n
    p::chain f (n/p)

theorem chain_eq (f n : ℕ) : chain f n=n.primeFactorsList := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [chain]
    by_cases h : 40000<n ∧ n∈hints
    · rw [if_pos h,Nat.primeFactorsList_prime (hint_prime h.2)]
    · rw [if_neg h]
      cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ n =>
          rw [if_neg (by omega),splitSmall_eq]
          dsimp only
          rw [ih,Nat.primeFactorsList]

def pf (n : ℕ) := chain 64 n
theorem pf_eq (n : ℕ) : pf n=n.primeFactorsList:=chain_eq .. 
def count (n : ℕ) := (pf n).toFinset.card
theorem count_eq (n : ℕ) : count n=n.primeFactors.card:=by rw [count,pf_eq];rfl
def powers (n t : ℕ) : Factors :=
  let ps:=pf n
  ps.dedup.map fun p=>(p,ps.count p*t)
theorem powers_eq (n t : ℕ) : powers n t=factors n t:=by
  simp only [powers,factors,pf_eq,Nat.primeFactorsList_count_eq]

def nextStage (s : Stage) (x : ℕ) : Stage :=
  let v:=s.N*x
  let w:=s.D*(x+1)
  let g:=euclid 96 v w
  ⟨s.z*x,x+1,v/g,w/g⟩
theorem next_eq (s : Stage) (x : ℕ) : nextStage s x=advance s x:=by
  simp only [nextStage,advance,euclid_eq]

def candidates (s : Stage) (b k hi : ℕ) : List ℕ :=
  if b≠1 ∧ b=k+1 then
    (pf s.D).eraseDups.flatMap (fun p=>(List.range (Nat.log p hi+1)).map (p^·)) ++
    (divisorsThrough (powers s.N 1 ++ powers s.D (Nat.log 2 (hi+1)+1)) (hi+1)).map (·-1)
  else if b≠1 ∧ b≠k ∧ 105∣s.z ∧ cop s.N 105 then wheel s.lo hi
  else if b=1 then [s.D/(s.N-s.D)]
  else if b=k then (pf s.D).eraseDups.flatMap (fun p=>(List.range (Nat.log 2 hi+1)).map (p^·))
  else List.range' s.lo (hi+1-s.lo)

theorem candidates_eq (s : Stage) (b hi : ℕ) : candidates s b (count s.D) hi=menu s b hi:=by
  simp only [candidates,menu,choices,extra,pf_eq,count_eq,powers_eq,cop_eq]

def valid (s t : Stage) (k x hi : ℕ) : Bool := decide
  (s.lo≤x ∧ x≤hi ∧ x%2=1 ∧ cop x s.z ∧ cop t.D t.z ∧
   k≤FastCensusArithmetic.height t.N+(if cop x s.D then 0 else 1) ∧ count x=1)
theorem valid_eq (s t : Stage) (x hi : ℕ) : valid s t (count s.D) x hi=eligible s t x hi:=by
  simp only [valid,eligible,cop_eq,count_eq,FastCensusArithmetic.height_eq]

def run (ends : List ℕ) (known : Stage→Bool) : ℕ→Stage→Bool
  | 0,s=>known s
  | f+1,s=>
    if known s then true else if s.N=s.D then decide (s.z∈ends)
    else if s.N<s.D ∨ ¬cop s.D s.z then true else
      let b:=CensusParity.budget s
      if b=0 then true else if b=1 then lastDead ends s else
        let hi:=b*s.N/(s.N-s.D)-1
        let k:=count s.D
        if hi<s.lo ∨ b<k then true else (candidates s b k hi).all fun x=>
          let t:=nextStage s x
          if valid s t k x hi then run ends known f t else true

theorem agrees (ends : List ℕ) (known : Stage→Bool) (f : ℕ) (s : Stage) :
    run ends known f s=certify ends known f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    simp only [run,certify,cop_eq,next_eq,valid_eq,candidates_eq,ih]
    simp only [count_eq]

theorem excluded (known : Stage→Bool) (prior : ∀s,known s=true → ¬feasible s)
    (f : ℕ) (s : Stage) (h : run [] known f s=true) : ¬feasible s :=
  CensusTraversal.excluded known prior f s ((agrees [] known f s) ▸ h)

end CensusHints

/- Check the repeating residue menu in independent blocks. The block
bound only affects the size of each kernel calculation. -/
namespace CensusWheelBlocks
open ComponentRefutation CensusHints

def block (f : ℕ→Bool) (w j : ℕ) : Bool :=
  (List.range' (w*j) w).all (fun k=>residues.all (fun r=>f (210*k+r)))

theorem cover (f : ℕ→Bool) (lo hi stride blocks : ℕ) (pos : 0<stride)
    (enough : hi/210/stride<blocks) (all : ∀j,j<blocks → block f stride j=true) :
    (wheel lo hi).all f=true := by
  apply List.all_eq_true.mpr
  intro x mem
  obtain ⟨k,km,values⟩:=List.mem_flatMap.mp mem
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp values
  obtain ⟨i,ir,eq⟩:=List.mem_range'.mp km
  have cap : k≤hi/210:=by simp at eq;omega
  have smaller : k/stride≤hi/210/stride:=Nat.div_le_div_right cap
  have jcap:=smaller.trans_lt enough
  have result:=all (k/stride) jcap
  obtain ⟨modlt,repr⟩:=And.intro (Nat.mod_lt k pos) (Nat.mod_add_div k stride)
  have member : k∈List.range' (stride*(k/stride)) stride:=by
    apply List.mem_range'.mpr
    exact ⟨k%stride,modlt,by simp;omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp result k member) r rm

end CensusWheelBlocks

/- A fixed-exponent subtree with all odd components unrestricted above the prefix. -/
namespace Census14Case157
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨214305,158,261248,258883⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Case157

/- A fixed-exponent subtree with all odd components unrestricted above the prefix. -/
namespace Census14Case1681
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨153735855,1682,46852832,46851269⟩
theorem excluded : ¬feasible stage :=
  CensusTraversal.excluded (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Case1681

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_121_157
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨25930905,158,15805504,15791863⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_121_157

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_121_241
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨39804765,242,200512,199897⟩
theorem excluded : ¬feasible stage :=
  CensusTraversal.excluded (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_121_241

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_1681
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨167503245,1682,102097216,101970409⟩
theorem excluded : ¬feasible stage :=
  CensusHints.excluded (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_1681

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_661
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨65865345,662,40146496,40133419⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_661

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_673
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨67061085,674,40875328,40860913⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_673

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_733
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨73039785,734,44519488,44498383⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_733

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_757
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨75431265,758,45977152,45953371⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_757

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_877
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨87388665,878,53265472,53228311⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_877

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_961_1681
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨160970618445,1682,3773670176,3772905133⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_961_1681

/- A checked part of the complete census at binary exponent fourteen. -/
namespace Census14Cut_73_961_2293
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def stage : Stage := ⟨219575031585,2294,166049888,165989881⟩
theorem excluded : ¬feasible stage :=
  sound (fun _=>false) (by simp) 12 stage (by decide +kernel)
end Census14Cut_73_961_2293

/- The steps of this fixed-exponent census are checked at their exact numeric states. -/
namespace ResolvedCensus613
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def s0 : Stage := ⟨400272868905,6554,121987921952,121981222711⟩
theorem deads0 : ¬feasible s0 := CensusHints.excluded (fun _=>false) (by simp) 7 s0 (by decide +kernel)

def s1 : Stage := ⟨1387608540045,22718,422890221728,422821089037⟩
theorem deads1 : ¬feasible s1 := CensusHints.excluded (fun _=>false) (by simp) 7 s1 (by decide +kernel)

def s2 : Stage := ⟨1559860865745,25538,475386168608,475306143667⟩
theorem deads2 : ¬feasible s2 := CensusHints.excluded (fun _=>false) (by simp) 7 s2 (by decide +kernel)

def s3 : Stage := ⟨61082385,614,37231168,37223443⟩
private def kidss3 : List Stage := [s0,s1,s2]
private theorem prevs3 (s : Stage) (ok : decide (s∈kidss3)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads0
  · exact deads1
  · exact deads2
private def entry (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s3 x
  if CensusHints.valid s3 t 4 x 28916 then CensusHints.run [] (fun s=>decide (s∈kidss3)) 7 t else true
private theorem menu_eq : CensusHints.run [] (fun s=>decide (s∈kidss3)) 8 s3=(wheel 614 28916).all entry := by rfl
private theorem block0 : CensusWheelBlocks.block entry 4 0=true := by decide +kernel
private theorem block1 : CensusWheelBlocks.block entry 4 1=true := by decide +kernel
private theorem block2 : CensusWheelBlocks.block entry 4 2=true := by decide +kernel
private theorem block3 : CensusWheelBlocks.block entry 4 3=true := by decide +kernel
private theorem block4 : CensusWheelBlocks.block entry 4 4=true := by decide +kernel
private theorem block5 : CensusWheelBlocks.block entry 4 5=true := by decide +kernel
private theorem block6 : CensusWheelBlocks.block entry 4 6=true := by decide +kernel
private theorem block7 : CensusWheelBlocks.block entry 4 7=true := by decide +kernel
private theorem block8 : CensusWheelBlocks.block entry 4 8=true := by decide +kernel
private theorem block9 : CensusWheelBlocks.block entry 4 9=true := by decide +kernel
private theorem block10 : CensusWheelBlocks.block entry 4 10=true := by decide +kernel
private theorem block11 : CensusWheelBlocks.block entry 4 11=true := by decide +kernel
private theorem block12 : CensusWheelBlocks.block entry 4 12=true := by decide +kernel
private theorem block13 : CensusWheelBlocks.block entry 4 13=true := by decide +kernel
private theorem block14 : CensusWheelBlocks.block entry 4 14=true := by decide +kernel
private theorem block15 : CensusWheelBlocks.block entry 4 15=true := by decide +kernel
private theorem block16 : CensusWheelBlocks.block entry 4 16=true := by decide +kernel
private theorem block17 : CensusWheelBlocks.block entry 4 17=true := by decide +kernel
private theorem block18 : CensusWheelBlocks.block entry 4 18=true := by decide +kernel
private theorem block19 : CensusWheelBlocks.block entry 4 19=true := by decide +kernel
private theorem block20 : CensusWheelBlocks.block entry 4 20=true := by decide +kernel
private theorem block21 : CensusWheelBlocks.block entry 4 21=true := by decide +kernel
private theorem block22 : CensusWheelBlocks.block entry 4 22=true := by decide +kernel
private theorem block23 : CensusWheelBlocks.block entry 4 23=true := by decide +kernel
private theorem block24 : CensusWheelBlocks.block entry 4 24=true := by decide +kernel
private theorem block25 : CensusWheelBlocks.block entry 4 25=true := by decide +kernel
private theorem block26 : CensusWheelBlocks.block entry 4 26=true := by decide +kernel
private theorem block27 : CensusWheelBlocks.block entry 4 27=true := by decide +kernel
private theorem block28 : CensusWheelBlocks.block entry 4 28=true := by decide +kernel
private theorem block29 : CensusWheelBlocks.block entry 4 29=true := by decide +kernel
private theorem block30 : CensusWheelBlocks.block entry 4 30=true := by decide +kernel
private theorem block31 : CensusWheelBlocks.block entry 4 31=true := by decide +kernel
private theorem block32 : CensusWheelBlocks.block entry 4 32=true := by decide +kernel
private theorem block33 : CensusWheelBlocks.block entry 4 33=true := by decide +kernel
private theorem block34 : CensusWheelBlocks.block entry 4 34=true := by decide +kernel
theorem deads3 : ¬feasible s3 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss3)) prevs3 8
  rw [menu_eq]
  apply CensusWheelBlocks.cover entry 614 28916 4 35 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34

theorem excluded : ¬feasible s3 := deads3
end ResolvedCensus613

/- The steps of this fixed-exponent census are checked at their exact numeric states. -/
namespace ResolvedCensusFourteen
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def s0 : Stage := ⟨1468254028605,25538,447467894432,447438031009⟩
theorem deads0 : ¬feasible s0 := CensusHints.excluded (fun _=>false) (by simp) 7 s0 (by decide +kernel)

def s1 : Stage := ⟨2046425407845,35594,47974808096,47971075609⟩
theorem deads1 : ¬feasible s1 := CensusHints.excluded (fun _=>false) (by simp) 7 s1 (by decide +kernel)

def s2 : Stage := ⟨2097481114365,36482,639232339616,639182169601⟩
theorem deads2 : ¬feasible s2 := CensusHints.excluded (fun _=>false) (by simp) 7 s2 (by decide +kernel)

def s3 : Stage := ⟨2425893496845,42194,10127670176,10126837729⟩
theorem deads3 : ¬feasible s3 := CensusHints.excluded (fun _=>false) (by simp) 7 s3 (by decide +kernel)

def s4 : Stage := ⟨2454871060005,42698,1296622496,1296515557⟩
theorem deads4 : ¬feasible s4 := CensusHints.excluded (fun _=>false) (by simp) 7 s4 (by decide +kernel)

def s5 : Stage := ⟨135842142345,1622,1427569312,1427523011⟩
theorem deads5 : ¬feasible s5 := CensusHints.excluded (fun _=>false) (by simp) 7 s5 (by decide +kernel)

def s6 : Stage := ⟨138858994365,1658,1459273504,1459206629⟩
theorem deads6 : ¬feasible s6 := CensusHints.excluded (fun _=>false) (by simp) 7 s6 (by decide +kernel)

def s7 : Stage := ⟨146903933085,1754,1543818016,1543696277⟩
theorem deads7 : ¬feasible s7 := CensusHints.excluded (fun _=>false) (by simp) 7 s7 (by decide +kernel)

def s8 : Stage := ⟨549150869085,6554,199001504,198902713⟩
private def entrys8 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s8 x
  if CensusHints.valid s8 t 3 x 10070 then CensusHints.run [] (fun _=>false) 6 t else true
private theorem menu_eqs8 : CensusHints.run [] (fun _=>false) 7 s8=(wheel 6554 10070).all entrys8 := by rfl
private theorem blocks8_0 : CensusWheelBlocks.block entrys8 4 0=true := by decide +kernel
private theorem blocks8_1 : CensusWheelBlocks.block entrys8 4 1=true := by decide +kernel
private theorem blocks8_2 : CensusWheelBlocks.block entrys8 4 2=true := by decide +kernel
private theorem blocks8_3 : CensusWheelBlocks.block entrys8 4 3=true := by decide +kernel
private theorem blocks8_4 : CensusWheelBlocks.block entrys8 4 4=true := by decide +kernel
private theorem blocks8_5 : CensusWheelBlocks.block entrys8 4 5=true := by decide +kernel
private theorem blocks8_6 : CensusWheelBlocks.block entrys8 4 6=true := by decide +kernel
private theorem blocks8_7 : CensusWheelBlocks.block entrys8 4 7=true := by decide +kernel
private theorem blocks8_8 : CensusWheelBlocks.block entrys8 4 8=true := by decide +kernel
private theorem blocks8_9 : CensusWheelBlocks.block entrys8 4 9=true := by decide +kernel
private theorem blocks8_10 : CensusWheelBlocks.block entrys8 4 10=true := by decide +kernel
private theorem blocks8_11 : CensusWheelBlocks.block entrys8 4 11=true := by decide +kernel
theorem deads8 : ¬feasible s8 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 7
  rw [menu_eqs8]
  apply CensusWheelBlocks.cover entrys8 6554 10070 4 12 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks8_0
  · exact blocks8_1
  · exact blocks8_2
  · exact blocks8_3
  · exact blocks8_4
  · exact blocks8_5
  · exact blocks8_6
  · exact blocks8_7
  · exact blocks8_8
  · exact blocks8_9
  · exact blocks8_10
  · exact blocks8_11

def s9 : Stage := ⟨126497434245,1322,2965507616,2965386793⟩
theorem deads9 : ¬feasible s9 := CensusHints.excluded (fun _=>false) (by simp) 7 s9 (by decide +kernel)

def s10 : Stage := ⟨132242964945,1382,3100201376,3099973183⟩
theorem deads10 : ¬feasible s10 := CensusHints.excluded (fun _=>false) (by simp) 7 s10 (by decide +kernel)

def s11 : Stage := ⟨160970618445,1682,3773670176,3772905133⟩
theorem deads11 : ¬feasible s11 := Census14Cut_73_961_1681.excluded

def s12 : Stage := ⟨219575031585,2294,166049888,165989881⟩
theorem deads12 : ¬feasible s12 := Census14Cut_73_961_2293.excluded

def s13 : Stage := ⟨627507711285,6554,14710803488,14701320001⟩
theorem deads13 : ¬feasible s13 := CensusHints.excluded (fun _=>false) (by simp) 7 s13 (by decide +kernel)

def s14 : Stage := ⟨187101124665,1682,4386253472,4384727587⟩
theorem deads14 : ¬feasible s14 := CensusHints.excluded (fun _=>false) (by simp) 7 s14 (by decide +kernel)

def s15 : Stage := ⟨58478485065,842,1459744,1454423⟩
theorem deads15 : ¬feasible s15 := CensusHints.excluded (fun _=>false) (by simp) 7 s15 (by decide +kernel)

def s16 : Stage := ⟨153735855,1682,46852832,46851269⟩
theorem deads16 : ¬feasible s16 := Census14Case1681.excluded

def s17 : Stage := ⟨57495165,578,35044672,35040961⟩
private def kidss17 : List Stage := [s0,s1,s2,s3,s4]
private theorem prevs17 (s : Stage) (ok : decide (s∈kidss17)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss17,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact deads0
  · exact deads1
  · exact deads2
  · exact deads3
  · exact deads4
private def entrys17 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s17 x
  if CensusHints.valid s17 t 4 x 56659 then CensusHints.run [] (fun s=>decide (s∈kidss17)) 7 t else true
private theorem menu_eqs17 : CensusHints.run [] (fun s=>decide (s∈kidss17)) 8 s17=(wheel 578 56659).all entrys17 := by rfl
private theorem blocks17_0 : CensusWheelBlocks.block entrys17 4 0=true := by decide +kernel
private theorem blocks17_1 : CensusWheelBlocks.block entrys17 4 1=true := by decide +kernel
private theorem blocks17_2 : CensusWheelBlocks.block entrys17 4 2=true := by decide +kernel
private theorem blocks17_3 : CensusWheelBlocks.block entrys17 4 3=true := by decide +kernel
private theorem blocks17_4 : CensusWheelBlocks.block entrys17 4 4=true := by decide +kernel
private theorem blocks17_5 : CensusWheelBlocks.block entrys17 4 5=true := by decide +kernel
private theorem blocks17_6 : CensusWheelBlocks.block entrys17 4 6=true := by decide +kernel
private theorem blocks17_7 : CensusWheelBlocks.block entrys17 4 7=true := by decide +kernel
private theorem blocks17_8 : CensusWheelBlocks.block entrys17 4 8=true := by decide +kernel
private theorem blocks17_9 : CensusWheelBlocks.block entrys17 4 9=true := by decide +kernel
private theorem blocks17_10 : CensusWheelBlocks.block entrys17 4 10=true := by decide +kernel
private theorem blocks17_11 : CensusWheelBlocks.block entrys17 4 11=true := by decide +kernel
private theorem blocks17_12 : CensusWheelBlocks.block entrys17 4 12=true := by decide +kernel
private theorem blocks17_13 : CensusWheelBlocks.block entrys17 4 13=true := by decide +kernel
private theorem blocks17_14 : CensusWheelBlocks.block entrys17 4 14=true := by decide +kernel
private theorem blocks17_15 : CensusWheelBlocks.block entrys17 4 15=true := by decide +kernel
private theorem blocks17_16 : CensusWheelBlocks.block entrys17 4 16=true := by decide +kernel
private theorem blocks17_17 : CensusWheelBlocks.block entrys17 4 17=true := by decide +kernel
private theorem blocks17_18 : CensusWheelBlocks.block entrys17 4 18=true := by decide +kernel
private theorem blocks17_19 : CensusWheelBlocks.block entrys17 4 19=true := by decide +kernel
private theorem blocks17_20 : CensusWheelBlocks.block entrys17 4 20=true := by decide +kernel
private theorem blocks17_21 : CensusWheelBlocks.block entrys17 4 21=true := by decide +kernel
private theorem blocks17_22 : CensusWheelBlocks.block entrys17 4 22=true := by decide +kernel
private theorem blocks17_23 : CensusWheelBlocks.block entrys17 4 23=true := by decide +kernel
private theorem blocks17_24 : CensusWheelBlocks.block entrys17 4 24=true := by decide +kernel
private theorem blocks17_25 : CensusWheelBlocks.block entrys17 4 25=true := by decide +kernel
private theorem blocks17_26 : CensusWheelBlocks.block entrys17 4 26=true := by decide +kernel
private theorem blocks17_27 : CensusWheelBlocks.block entrys17 4 27=true := by decide +kernel
private theorem blocks17_28 : CensusWheelBlocks.block entrys17 4 28=true := by decide +kernel
private theorem blocks17_29 : CensusWheelBlocks.block entrys17 4 29=true := by decide +kernel
private theorem blocks17_30 : CensusWheelBlocks.block entrys17 4 30=true := by decide +kernel
private theorem blocks17_31 : CensusWheelBlocks.block entrys17 4 31=true := by decide +kernel
private theorem blocks17_32 : CensusWheelBlocks.block entrys17 4 32=true := by decide +kernel
private theorem blocks17_33 : CensusWheelBlocks.block entrys17 4 33=true := by decide +kernel
private theorem blocks17_34 : CensusWheelBlocks.block entrys17 4 34=true := by decide +kernel
private theorem blocks17_35 : CensusWheelBlocks.block entrys17 4 35=true := by decide +kernel
private theorem blocks17_36 : CensusWheelBlocks.block entrys17 4 36=true := by decide +kernel
private theorem blocks17_37 : CensusWheelBlocks.block entrys17 4 37=true := by decide +kernel
private theorem blocks17_38 : CensusWheelBlocks.block entrys17 4 38=true := by decide +kernel
private theorem blocks17_39 : CensusWheelBlocks.block entrys17 4 39=true := by decide +kernel
private theorem blocks17_40 : CensusWheelBlocks.block entrys17 4 40=true := by decide +kernel
private theorem blocks17_41 : CensusWheelBlocks.block entrys17 4 41=true := by decide +kernel
private theorem blocks17_42 : CensusWheelBlocks.block entrys17 4 42=true := by decide +kernel
private theorem blocks17_43 : CensusWheelBlocks.block entrys17 4 43=true := by decide +kernel
private theorem blocks17_44 : CensusWheelBlocks.block entrys17 4 44=true := by decide +kernel
private theorem blocks17_45 : CensusWheelBlocks.block entrys17 4 45=true := by decide +kernel
private theorem blocks17_46 : CensusWheelBlocks.block entrys17 4 46=true := by decide +kernel
private theorem blocks17_47 : CensusWheelBlocks.block entrys17 4 47=true := by decide +kernel
private theorem blocks17_48 : CensusWheelBlocks.block entrys17 4 48=true := by decide +kernel
private theorem blocks17_49 : CensusWheelBlocks.block entrys17 4 49=true := by decide +kernel
private theorem blocks17_50 : CensusWheelBlocks.block entrys17 4 50=true := by decide +kernel
private theorem blocks17_51 : CensusWheelBlocks.block entrys17 4 51=true := by decide +kernel
private theorem blocks17_52 : CensusWheelBlocks.block entrys17 4 52=true := by decide +kernel
private theorem blocks17_53 : CensusWheelBlocks.block entrys17 4 53=true := by decide +kernel
private theorem blocks17_54 : CensusWheelBlocks.block entrys17 4 54=true := by decide +kernel
private theorem blocks17_55 : CensusWheelBlocks.block entrys17 4 55=true := by decide +kernel
private theorem blocks17_56 : CensusWheelBlocks.block entrys17 4 56=true := by decide +kernel
private theorem blocks17_57 : CensusWheelBlocks.block entrys17 4 57=true := by decide +kernel
private theorem blocks17_58 : CensusWheelBlocks.block entrys17 4 58=true := by decide +kernel
private theorem blocks17_59 : CensusWheelBlocks.block entrys17 4 59=true := by decide +kernel
private theorem blocks17_60 : CensusWheelBlocks.block entrys17 4 60=true := by decide +kernel
private theorem blocks17_61 : CensusWheelBlocks.block entrys17 4 61=true := by decide +kernel
private theorem blocks17_62 : CensusWheelBlocks.block entrys17 4 62=true := by decide +kernel
private theorem blocks17_63 : CensusWheelBlocks.block entrys17 4 63=true := by decide +kernel
private theorem blocks17_64 : CensusWheelBlocks.block entrys17 4 64=true := by decide +kernel
private theorem blocks17_65 : CensusWheelBlocks.block entrys17 4 65=true := by decide +kernel
private theorem blocks17_66 : CensusWheelBlocks.block entrys17 4 66=true := by decide +kernel
private theorem blocks17_67 : CensusWheelBlocks.block entrys17 4 67=true := by decide +kernel
theorem deads17 : ¬feasible s17 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss17)) prevs17 8
  rw [menu_eqs17]
  apply CensusWheelBlocks.cover entrys17 578 56659 4 68 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks17_0
  · exact blocks17_1
  · exact blocks17_2
  · exact blocks17_3
  · exact blocks17_4
  · exact blocks17_5
  · exact blocks17_6
  · exact blocks17_7
  · exact blocks17_8
  · exact blocks17_9
  · exact blocks17_10
  · exact blocks17_11
  · exact blocks17_12
  · exact blocks17_13
  · exact blocks17_14
  · exact blocks17_15
  · exact blocks17_16
  · exact blocks17_17
  · exact blocks17_18
  · exact blocks17_19
  · exact blocks17_20
  · exact blocks17_21
  · exact blocks17_22
  · exact blocks17_23
  · exact blocks17_24
  · exact blocks17_25
  · exact blocks17_26
  · exact blocks17_27
  · exact blocks17_28
  · exact blocks17_29
  · exact blocks17_30
  · exact blocks17_31
  · exact blocks17_32
  · exact blocks17_33
  · exact blocks17_34
  · exact blocks17_35
  · exact blocks17_36
  · exact blocks17_37
  · exact blocks17_38
  · exact blocks17_39
  · exact blocks17_40
  · exact blocks17_41
  · exact blocks17_42
  · exact blocks17_43
  · exact blocks17_44
  · exact blocks17_45
  · exact blocks17_46
  · exact blocks17_47
  · exact blocks17_48
  · exact blocks17_49
  · exact blocks17_50
  · exact blocks17_51
  · exact blocks17_52
  · exact blocks17_53
  · exact blocks17_54
  · exact blocks17_55
  · exact blocks17_56
  · exact blocks17_57
  · exact blocks17_58
  · exact blocks17_59
  · exact blocks17_60
  · exact blocks17_61
  · exact blocks17_62
  · exact blocks17_63
  · exact blocks17_64
  · exact blocks17_65
  · exact blocks17_66
  · exact blocks17_67

def s18 : Stage := ⟨61082385,614,37231168,37223443⟩
theorem deads18 : ¬feasible s18 := ResolvedCensus613.excluded

def s19 : Stage := ⟨65865345,662,40146496,40133419⟩
theorem deads19 : ¬feasible s19 := Census14Cut_73_661.excluded

def s20 : Stage := ⟨67061085,674,40875328,40860913⟩
theorem deads20 : ¬feasible s20 := Census14Cut_73_673.excluded

def s21 : Stage := ⟨73039785,734,44519488,44498383⟩
theorem deads21 : ¬feasible s21 := Census14Cut_73_733.excluded

def s22 : Stage := ⟨75431265,758,45977152,45953371⟩
theorem deads22 : ¬feasible s22 := Census14Cut_73_757.excluded

def s23 : Stage := ⟨83801445,842,1761344,1760201⟩
private def kidss23 : List Stage := [s5,s6,s7,s8]
private theorem prevs23 (s : Stage) (ok : decide (s∈kidss23)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss23,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact deads5
  · exact deads6
  · exact deads7
  · exact deads8
private def entrys23 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s23 x
  if CensusHints.valid s23 t 3 x 9244 then CensusHints.run [] (fun s=>decide (s∈kidss23)) 7 t else true
private theorem menu_eqs23 : CensusHints.run [] (fun s=>decide (s∈kidss23)) 8 s23=(wheel 842 9244).all entrys23 := by rfl
private theorem blocks23_0 : CensusWheelBlocks.block entrys23 4 0=true := by decide +kernel
private theorem blocks23_1 : CensusWheelBlocks.block entrys23 4 1=true := by decide +kernel
private theorem blocks23_2 : CensusWheelBlocks.block entrys23 4 2=true := by decide +kernel
private theorem blocks23_3 : CensusWheelBlocks.block entrys23 4 3=true := by decide +kernel
private theorem blocks23_4 : CensusWheelBlocks.block entrys23 4 4=true := by decide +kernel
private theorem blocks23_5 : CensusWheelBlocks.block entrys23 4 5=true := by decide +kernel
private theorem blocks23_6 : CensusWheelBlocks.block entrys23 4 6=true := by decide +kernel
private theorem blocks23_7 : CensusWheelBlocks.block entrys23 4 7=true := by decide +kernel
private theorem blocks23_8 : CensusWheelBlocks.block entrys23 4 8=true := by decide +kernel
private theorem blocks23_9 : CensusWheelBlocks.block entrys23 4 9=true := by decide +kernel
private theorem blocks23_10 : CensusWheelBlocks.block entrys23 4 10=true := by decide +kernel
private theorem blocks23_11 : CensusWheelBlocks.block entrys23 4 11=true := by decide +kernel
theorem deads23 : ¬feasible s23 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss23)) prevs23 8
  rw [menu_eqs23]
  apply CensusWheelBlocks.cover entrys23 842 9244 4 12 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks23_0
  · exact blocks23_1
  · exact blocks23_2
  · exact blocks23_3
  · exact blocks23_4
  · exact blocks23_5
  · exact blocks23_6
  · exact blocks23_7
  · exact blocks23_8
  · exact blocks23_9
  · exact blocks23_10
  · exact blocks23_11

def s24 : Stage := ⟨87388665,878,53265472,53228311⟩
theorem deads24 : ¬feasible s24 := Census14Cut_73_877.excluded

def s25 : Stage := ⟨95758845,962,4489792,4486213⟩
private def kidss25 : List Stage := [s9,s10,s11,s12,s13]
private theorem prevs25 (s : Stage) (ok : decide (s∈kidss25)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss25,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact deads9
  · exact deads10
  · exact deads11
  · exact deads12
  · exact deads13
private def entrys25 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s25 x
  if CensusHints.valid s25 t 3 x 7525 then CensusHints.run [] (fun s=>decide (s∈kidss25)) 7 t else true
private theorem menu_eqs25 : CensusHints.run [] (fun s=>decide (s∈kidss25)) 8 s25=(wheel 962 7525).all entrys25 := by rfl
private theorem blocks25_0 : CensusWheelBlocks.block entrys25 4 0=true := by decide +kernel
private theorem blocks25_1 : CensusWheelBlocks.block entrys25 4 1=true := by decide +kernel
private theorem blocks25_2 : CensusWheelBlocks.block entrys25 4 2=true := by decide +kernel
private theorem blocks25_3 : CensusWheelBlocks.block entrys25 4 3=true := by decide +kernel
private theorem blocks25_4 : CensusWheelBlocks.block entrys25 4 4=true := by decide +kernel
private theorem blocks25_5 : CensusWheelBlocks.block entrys25 4 5=true := by decide +kernel
private theorem blocks25_6 : CensusWheelBlocks.block entrys25 4 6=true := by decide +kernel
private theorem blocks25_7 : CensusWheelBlocks.block entrys25 4 7=true := by decide +kernel
private theorem blocks25_8 : CensusWheelBlocks.block entrys25 4 8=true := by decide +kernel
theorem deads25 : ¬feasible s25 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss25)) prevs25 8
  rw [menu_eqs25]
  apply CensusWheelBlocks.cover entrys25 962 7525 4 9 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks25_0
  · exact blocks25_1
  · exact blocks25_2
  · exact blocks25_3
  · exact blocks25_4
  · exact blocks25_5
  · exact blocks25_6
  · exact blocks25_7
  · exact blocks25_8

def s26 : Stage := ⟨99346065,998,60553792,60503251⟩
private def entrys26 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s26 x
  if CensusHints.valid s26 t 4 x 7187 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs26 : CensusHints.run [] (fun _=>false) 8 s26=(wheel 998 7187).all entrys26 := by rfl
private theorem blocks26_0 : CensusWheelBlocks.block entrys26 4 0=true := by decide +kernel
private theorem blocks26_1 : CensusWheelBlocks.block entrys26 4 1=true := by decide +kernel
private theorem blocks26_2 : CensusWheelBlocks.block entrys26 4 2=true := by decide +kernel
private theorem blocks26_3 : CensusWheelBlocks.block entrys26 4 3=true := by decide +kernel
private theorem blocks26_4 : CensusWheelBlocks.block entrys26 4 4=true := by decide +kernel
private theorem blocks26_5 : CensusWheelBlocks.block entrys26 4 5=true := by decide +kernel
private theorem blocks26_6 : CensusWheelBlocks.block entrys26 4 6=true := by decide +kernel
private theorem blocks26_7 : CensusWheelBlocks.block entrys26 4 7=true := by decide +kernel
private theorem blocks26_8 : CensusWheelBlocks.block entrys26 4 8=true := by decide +kernel
theorem deads26 : ¬feasible s26 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs26]
  apply CensusWheelBlocks.cover entrys26 998 7187 4 9 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks26_0
  · exact blocks26_1
  · exact blocks26_2
  · exact blocks26_3
  · exact blocks26_4
  · exact blocks26_5
  · exact blocks26_6
  · exact blocks26_7
  · exact blocks26_8

def s27 : Stage := ⟨102933285,1034,62740288,62685733⟩
theorem deads27 : ¬feasible s27 := CensusHints.excluded (fun _=>false) (by simp) 8 s27 (by decide +kernel)

def s28 : Stage := ⟨108911985,1094,66384448,66323203⟩
private def entrys28 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s28 x
  if CensusHints.valid s28 t 4 x 6502 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs28 : CensusHints.run [] (fun _=>false) 8 s28=(wheel 1094 6502).all entrys28 := by rfl
private theorem blocks28_0 : CensusWheelBlocks.block entrys28 4 0=true := by decide +kernel
private theorem blocks28_1 : CensusWheelBlocks.block entrys28 4 1=true := by decide +kernel
private theorem blocks28_2 : CensusWheelBlocks.block entrys28 4 2=true := by decide +kernel
private theorem blocks28_3 : CensusWheelBlocks.block entrys28 4 3=true := by decide +kernel
private theorem blocks28_4 : CensusWheelBlocks.block entrys28 4 4=true := by decide +kernel
private theorem blocks28_5 : CensusWheelBlocks.block entrys28 4 5=true := by decide +kernel
private theorem blocks28_6 : CensusWheelBlocks.block entrys28 4 6=true := by decide +kernel
private theorem blocks28_7 : CensusWheelBlocks.block entrys28 4 7=true := by decide +kernel
theorem deads28 : ¬feasible s28 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs28]
  apply CensusWheelBlocks.cover entrys28 1094 6502 4 8 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks28_0
  · exact blocks28_1
  · exact blocks28_2
  · exact blocks28_3
  · exact blocks28_4
  · exact blocks28_5
  · exact blocks28_6
  · exact blocks28_7

def s29 : Stage := ⟨111303465,1118,5218624,5213707⟩
private def kidss29 : List Stage := [s14]
private theorem prevs29 (s : Stage) (ok : decide (s∈kidss29)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss29,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads14
private def entrys29 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s29 x
  if CensusHints.valid s29 t 4 x 6367 then CensusHints.run [] (fun s=>decide (s∈kidss29)) 7 t else true
private theorem menu_eqs29 : CensusHints.run [] (fun s=>decide (s∈kidss29)) 8 s29=(wheel 1118 6367).all entrys29 := by rfl
private theorem blocks29_0 : CensusWheelBlocks.block entrys29 4 0=true := by decide +kernel
private theorem blocks29_1 : CensusWheelBlocks.block entrys29 4 1=true := by decide +kernel
private theorem blocks29_2 : CensusWheelBlocks.block entrys29 4 2=true := by decide +kernel
private theorem blocks29_3 : CensusWheelBlocks.block entrys29 4 3=true := by decide +kernel
private theorem blocks29_4 : CensusWheelBlocks.block entrys29 4 4=true := by decide +kernel
private theorem blocks29_5 : CensusWheelBlocks.block entrys29 4 5=true := by decide +kernel
private theorem blocks29_6 : CensusWheelBlocks.block entrys29 4 6=true := by decide +kernel
private theorem blocks29_7 : CensusWheelBlocks.block entrys29 4 7=true := by decide +kernel
theorem deads29 : ¬feasible s29 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss29)) prevs29 8
  rw [menu_eqs29]
  apply CensusWheelBlocks.cover entrys29 1118 6367 4 8 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks29_0
  · exact blocks29_1
  · exact blocks29_2
  · exact blocks29_3
  · exact blocks29_4
  · exact blocks29_5
  · exact blocks29_6
  · exact blocks29_7

def s30 : Stage := ⟨114890685,1154,70028608,69960673⟩
private def entrys30 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s30 x
  if CensusHints.valid s30 t 4 x 6183 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs30 : CensusHints.run [] (fun _=>false) 8 s30=(wheel 1154 6183).all entrys30 := by rfl
private theorem blocks30_0 : CensusWheelBlocks.block entrys30 4 0=true := by decide +kernel
private theorem blocks30_1 : CensusWheelBlocks.block entrys30 4 1=true := by decide +kernel
private theorem blocks30_2 : CensusWheelBlocks.block entrys30 4 2=true := by decide +kernel
private theorem blocks30_3 : CensusWheelBlocks.block entrys30 4 3=true := by decide +kernel
private theorem blocks30_4 : CensusWheelBlocks.block entrys30 4 4=true := by decide +kernel
private theorem blocks30_5 : CensusWheelBlocks.block entrys30 4 5=true := by decide +kernel
private theorem blocks30_6 : CensusWheelBlocks.block entrys30 4 6=true := by decide +kernel
private theorem blocks30_7 : CensusWheelBlocks.block entrys30 4 7=true := by decide +kernel
theorem deads30 : ¬feasible s30 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs30]
  apply CensusWheelBlocks.cover entrys30 1154 6183 4 8 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks30_0
  · exact blocks30_1
  · exact blocks30_2
  · exact blocks30_3
  · exact blocks30_4
  · exact blocks30_5
  · exact blocks30_6
  · exact blocks30_7

def s31 : Stage := ⟨119673645,1202,72943936,72870649⟩
private def entrys31 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s31 x
  if CensusHints.valid s31 t 4 x 5970 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs31 : CensusHints.run [] (fun _=>false) 8 s31=(wheel 1202 5970).all entrys31 := by rfl
private theorem blocks31_0 : CensusWheelBlocks.block entrys31 4 0=true := by decide +kernel
private theorem blocks31_1 : CensusWheelBlocks.block entrys31 4 1=true := by decide +kernel
private theorem blocks31_2 : CensusWheelBlocks.block entrys31 4 2=true := by decide +kernel
private theorem blocks31_3 : CensusWheelBlocks.block entrys31 4 3=true := by decide +kernel
private theorem blocks31_4 : CensusWheelBlocks.block entrys31 4 4=true := by decide +kernel
private theorem blocks31_5 : CensusWheelBlocks.block entrys31 4 5=true := by decide +kernel
private theorem blocks31_6 : CensusWheelBlocks.block entrys31 4 6=true := by decide +kernel
private theorem blocks31_7 : CensusWheelBlocks.block entrys31 4 7=true := by decide +kernel
theorem deads31 : ¬feasible s31 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs31]
  apply CensusWheelBlocks.cover entrys31 1202 5970 4 8 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks31_0
  · exact blocks31_1
  · exact blocks31_2
  · exact blocks31_3
  · exact blocks31_4
  · exact blocks31_5
  · exact blocks31_6
  · exact blocks31_7

def s32 : Stage := ⟨120869385,1214,73672768,73598143⟩
private def entrys32 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s32 x
  if CensusHints.valid s32 t 4 x 5922 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs32 : CensusHints.run [] (fun _=>false) 8 s32=(wheel 1214 5922).all entrys32 := by rfl
private theorem blocks32_0 : CensusWheelBlocks.block entrys32 4 0=true := by decide +kernel
private theorem blocks32_1 : CensusWheelBlocks.block entrys32 4 1=true := by decide +kernel
private theorem blocks32_2 : CensusWheelBlocks.block entrys32 4 2=true := by decide +kernel
private theorem blocks32_3 : CensusWheelBlocks.block entrys32 4 3=true := by decide +kernel
private theorem blocks32_4 : CensusWheelBlocks.block entrys32 4 4=true := by decide +kernel
private theorem blocks32_5 : CensusWheelBlocks.block entrys32 4 5=true := by decide +kernel
private theorem blocks32_6 : CensusWheelBlocks.block entrys32 4 6=true := by decide +kernel
private theorem blocks32_7 : CensusWheelBlocks.block entrys32 4 7=true := by decide +kernel
theorem deads32 : ¬feasible s32 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs32]
  apply CensusWheelBlocks.cover entrys32 1214 5922 4 8 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks32_0
  · exact blocks32_1
  · exact blocks32_2
  · exact blocks32_3
  · exact blocks32_4
  · exact blocks32_5
  · exact blocks32_6
  · exact blocks32_7

def s33 : Stage := ⟨123260865,1238,75130432,75053131⟩
private def entrys33 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s33 x
  if CensusHints.valid s33 t 4 x 5830 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs33 : CensusHints.run [] (fun _=>false) 8 s33=(wheel 1238 5830).all entrys33 := by rfl
private theorem blocks33_0 : CensusWheelBlocks.block entrys33 4 0=true := by decide +kernel
private theorem blocks33_1 : CensusWheelBlocks.block entrys33 4 1=true := by decide +kernel
private theorem blocks33_2 : CensusWheelBlocks.block entrys33 4 2=true := by decide +kernel
private theorem blocks33_3 : CensusWheelBlocks.block entrys33 4 3=true := by decide +kernel
private theorem blocks33_4 : CensusWheelBlocks.block entrys33 4 4=true := by decide +kernel
private theorem blocks33_5 : CensusWheelBlocks.block entrys33 4 5=true := by decide +kernel
private theorem blocks33_6 : CensusWheelBlocks.block entrys33 4 6=true := by decide +kernel
theorem deads33 : ¬feasible s33 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs33]
  apply CensusWheelBlocks.cover entrys33 1238 5830 4 7 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks33_0
  · exact blocks33_1
  · exact blocks33_2
  · exact blocks33_3
  · exact blocks33_4
  · exact blocks33_5
  · exact blocks33_6

def s34 : Stage := ⟨129239565,1298,78774592,78690601⟩
theorem deads34 : ¬feasible s34 := CensusHints.excluded (fun _=>false) (by simp) 8 s34 (by decide +kernel)

def s35 : Stage := ⟨131631045,1322,80232256,80145589⟩
private def entrys35 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s35 x
  if CensusHints.valid s35 t 4 x 5553 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs35 : CensusHints.run [] (fun _=>false) 8 s35=(wheel 1322 5553).all entrys35 := by rfl
private theorem blocks35_0 : CensusWheelBlocks.block entrys35 4 0=true := by decide +kernel
private theorem blocks35_1 : CensusWheelBlocks.block entrys35 4 1=true := by decide +kernel
private theorem blocks35_2 : CensusWheelBlocks.block entrys35 4 2=true := by decide +kernel
private theorem blocks35_3 : CensusWheelBlocks.block entrys35 4 3=true := by decide +kernel
private theorem blocks35_4 : CensusWheelBlocks.block entrys35 4 4=true := by decide +kernel
private theorem blocks35_5 : CensusWheelBlocks.block entrys35 4 5=true := by decide +kernel
private theorem blocks35_6 : CensusWheelBlocks.block entrys35 4 6=true := by decide +kernel
theorem deads35 : ¬feasible s35 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs35]
  apply CensusWheelBlocks.cover entrys35 1322 5553 4 7 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks35_0
  · exact blocks35_1
  · exact blocks35_2
  · exact blocks35_3
  · exact blocks35_4
  · exact blocks35_5
  · exact blocks35_6

def s36 : Stage := ⟨137609745,1382,83876416,83783059⟩
private def entrys36 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s36 x
  if CensusHints.valid s36 t 4 x 5389 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs36 : CensusHints.run [] (fun _=>false) 8 s36=(wheel 1382 5389).all entrys36 := by rfl
private theorem blocks36_0 : CensusWheelBlocks.block entrys36 4 0=true := by decide +kernel
private theorem blocks36_1 : CensusWheelBlocks.block entrys36 4 1=true := by decide +kernel
private theorem blocks36_2 : CensusWheelBlocks.block entrys36 4 2=true := by decide +kernel
private theorem blocks36_3 : CensusWheelBlocks.block entrys36 4 3=true := by decide +kernel
private theorem blocks36_4 : CensusWheelBlocks.block entrys36 4 4=true := by decide +kernel
private theorem blocks36_5 : CensusWheelBlocks.block entrys36 4 5=true := by decide +kernel
private theorem blocks36_6 : CensusWheelBlocks.block entrys36 4 6=true := by decide +kernel
theorem deads36 : ¬feasible s36 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs36]
  apply CensusWheelBlocks.cover entrys36 1382 5389 4 7 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks36_0
  · exact blocks36_1
  · exact blocks36_2
  · exact blocks36_3
  · exact blocks36_4
  · exact blocks36_5
  · exact blocks36_6

def s37 : Stage := ⟨144784185,1454,88249408,88148023⟩
private def entrys37 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s37 x
  if CensusHints.valid s37 t 4 x 5221 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs37 : CensusHints.run [] (fun _=>false) 8 s37=(wheel 1454 5221).all entrys37 := by rfl
private theorem blocks37_0 : CensusWheelBlocks.block entrys37 4 0=true := by decide +kernel
private theorem blocks37_1 : CensusWheelBlocks.block entrys37 4 1=true := by decide +kernel
private theorem blocks37_2 : CensusWheelBlocks.block entrys37 4 2=true := by decide +kernel
private theorem blocks37_3 : CensusWheelBlocks.block entrys37 4 3=true := by decide +kernel
private theorem blocks37_4 : CensusWheelBlocks.block entrys37 4 4=true := by decide +kernel
private theorem blocks37_5 : CensusWheelBlocks.block entrys37 4 5=true := by decide +kernel
private theorem blocks37_6 : CensusWheelBlocks.block entrys37 4 6=true := by decide +kernel
theorem deads37 : ¬feasible s37 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs37]
  apply CensusWheelBlocks.cover entrys37 1454 5221 4 7 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks37_0
  · exact blocks37_1
  · exact blocks37_2
  · exact blocks37_3
  · exact blocks37_4
  · exact blocks37_5
  · exact blocks37_6

def s38 : Stage := ⟨161524545,1622,98453056,98332939⟩
private def entrys38 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s38 x
  if CensusHints.valid s38 t 4 x 4916 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs38 : CensusHints.run [] (fun _=>false) 8 s38=(wheel 1622 4916).all entrys38 := by rfl
private theorem blocks38_0 : CensusWheelBlocks.block entrys38 4 0=true := by decide +kernel
private theorem blocks38_1 : CensusWheelBlocks.block entrys38 4 1=true := by decide +kernel
private theorem blocks38_2 : CensusWheelBlocks.block entrys38 4 2=true := by decide +kernel
private theorem blocks38_3 : CensusWheelBlocks.block entrys38 4 3=true := by decide +kernel
private theorem blocks38_4 : CensusWheelBlocks.block entrys38 4 4=true := by decide +kernel
private theorem blocks38_5 : CensusWheelBlocks.block entrys38 4 5=true := by decide +kernel
theorem deads38 : ¬feasible s38 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs38]
  apply CensusWheelBlocks.cover entrys38 1622 4916 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks38_0
  · exact blocks38_1
  · exact blocks38_2
  · exact blocks38_3
  · exact blocks38_4
  · exact blocks38_5

def s39 : Stage := ⟨165111765,1658,100639552,100515421⟩
private def entrys39 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s39 x
  if CensusHints.valid s39 t 4 x 4863 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs39 : CensusHints.run [] (fun _=>false) 8 s39=(wheel 1658 4863).all entrys39 := by rfl
private theorem blocks39_0 : CensusWheelBlocks.block entrys39 4 0=true := by decide +kernel
private theorem blocks39_1 : CensusWheelBlocks.block entrys39 4 1=true := by decide +kernel
private theorem blocks39_2 : CensusWheelBlocks.block entrys39 4 2=true := by decide +kernel
private theorem blocks39_3 : CensusWheelBlocks.block entrys39 4 3=true := by decide +kernel
private theorem blocks39_4 : CensusWheelBlocks.block entrys39 4 4=true := by decide +kernel
private theorem blocks39_5 : CensusWheelBlocks.block entrys39 4 5=true := by decide +kernel
theorem deads39 : ¬feasible s39 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs39]
  apply CensusWheelBlocks.cover entrys39 1658 4863 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks39_0
  · exact blocks39_1
  · exact blocks39_2
  · exact blocks39_3
  · exact blocks39_4
  · exact blocks39_5

def s40 : Stage := ⟨167503245,1682,102097216,101970409⟩
theorem deads40 : ¬feasible s40 := Census14Cut_73_1681.excluded

def s41 : Stage := ⟨173481945,1742,8133952,8123683⟩
private def entrys41 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s41 x
  if CensusHints.valid s41 t 4 x 4751 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs41 : CensusHints.run [] (fun _=>false) 8 s41=(wheel 1742 4751).all entrys41 := by rfl
private theorem blocks41_0 : CensusWheelBlocks.block entrys41 4 0=true := by decide +kernel
private theorem blocks41_1 : CensusWheelBlocks.block entrys41 4 1=true := by decide +kernel
private theorem blocks41_2 : CensusWheelBlocks.block entrys41 4 2=true := by decide +kernel
private theorem blocks41_3 : CensusWheelBlocks.block entrys41 4 3=true := by decide +kernel
private theorem blocks41_4 : CensusWheelBlocks.block entrys41 4 4=true := by decide +kernel
private theorem blocks41_5 : CensusWheelBlocks.block entrys41 4 5=true := by decide +kernel
theorem deads41 : ¬feasible s41 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs41]
  apply CensusWheelBlocks.cover entrys41 1742 4751 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks41_0
  · exact blocks41_1
  · exact blocks41_2
  · exact blocks41_3
  · exact blocks41_4
  · exact blocks41_5

def s42 : Stage := ⟨174677685,1754,106470208,106335373⟩
private def entrys42 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s42 x
  if CensusHints.valid s42 t 4 x 4736 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs42 : CensusHints.run [] (fun _=>false) 8 s42=(wheel 1754 4736).all entrys42 := by rfl
private theorem blocks42_0 : CensusWheelBlocks.block entrys42 4 0=true := by decide +kernel
private theorem blocks42_1 : CensusWheelBlocks.block entrys42 4 1=true := by decide +kernel
private theorem blocks42_2 : CensusWheelBlocks.block entrys42 4 2=true := by decide +kernel
private theorem blocks42_3 : CensusWheelBlocks.block entrys42 4 3=true := by decide +kernel
private theorem blocks42_4 : CensusWheelBlocks.block entrys42 4 4=true := by decide +kernel
private theorem blocks42_5 : CensusWheelBlocks.block entrys42 4 5=true := by decide +kernel
theorem deads42 : ¬feasible s42 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs42]
  apply CensusWheelBlocks.cover entrys42 1754 4736 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks42_0
  · exact blocks42_1
  · exact blocks42_2
  · exact blocks42_3
  · exact blocks42_4
  · exact blocks42_5

def s43 : Stage := ⟨186635085,1874,113758528,113610313⟩
private def entrys43 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s43 x
  if CensusHints.valid s43 t 4 x 4604 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs43 : CensusHints.run [] (fun _=>false) 8 s43=(wheel 1874 4604).all entrys43 := by rfl
private theorem blocks43_0 : CensusWheelBlocks.block entrys43 4 0=true := by decide +kernel
private theorem blocks43_1 : CensusWheelBlocks.block entrys43 4 1=true := by decide +kernel
private theorem blocks43_2 : CensusWheelBlocks.block entrys43 4 2=true := by decide +kernel
private theorem blocks43_3 : CensusWheelBlocks.block entrys43 4 3=true := by decide +kernel
private theorem blocks43_4 : CensusWheelBlocks.block entrys43 4 4=true := by decide +kernel
private theorem blocks43_5 : CensusWheelBlocks.block entrys43 4 5=true := by decide +kernel
theorem deads43 : ¬feasible s43 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs43]
  apply CensusWheelBlocks.cover entrys43 1874 4604 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks43_0
  · exact blocks43_1
  · exact blocks43_2
  · exact blocks43_3
  · exact blocks43_4
  · exact blocks43_5

def s44 : Stage := ⟨192613785,1934,117402688,117247783⟩
private def entrys44 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s44 x
  if CensusHints.valid s44 t 4 x 4546 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs44 : CensusHints.run [] (fun _=>false) 8 s44=(wheel 1934 4546).all entrys44 := by rfl
private theorem blocks44_0 : CensusWheelBlocks.block entrys44 4 0=true := by decide +kernel
private theorem blocks44_1 : CensusWheelBlocks.block entrys44 4 1=true := by decide +kernel
private theorem blocks44_2 : CensusWheelBlocks.block entrys44 4 2=true := by decide +kernel
private theorem blocks44_3 : CensusWheelBlocks.block entrys44 4 3=true := by decide +kernel
private theorem blocks44_4 : CensusWheelBlocks.block entrys44 4 4=true := by decide +kernel
private theorem blocks44_5 : CensusWheelBlocks.block entrys44 4 5=true := by decide +kernel
theorem deads44 : ¬feasible s44 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs44]
  apply CensusWheelBlocks.cover entrys44 1934 4546 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks44_0
  · exact blocks44_1
  · exact blocks44_2
  · exact blocks44_3
  · exact blocks44_4
  · exact blocks44_5

def s45 : Stage := ⟨198592485,1994,121046848,120885253⟩
private def entrys45 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s45 x
  if CensusHints.valid s45 t 4 x 4493 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs45 : CensusHints.run [] (fun _=>false) 8 s45=(wheel 1994 4493).all entrys45 := by rfl
private theorem blocks45_0 : CensusWheelBlocks.block entrys45 4 0=true := by decide +kernel
private theorem blocks45_1 : CensusWheelBlocks.block entrys45 4 1=true := by decide +kernel
private theorem blocks45_2 : CensusWheelBlocks.block entrys45 4 2=true := by decide +kernel
private theorem blocks45_3 : CensusWheelBlocks.block entrys45 4 3=true := by decide +kernel
private theorem blocks45_4 : CensusWheelBlocks.block entrys45 4 4=true := by decide +kernel
private theorem blocks45_5 : CensusWheelBlocks.block entrys45 4 5=true := by decide +kernel
theorem deads45 : ¬feasible s45 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs45]
  apply CensusWheelBlocks.cover entrys45 1994 4493 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks45_0
  · exact blocks45_1
  · exact blocks45_2
  · exact blocks45_3
  · exact blocks45_4
  · exact blocks45_5

def s46 : Stage := ⟨200983965,2018,122504512,122340241⟩
private def entrys46 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s46 x
  if CensusHints.valid s46 t 4 x 4473 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs46 : CensusHints.run [] (fun _=>false) 8 s46=(wheel 2018 4473).all entrys46 := by rfl
private theorem blocks46_0 : CensusWheelBlocks.block entrys46 4 0=true := by decide +kernel
private theorem blocks46_1 : CensusWheelBlocks.block entrys46 4 1=true := by decide +kernel
private theorem blocks46_2 : CensusWheelBlocks.block entrys46 4 2=true := by decide +kernel
private theorem blocks46_3 : CensusWheelBlocks.block entrys46 4 3=true := by decide +kernel
private theorem blocks46_4 : CensusWheelBlocks.block entrys46 4 4=true := by decide +kernel
private theorem blocks46_5 : CensusWheelBlocks.block entrys46 4 5=true := by decide +kernel
theorem deads46 : ¬feasible s46 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs46]
  apply CensusWheelBlocks.cover entrys46 2018 4473 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks46_0
  · exact blocks46_1
  · exact blocks46_2
  · exact blocks46_3
  · exact blocks46_4
  · exact blocks46_5

def s47 : Stage := ⟨204571185,2054,9591616,9578671⟩
private def entrys47 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s47 x
  if CensusHints.valid s47 t 4 x 4444 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs47 : CensusHints.run [] (fun _=>false) 8 s47=(wheel 2054 4444).all entrys47 := by rfl
private theorem blocks47_0 : CensusWheelBlocks.block entrys47 4 0=true := by decide +kernel
private theorem blocks47_1 : CensusWheelBlocks.block entrys47 4 1=true := by decide +kernel
private theorem blocks47_2 : CensusWheelBlocks.block entrys47 4 2=true := by decide +kernel
private theorem blocks47_3 : CensusWheelBlocks.block entrys47 4 3=true := by decide +kernel
private theorem blocks47_4 : CensusWheelBlocks.block entrys47 4 4=true := by decide +kernel
private theorem blocks47_5 : CensusWheelBlocks.block entrys47 4 5=true := by decide +kernel
theorem deads47 : ¬feasible s47 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs47]
  apply CensusWheelBlocks.cover entrys47 2054 4444 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks47_0
  · exact blocks47_1
  · exact blocks47_2
  · exact blocks47_3
  · exact blocks47_4
  · exact blocks47_5

def s48 : Stage := ⟨212941365,2138,129792832,129615181⟩
private def entrys48 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s48 x
  if CensusHints.valid s48 t 4 x 4382 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs48 : CensusHints.run [] (fun _=>false) 8 s48=(wheel 2138 4382).all entrys48 := by rfl
private theorem blocks48_0 : CensusWheelBlocks.block entrys48 4 0=true := by decide +kernel
private theorem blocks48_1 : CensusWheelBlocks.block entrys48 4 1=true := by decide +kernel
private theorem blocks48_2 : CensusWheelBlocks.block entrys48 4 2=true := by decide +kernel
private theorem blocks48_3 : CensusWheelBlocks.block entrys48 4 3=true := by decide +kernel
private theorem blocks48_4 : CensusWheelBlocks.block entrys48 4 4=true := by decide +kernel
private theorem blocks48_5 : CensusWheelBlocks.block entrys48 4 5=true := by decide +kernel
theorem deads48 : ¬feasible s48 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs48]
  apply CensusWheelBlocks.cover entrys48 2138 4382 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks48_0
  · exact blocks48_1
  · exact blocks48_2
  · exact blocks48_3
  · exact blocks48_4
  · exact blocks48_5

def s49 : Stage := ⟨228485985,2294,139267648,139072603⟩
private def entrys49 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s49 x
  if CensusHints.valid s49 t 4 x 4283 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs49 : CensusHints.run [] (fun _=>false) 8 s49=(wheel 2294 4283).all entrys49 := by rfl
private theorem blocks49_0 : CensusWheelBlocks.block entrys49 4 0=true := by decide +kernel
private theorem blocks49_1 : CensusWheelBlocks.block entrys49 4 1=true := by decide +kernel
private theorem blocks49_2 : CensusWheelBlocks.block entrys49 4 2=true := by decide +kernel
private theorem blocks49_3 : CensusWheelBlocks.block entrys49 4 3=true := by decide +kernel
private theorem blocks49_4 : CensusWheelBlocks.block entrys49 4 4=true := by decide +kernel
private theorem blocks49_5 : CensusWheelBlocks.block entrys49 4 5=true := by decide +kernel
theorem deads49 : ¬feasible s49 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs49]
  apply CensusWheelBlocks.cover entrys49 2294 4283 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks49_0
  · exact blocks49_1
  · exact blocks49_2
  · exact blocks49_3
  · exact blocks49_4
  · exact blocks49_5

def s50 : Stage := ⟨233268945,2342,142182976,141982579⟩
private def entrys50 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s50 x
  if CensusHints.valid s50 t 4 x 4256 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs50 : CensusHints.run [] (fun _=>false) 8 s50=(wheel 2342 4256).all entrys50 := by rfl
private theorem blocks50_0 : CensusWheelBlocks.block entrys50 4 0=true := by decide +kernel
private theorem blocks50_1 : CensusWheelBlocks.block entrys50 4 1=true := by decide +kernel
private theorem blocks50_2 : CensusWheelBlocks.block entrys50 4 2=true := by decide +kernel
private theorem blocks50_3 : CensusWheelBlocks.block entrys50 4 3=true := by decide +kernel
private theorem blocks50_4 : CensusWheelBlocks.block entrys50 4 4=true := by decide +kernel
private theorem blocks50_5 : CensusWheelBlocks.block entrys50 4 5=true := by decide +kernel
theorem deads50 : ¬feasible s50 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs50]
  apply CensusWheelBlocks.cover entrys50 2342 4256 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks50_0
  · exact blocks50_1
  · exact blocks50_2
  · exact blocks50_3
  · exact blocks50_4
  · exact blocks50_5

def s51 : Stage := ⟨236856165,2378,144369472,144165061⟩
private def entrys51 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s51 x
  if CensusHints.valid s51 t 4 x 4236 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs51 : CensusHints.run [] (fun _=>false) 8 s51=(wheel 2378 4236).all entrys51 := by rfl
private theorem blocks51_0 : CensusWheelBlocks.block entrys51 4 0=true := by decide +kernel
private theorem blocks51_1 : CensusWheelBlocks.block entrys51 4 1=true := by decide +kernel
private theorem blocks51_2 : CensusWheelBlocks.block entrys51 4 2=true := by decide +kernel
private theorem blocks51_3 : CensusWheelBlocks.block entrys51 4 3=true := by decide +kernel
private theorem blocks51_4 : CensusWheelBlocks.block entrys51 4 4=true := by decide +kernel
private theorem blocks51_5 : CensusWheelBlocks.block entrys51 4 5=true := by decide +kernel
theorem deads51 : ¬feasible s51 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs51]
  apply CensusWheelBlocks.cover entrys51 2378 4236 4 6 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks51_0
  · exact blocks51_1
  · exact blocks51_2
  · exact blocks51_3
  · exact blocks51_4
  · exact blocks51_5

def s52 : Stage := ⟨246422085,2474,150200128,149985013⟩
theorem deads52 : ¬feasible s52 := CensusHints.excluded (fun _=>false) (by simp) 8 s52 (by decide +kernel)

def s53 : Stage := ⟨251205045,2522,11778112,11761153⟩
theorem deads53 : ¬feasible s53 := CensusHints.excluded (fun _=>false) (by simp) 8 s53 (by decide +kernel)

def s54 : Stage := ⟨254792265,2558,155301952,155077471⟩
theorem deads54 : ¬feasible s54 := CensusHints.excluded (fun _=>false) (by simp) 8 s54 (by decide +kernel)

def s55 : Stage := ⟨258379485,2594,157488448,157259953⟩
theorem deads55 : ¬feasible s55 := CensusHints.excluded (fun _=>false) (by simp) 8 s55 (by decide +kernel)

def s56 : Stage := ⟨266749665,2678,12506944,12488647⟩
theorem deads56 : ¬feasible s56 := CensusHints.excluded (fun _=>false) (by simp) 8 s56 (by decide +kernel)

def s57 : Stage := ⟨278707065,2798,169878592,169627351⟩
theorem deads57 : ¬feasible s57 := CensusHints.excluded (fun _=>false) (by simp) 8 s57 (by decide +kernel)

def s58 : Stage := ⟨282294285,2834,13235776,13216141⟩
theorem deads58 : ¬feasible s58 := CensusHints.excluded (fun _=>false) (by simp) 8 s58 (by decide +kernel)

def s59 : Stage := ⟨284685765,2858,173522752,173264821⟩
theorem deads59 : ¬feasible s59 := CensusHints.excluded (fun _=>false) (by simp) 8 s59 (by decide +kernel)

def s60 : Stage := ⟨290664465,2918,177166912,176902291⟩
theorem deads60 : ¬feasible s60 := CensusHints.excluded (fun _=>false) (by simp) 8 s60 (by decide +kernel)

def s61 : Stage := ⟨305013345,3062,185912896,185632219⟩
theorem deads61 : ¬feasible s61 := CensusHints.excluded (fun _=>false) (by simp) 8 s61 (by decide +kernel)

def s62 : Stage := ⟨316970745,3182,193201216,192907159⟩
theorem deads62 : ¬feasible s62 := CensusHints.excluded (fun _=>false) (by simp) 8 s62 (by decide +kernel)

def s63 : Stage := ⟨320557965,3218,195387712,195089641⟩
theorem deads63 : ¬feasible s63 := CensusHints.excluded (fun _=>false) (by simp) 8 s63 (by decide +kernel)

def s64 : Stage := ⟨324145185,3254,197574208,197272123⟩
theorem deads64 : ¬feasible s64 := CensusHints.excluded (fun _=>false) (by simp) 8 s64 (by decide +kernel)

def s65 : Stage := ⟨328928145,3302,15422272,15398623⟩
theorem deads65 : ¬feasible s65 := CensusHints.excluded (fun _=>false) (by simp) 8 s65 (by decide +kernel)

def s66 : Stage := ⟨330123885,3314,201218368,200909593⟩
theorem deads66 : ¬feasible s66 := CensusHints.excluded (fun _=>false) (by simp) 8 s66 (by decide +kernel)

def s67 : Stage := ⟨334906845,3362,204133696,203819569⟩
theorem deads67 : ¬feasible s67 := CensusHints.excluded (fun _=>false) (by simp) 8 s67 (by decide +kernel)

def s68 : Stage := ⟨346864245,3482,211422016,211094509⟩
theorem deads68 : ¬feasible s68 := CensusHints.excluded (fun _=>false) (by simp) 8 s68 (by decide +kernel)

def s69 : Stage := ⟨350451465,3518,213608512,213276991⟩
theorem deads69 : ¬feasible s69 := CensusHints.excluded (fun _=>false) (by simp) 8 s69 (by decide +kernel)

def s70 : Stage := ⟨360017385,3614,16879936,16853611⟩
theorem deads70 : ¬feasible s70 := CensusHints.excluded (fun _=>false) (by simp) 8 s70 (by decide +kernel)

def s71 : Stage := ⟨25930905,158,15805504,15791863⟩
theorem deads71 : ¬feasible s71 := Census14Cut_121_157.excluded

def s72 : Stage := ⟨31876845,194,19429696,19390009⟩
private def entrys72 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s72 x
  if CensusHints.valid s72 t 4 x 2936 then CensusHints.run [] (fun _=>false) 7 t else true
private theorem menu_eqs72 : CensusHints.run [] (fun _=>false) 8 s72=(wheel 194 2936).all entrys72 := by rfl
private theorem blocks72_0 : CensusWheelBlocks.block entrys72 4 0=true := by decide +kernel
private theorem blocks72_1 : CensusWheelBlocks.block entrys72 4 1=true := by decide +kernel
private theorem blocks72_2 : CensusWheelBlocks.block entrys72 4 2=true := by decide +kernel
private theorem blocks72_3 : CensusWheelBlocks.block entrys72 4 3=true := by decide +kernel
theorem deads72 : ¬feasible s72 := by
  apply CensusHints.excluded (fun _=>false) (by simp) 8
  rw [menu_eqs72]
  apply CensusWheelBlocks.cover entrys72 194 2936 4 4 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks72_0
  · exact blocks72_1
  · exact blocks72_2
  · exact blocks72_3

def s73 : Stage := ⟨39804765,242,200512,199897⟩
theorem deads73 : ¬feasible s73 := Census14Cut_121_241.excluded

def s74 : Stage := ⟨45750705,278,27886144,27785683⟩
theorem deads74 : ¬feasible s74 := CensusHints.excluded (fun _=>false) (by simp) 8 s74 (by decide +kernel)

def s75 : Stage := ⟨51696645,314,31510336,31383829⟩
theorem deads75 : ¬feasible s75 := CensusHints.excluded (fun _=>false) (by simp) 8 s75 (by decide +kernel)

def s76 : Stage := ⟨59624565,362,36342592,36181357⟩
theorem deads76 : ¬feasible s76 := CensusHints.excluded (fun _=>false) (by simp) 8 s76 (by decide +kernel)

def s77 : Stage := ⟨61606545,374,3413696,3398249⟩
theorem deads77 : ¬feasible s77 := CensusHints.excluded (fun _=>false) (by simp) 8 s77 (by decide +kernel)

def s78 : Stage := ⟨65570505,398,39966784,39779503⟩
theorem deads78 : ¬feasible s78 := CensusHints.excluded (fun _=>false) (by simp) 8 s78 (by decide +kernel)

def s79 : Stage := ⟨69534465,422,42382912,42178267⟩
private def kidss79 : List Stage := [s15]
private theorem prevs79 (s : Stage) (ok : decide (s∈kidss79)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss79,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads15
theorem deads79 : ¬feasible s79 := CensusHints.excluded (fun s=>decide (s∈kidss79)) prevs79 8 s79 (by decide +kernel)

def s80 : Stage := ⟨75480405,458,46007104,45776413⟩
theorem deads80 : ¬feasible s80 := CensusHints.excluded (fun _=>false) (by simp) 8 s80 (by decide +kernel)

def s81 : Stage := ⟨89354265,542,54463552,54172087⟩
theorem deads81 : ¬feasible s81 := CensusHints.excluded (fun _=>false) (by simp) 8 s81 (by decide +kernel)

def s82 : Stage := ⟨95300205,578,58087744,57770233⟩
theorem deads82 : ¬feasible s82 := CensusHints.excluded (fun _=>false) (by simp) 8 s82 (by decide +kernel)

def s83 : Stage := ⟨101246145,614,61711936,61368379⟩
theorem deads83 : ¬feasible s83 := CensusHints.excluded (fun _=>false) (by simp) 8 s83 (by decide +kernel)

def s84 : Stage := ⟨109174065,662,66544192,66165907⟩
theorem deads84 : ¬feasible s84 := CensusHints.excluded (fun _=>false) (by simp) 8 s84 (by decide +kernel)

def s85 : Stage := ⟨111156045,674,67752256,67365289⟩
theorem deads85 : ¬feasible s85 := CensusHints.excluded (fun _=>false) (by simp) 8 s85 (by decide +kernel)

def s86 : Stage := ⟨121065945,734,73792576,73362199⟩
theorem deads86 : ¬feasible s86 := CensusHints.excluded (fun _=>false) (by simp) 8 s86 (by decide +kernel)

def s87 : Stage := ⟨125029905,758,76208704,75760963⟩
theorem deads87 : ¬feasible s87 := CensusHints.excluded (fun _=>false) (by simp) 8 s87 (by decide +kernel)

def s88 : Stage := ⟨138903765,842,2919488,2901953⟩
theorem deads88 : ¬feasible s88 := CensusHints.excluded (fun _=>false) (by simp) 8 s88 (by decide +kernel)

def s89 : Stage := ⟨63490245,242,38698816,38462149⟩
theorem deads89 : ¬feasible s89 := CensusHints.excluded (fun _=>false) (by simp) 8 s89 (by decide +kernel)

def s90 : Stage := ⟨72974265,278,44479552,44183791⟩
theorem deads90 : ¬feasible s90 := CensusHints.excluded (fun _=>false) (by simp) 8 s90 (by decide +kernel)

def s91 : Stage := ⟨82458285,314,50260288,49905433⟩
theorem deads91 : ¬feasible s91 := CensusHints.excluded (fun _=>false) (by simp) 8 s91 (by decide +kernel)

def s92 : Stage := ⟨95103645,362,57967936,57534289⟩
theorem deads92 : ¬feasible s92 := CensusHints.excluded (fun _=>false) (by simp) 8 s92 (by decide +kernel)

def s93 : Stage := ⟨104587665,398,63748672,63255931⟩
theorem deads93 : ¬feasible s93 := CensusHints.excluded (fun _=>false) (by simp) 8 s93 (by decide +kernel)

def s94 : Stage := ⟨110910345,422,67602496,67070359⟩
theorem deads94 : ¬feasible s94 := CensusHints.excluded (fun _=>false) (by simp) 8 s94 (by decide +kernel)

def s95 : Stage := ⟨120394365,458,73383232,72792001⟩
theorem deads95 : ¬feasible s95 := CensusHints.excluded (fun _=>false) (by simp) 8 s95 (by decide +kernel)

def s96 : Stage := ⟨142523745,542,86871616,86142499⟩
theorem deads96 : ¬feasible s96 := CensusHints.excluded (fun _=>false) (by simp) 8 s96 (by decide +kernel)

def s97 : Stage := ⟨91123305,278,55541824,55115863⟩
theorem deads97 : ¬feasible s97 := CensusHints.excluded (fun _=>false) (by simp) 8 s97 (by decide +kernel)

def s98 : Stage := ⟨102966045,314,62760256,62253169⟩
theorem deads98 : ¬feasible s98 := CensusHints.excluded (fun _=>false) (by simp) 8 s98 (by decide +kernel)

def s99 : Stage := ⟨118756365,362,72384832,71769577⟩
theorem deads99 : ¬feasible s99 := CensusHints.excluded (fun _=>false) (by simp) 8 s99 (by decide +kernel)

def s100 : Stage := ⟨122703945,374,74790976,74148679⟩
theorem deads100 : ¬feasible s100 := CensusHints.excluded (fun _=>false) (by simp) 8 s100 (by decide +kernel)

def s101 : Stage := ⟨130599105,398,79603264,78906883⟩
theorem deads101 : ¬feasible s101 := CensusHints.excluded (fun _=>false) (by simp) 8 s101 (by decide +kernel)

def s102 : Stage := ⟨138494265,422,84415552,83665087⟩
theorem deads102 : ¬feasible s102 := CensusHints.excluded (fun _=>false) (by simp) 8 s102 (by decide +kernel)

def s103 : Stage := ⟨150337005,458,91633984,90802393⟩
theorem deads103 : ¬feasible s103 := CensusHints.excluded (fun _=>false) (by simp) 8 s103 (by decide +kernel)

def s104 : Stage := ⟨118346865,314,72135232,71513971⟩
theorem deads104 : ¬feasible s104 := CensusHints.excluded (fun _=>false) (by simp) 8 s104 (by decide +kernel)

def s105 : Stage := ⟨136495905,362,83197504,82446043⟩
theorem deads105 : ¬feasible s105 := CensusHints.excluded (fun _=>false) (by simp) 8 s105 (by decide +kernel)

def s106 : Stage := ⟨150107685,398,91494208,90645097⟩
theorem deads106 : ¬feasible s106 := CensusHints.excluded (fun _=>false) (by simp) 8 s106 (by decide +kernel)

def s107 : Stage := ⟨159182205,422,97025344,96111133⟩
theorem deads107 : ¬feasible s107 := CensusHints.excluded (fun _=>false) (by simp) 8 s107 (by decide +kernel)

def s108 : Stage := ⟨172793985,458,105322048,104310187⟩
theorem deads108 : ¬feasible s108 := CensusHints.excluded (fun _=>false) (by simp) 8 s108 (by decide +kernel)

def s109 : Stage := ⟨154235445,362,94010176,93122509⟩
theorem deads109 : ¬feasible s109 := CensusHints.excluded (fun _=>false) (by simp) 8 s109 (by decide +kernel)

def s110 : Stage := ⟨169616265,398,103385152,102383311⟩
theorem deads110 : ¬feasible s110 := CensusHints.excluded (fun _=>false) (by simp) 8 s110 (by decide +kernel)

def s111 : Stage := ⟨179870145,422,109635136,108557179⟩
theorem deads111 : ¬feasible s111 := CensusHints.excluded (fun _=>false) (by simp) 8 s111 (by decide +kernel)

def s112 : Stage := ⟨195627705,398,119239744,118034263⟩
theorem deads112 : ¬feasible s112 := CensusHints.excluded (fun _=>false) (by simp) 8 s112 (by decide +kernel)

def s113 : Stage := ⟨207454065,422,126448192,125151907⟩
theorem deads113 : ¬feasible s113 := CensusHints.excluded (fun _=>false) (by simp) 8 s113 (by decide +kernel)

def s114 : Stage := ⟨91455,68,55744,55709⟩
private def kidss114 : List Stage := [s16]
private theorem prevs114 (s : Stage) (ok : decide (s∈kidss114)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss114,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads16
private def entrys114 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s114 x
  if CensusHints.valid s114 t 3 x 7962 then CensusHints.run [] (fun s=>decide (s∈kidss114)) 7 t else true
private theorem menu_eqs114 : CensusHints.run [] (fun s=>decide (s∈kidss114)) 8 s114=(wheel 68 7962).all entrys114 := by rfl
private theorem blocks114_0 : CensusWheelBlocks.block entrys114 4 0=true := by decide +kernel
private theorem blocks114_1 : CensusWheelBlocks.block entrys114 4 1=true := by decide +kernel
private theorem blocks114_2 : CensusWheelBlocks.block entrys114 4 2=true := by decide +kernel
private theorem blocks114_3 : CensusWheelBlocks.block entrys114 4 3=true := by decide +kernel
private theorem blocks114_4 : CensusWheelBlocks.block entrys114 4 4=true := by decide +kernel
private theorem blocks114_5 : CensusWheelBlocks.block entrys114 4 5=true := by decide +kernel
private theorem blocks114_6 : CensusWheelBlocks.block entrys114 4 6=true := by decide +kernel
private theorem blocks114_7 : CensusWheelBlocks.block entrys114 4 7=true := by decide +kernel
private theorem blocks114_8 : CensusWheelBlocks.block entrys114 4 8=true := by decide +kernel
private theorem blocks114_9 : CensusWheelBlocks.block entrys114 4 9=true := by decide +kernel
theorem deads114 : ¬feasible s114 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss114)) prevs114 8
  rw [menu_eqs114]
  apply CensusWheelBlocks.cover entrys114 68 7962 4 10 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks114_0
  · exact blocks114_1
  · exact blocks114_2
  · exact blocks114_3
  · exact blocks114_4
  · exact blocks114_5
  · exact blocks114_6
  · exact blocks114_7
  · exact blocks114_8
  · exact blocks114_9

def s115 : Stage := ⟨99645,74,121472,121249⟩
private def kidss115 : List Stage := [s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70]
private theorem prevs115 (s : Stage) (ok : decide (s∈kidss115)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss115,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads17
  · exact deads18
  · exact deads19
  · exact deads20
  · exact deads21
  · exact deads22
  · exact deads23
  · exact deads24
  · exact deads25
  · exact deads26
  · exact deads27
  · exact deads28
  · exact deads29
  · exact deads30
  · exact deads31
  · exact deads32
  · exact deads33
  · exact deads34
  · exact deads35
  · exact deads36
  · exact deads37
  · exact deads38
  · exact deads39
  · exact deads40
  · exact deads41
  · exact deads42
  · exact deads43
  · exact deads44
  · exact deads45
  · exact deads46
  · exact deads47
  · exact deads48
  · exact deads49
  · exact deads50
  · exact deads51
  · exact deads52
  · exact deads53
  · exact deads54
  · exact deads55
  · exact deads56
  · exact deads57
  · exact deads58
  · exact deads59
  · exact deads60
  · exact deads61
  · exact deads62
  · exact deads63
  · exact deads64
  · exact deads65
  · exact deads66
  · exact deads67
  · exact deads68
  · exact deads69
  · exact deads70
private def entrys115 (x : ℕ) : Bool :=
  let t:=CensusHints.nextStage s115 x
  if CensusHints.valid s115 t 3 x 3812 then CensusHints.run [] (fun s=>decide (s∈kidss115)) 8 t else true
private theorem menu_eqs115 : CensusHints.run [] (fun s=>decide (s∈kidss115)) 9 s115=(wheel 74 3812).all entrys115 := by rfl
private theorem blocks115_0 : CensusWheelBlocks.block entrys115 4 0=true := by decide +kernel
private theorem blocks115_1 : CensusWheelBlocks.block entrys115 4 1=true := by decide +kernel
private theorem blocks115_2 : CensusWheelBlocks.block entrys115 4 2=true := by decide +kernel
private theorem blocks115_3 : CensusWheelBlocks.block entrys115 4 3=true := by decide +kernel
private theorem blocks115_4 : CensusWheelBlocks.block entrys115 4 4=true := by decide +kernel
theorem deads115 : ¬feasible s115 := by
  apply CensusHints.excluded (fun s=>decide (s∈kidss115)) prevs115 9
  rw [menu_eqs115]
  apply CensusWheelBlocks.cover entrys115 74 3812 4 5 (by decide) (by decide)
  intro j hj
  interval_cases j
  · exact blocks115_0
  · exact blocks115_1
  · exact blocks115_2
  · exact blocks115_3
  · exact blocks115_4

def s116 : Stage := ⟨140595,104,3296,3277⟩
theorem deads116 : ¬feasible s116 := CensusHints.excluded (fun _=>false) (by simp) 7 s116 (by decide +kernel)

def s117 : Stage := ⟨165165,122,201344,199897⟩
private def kidss117 : List Stage := [s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88]
private theorem prevs117 (s : Stage) (ok : decide (s∈kidss117)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss117,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads71
  · exact deads72
  · exact deads73
  · exact deads74
  · exact deads75
  · exact deads76
  · exact deads77
  · exact deads78
  · exact deads79
  · exact deads80
  · exact deads81
  · exact deads82
  · exact deads83
  · exact deads84
  · exact deads85
  · exact deads86
  · exact deads87
  · exact deads88
theorem deads117 : ¬feasible s117 := CensusHints.excluded (fun s=>decide (s∈kidss117)) prevs117 9 s117 (by decide +kernel)

def s118 : Stage := ⟨206115,152,62816,62263⟩
theorem deads118 : ¬feasible s118 := CensusHints.excluded (fun _=>false) (by simp) 7 s118 (by decide +kernel)

def s119 : Stage := ⟨214305,158,261248,258883⟩
theorem deads119 : ¬feasible s119 := Census14Case157.excluded

def s120 : Stage := ⟨222495,164,135616,134357⟩
theorem deads120 : ¬feasible s120 := CensusHints.excluded (fun _=>false) (by simp) 8 s120 (by decide +kernel)

def s121 : Stage := ⟨263445,194,321152,317869⟩
private def kidss121 : List Stage := [s89,s90,s91,s92,s93,s94,s95,s96]
private theorem prevs121 (s : Stage) (ok : decide (s∈kidss121)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss121,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads89
  · exact deads90
  · exact deads91
  · exact deads92
  · exact deads93
  · exact deads94
  · exact deads95
  · exact deads96
theorem deads121 : ¬feasible s121 := CensusHints.excluded (fun s=>decide (s∈kidss121)) prevs121 9 s121 (by decide +kernel)

def s122 : Stage := ⟨288015,212,175552,173681⟩
theorem deads122 : ¬feasible s122 := CensusHints.excluded (fun _=>false) (by simp) 8 s122 (by decide +kernel)

def s123 : Stage := ⟨328965,242,401024,396517⟩
private def kidss123 : List Stage := [s97,s98,s99,s100,s101,s102,s103]
private theorem prevs123 (s : Stage) (ok : decide (s∈kidss123)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss123,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads97
  · exact deads98
  · exact deads99
  · exact deads100
  · exact deads101
  · exact deads102
  · exact deads103
theorem deads123 : ¬feasible s123 := CensusHints.excluded (fun s=>decide (s∈kidss123)) prevs123 9 s123 (by decide +kernel)

def s124 : Stage := ⟨378105,278,460928,455503⟩
private def kidss124 : List Stage := [s104,s105,s106,s107,s108]
private theorem prevs124 (s : Stage) (ok : decide (s∈kidss124)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss124,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact deads104
  · exact deads105
  · exact deads106
  · exact deads107
  · exact deads108
theorem deads124 : ¬feasible s124 := CensusHints.excluded (fun s=>decide (s∈kidss124)) prevs124 9 s124 (by decide +kernel)

def s125 : Stage := ⟨427245,314,520832,514489⟩
private def kidss125 : List Stage := [s109,s110,s111]
private theorem prevs125 (s : Stage) (ok : decide (s∈kidss125)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss125,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads109
  · exact deads110
  · exact deads111
theorem deads125 : ¬feasible s125 := CensusHints.excluded (fun s=>decide (s∈kidss125)) prevs125 9 s125 (by decide +kernel)

def s126 : Stage := ⟨492765,362,600704,593137⟩
private def kidss126 : List Stage := [s112,s113]
private theorem prevs126 (s : Stage) (ok : decide (s∈kidss126)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss126,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads112
  · exact deads113
theorem deads126 : ¬feasible s126 := CensusHints.excluded (fun s=>decide (s∈kidss126)) prevs126 9 s126 (by decide +kernel)

def s127 : Stage := ⟨509145,374,620672,612799⟩
theorem deads127 : ¬feasible s127 := CensusHints.excluded (fun _=>false) (by simp) 9 s127 (by decide +kernel)

def s128 : Stage := ⟨541905,398,660608,652123⟩
theorem deads128 : ¬feasible s128 := CensusHints.excluded (fun _=>false) (by simp) 9 s128 (by decide +kernel)

def s129 : Stage := ⟨574665,422,700544,691447⟩
theorem deads129 : ¬feasible s129 := CensusHints.excluded (fun _=>false) (by simp) 9 s129 (by decide +kernel)

def s130 : Stage := ⟨1365,14,3328,3277⟩
private def kidss130 : List Stage := [s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129]
private theorem prevs130 (s : Stage) (ok : decide (s∈kidss130)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss130,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads114
  · exact deads115
  · exact deads116
  · exact deads117
  · exact deads118
  · exact deads119
  · exact deads120
  · exact deads121
  · exact deads122
  · exact deads123
  · exact deads124
  · exact deads125
  · exact deads126
  · exact deads127
  · exact deads128
  · exact deads129
theorem deads130 : ¬feasible s130 := CensusHints.excluded (fun s=>decide (s∈kidss130)) prevs130 10 s130 (by decide +kernel)

theorem excluded : ¬feasible s130 := deads130
end ResolvedCensusFourteen

/- Classify all unitary perfect numbers with binary exponent at most thirteen.
The component verifier and its soundness theorem are in the public prerequisite. -/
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

/- Exclusions at three more binary exponents. At fourteen a prescribed
component makes the finite enumeration particularly short. -/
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

/- The branch certificate and the checked complement exhaust the binary
exponent fourteen. Thus the four smaller known numbers exhaust all
binary exponents through fifteen, without a bound on any odd component. -/
namespace FourteenClassification
open ComponentRefutation FixedExponentPrefix

theorem no_fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 2=14) : False := by
  have prior (s : Stage) (hit : decide (s=FourteenRemainder.first)=true) : ¬feasible s := by
    have same:=of_decide_eq_true hit
    subst s
    exact ResolvedCensusFourteen.excluded
  exact sound _ prior 16 _ FourteenRemainder.outside (initial hn e)

theorem through_fifteen (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2≤15 ↔ n∈four := by
  constructor
  · rintro ⟨hn,cap⟩
    have shrink (a : ℕ) (h : a≤15) (no14 : a≠14) (no15 : a≠15) : a≤13:=by omega
    exact (through_thirteen n).mp ⟨hn,shrink _ cap (no_fourteen hn)
      (FixedComponentExclusions.fifteen_seventeen hn).1⟩
  · intro m
    obtain ⟨hn,cap⟩:=(through_thirteen n).mpr m
    exact ⟨hn,by omega⟩

end FourteenClassification

/- An odd component of size three is necessary in several binary-exponent
classes. In the Fermat-prime case this forces its exponent to be even. -/
namespace ForcedThree
open ComponentCensus CensusFamilies OneSuccessor

theorem necessary {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (exp : n.factorization 2=a)
    (none : ¬ComponentRefutation.feasible ⟨1,5,2^(a+1),2^a+1⟩) : n.factorization 3=1 := by
  obtain ⟨info,pair,_,bal,_⟩:=data hn
  rw [exp] at bal
  by_contra nope
  have missing : 3∉parts n := by
    intro mem
    obtain ⟨p,mp,eq⟩:=Finset.mem_image.mp mem
    have mm:=Finset.mem_of_mem_erase mp
    have prime:=Nat.prime_of_mem_primeFactors mm
    have ep:=prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mm)
    change p^(n.factorization p)=3 at eq
    have small : p∣3:=eq ▸ dvd_pow_self p ep.ne'
    have same:=(Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp small
    subst p
    have grow:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤n.factorization 3 by omega)
    omega
  have floor : ∀x∈parts n,5≤x := by
    intro x m
    have gt:=(info x m).1
    have o:=Nat.odd_iff.mp (info x m).2.1
    have ne : x≠3:=fun e=>missing (e ▸ m)
    omega
  have ap : 0<a:=exp ▸ exponent_pos hn
  have odd : Odd (2^a+1):=Nat.odd_iff.mpr (by have :=dvd_pow_self 2 ap.ne';omega)
  exact none ⟨parts n,info,pair,Nat.coprime_one_left _,floor,Nat.two_pow_pos _,
    Nat.succ_pos _,(Nat.coprime_two_left.mpr odd).pow_left _,bal⟩

end ForcedThree

namespace ForcedThree
open ComponentCensus CensusFamilies OneSuccessor

set_option maxRecDepth 65000
set_option maxHeartbeats 6500000

theorem fermat_even_of_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 2=16)
    (one : n.factorization 3=1) :
    0<n.factorization 65537 ∧ Even (n.factorization 65537) := by
  have ap:=exponent_pos hn
  have fp : Nat.Prime 65537:=by norm_num1
  have dv : 65537∣n:=by
    have seedDiv:=seed_dvd_number hn ap
    simpa [seed,e] using seedDiv
  have mem:=Nat.mem_primeFactors.mpr ⟨fp,dv,hn.2.ne'⟩
  refine ⟨fp.factorization_pos_of_dvd hn.2.ne' dv,?_⟩
  by_contra notEven
  have odd : Odd (n.factorization 65537):=Nat.not_even_iff_odd.mp notEven
  have divides : 65537+1∣65537^(n.factorization 65537)+1:=by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (65537:ℕ) 1
  have sh:=OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have tail : (1+65537^(n.factorization 65537))∣2*n:= sh ▸
    Finset.dvd_prod_of_mem (fun p : ℕ=>1+p^n.factorization p) mem
  have nine : 9∣2*n:=(dvd_trans (show 9∣65537+1 by decide) divides).trans (by rwa [Nat.add_comm])
  have dn : 3^2∣n:=(show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left nine
  have big:=(Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp dn
  omega

end ForcedThree

namespace ResolvedCensus16
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def s0 : Stage := ⟨37182145,24,16997552,15925491⟩
theorem deads0 : ¬feasible s0 := CensusHints.excluded (fun _=>false) (by simp) 6 s0 (by decide +kernel)

def s1 : Stage := ⟨59814755,38,5756608,5308497⟩
theorem deads1 : ¬feasible s1 := CensusHints.excluded (fun _=>false) (by simp) 8 s1 (by decide +kernel)

def s2 : Stage := ⟨56751695,30,51887264,47776473⟩
theorem deads2 : ¬feasible s2 := CensusHints.excluded (fun _=>false) (by simp) 7 s2 (by decide +kernel)

def s3 : Stage := ⟨91296205,38,333883264,302584329⟩
theorem deads3 : ¬feasible s3 := CensusHints.excluded (fun _=>false) (by simp) 9 s3 (by decide +kernel)

def s4 : Stage := ⟨1666665,38,1354496,1245203⟩
theorem deads4 : ¬feasible s4 := CensusHints.excluded (fun _=>false) (by simp) 10 s4 (by decide +kernel)

def s5 : Stage := ⟨1616615,20,5912192,5308497⟩
private def kidss5 : List Stage := [s0,s1]
private theorem prevs5 (s : Stage) (ok : decide (s∈kidss5)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss5,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads0
  · exact deads1
theorem deads5 : ¬feasible s5 := CensusHints.excluded (fun s=>decide (s∈kidss5)) prevs5 9 s5 (by decide +kernel)

def s6 : Stage := ⟨1956955,24,17892160,15925491⟩
private def kidss6 : List Stage := [s2]
private theorem prevs6 (s : Stage) (ok : decide (s∈kidss6)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss6,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads2
theorem deads6 : ¬feasible s6 := CensusHints.excluded (fun s=>decide (s∈kidss6)) prevs6 8 s6 (by decide +kernel)

def s7 : Stage := ⟨2467465,30,18047744,15925491⟩
private def kidss7 : List Stage := [s3]
private theorem prevs7 (s : Stage) (ok : decide (s∈kidss7)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss7,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads3
theorem deads7 : ¬feasible s7 := CensusHints.excluded (fun s=>decide (s∈kidss7)) prevs7 10 s7 (by decide +kernel)

def s8 : Stage := ⟨45045,14,73216,65537⟩
private def kidss8 : List Stage := [s4]
private theorem prevs8 (s : Stage) (ok : decide (s∈kidss8)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss8,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads4
theorem deads8 : ¬feasible s8 := CensusHints.excluded (fun s=>decide (s∈kidss8)) prevs8 11 s8 (by decide +kernel)

def s9 : Stage := ⟨85085,18,6223360,5308497⟩
private def kidss9 : List Stage := [s5,s6,s7]
private theorem prevs9 (s : Stage) (ok : decide (s∈kidss9)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads5
  · exact deads6
  · exact deads7
theorem deads9 : ¬feasible s9 := CensusHints.excluded (fun s=>decide (s∈kidss9)) prevs9 11 s9 (by decide +kernel)

def s10 : Stage := ⟨3465,12,78848,65537⟩
private def kidss10 : List Stage := [s8]
private theorem prevs10 (s : Stage) (ok : decide (s∈kidss10)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss10,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads8
theorem deads10 : ¬feasible s10 := CensusHints.excluded (fun s=>decide (s∈kidss10)) prevs10 12 s10 (by decide +kernel)

def s11 : Stage := ⟨4095,14,79872,65537⟩
theorem deads11 : ¬feasible s11 := CensusHints.excluded (fun _=>false) (by simp) 13 s11 (by decide +kernel)

def s12 : Stage := ⟨5005,14,732160,589833⟩
private def kidss12 : List Stage := [s9]
private theorem prevs12 (s : Stage) (ok : decide (s∈kidss12)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss12,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads9
theorem deads12 : ¬feasible s12 := CensusHints.excluded (fun s=>decide (s∈kidss12)) prevs12 12 s12 (by decide +kernel)

def s13 : Stage := ⟨6545,18,6702080,5308497⟩
theorem deads13 : ¬feasible s13 := CensusHints.excluded (fun _=>false) (by simp) 12 s13 (by decide +kernel)

def s14 : Stage := ⟨7735,18,2263040,1769499⟩
theorem deads14 : ¬feasible s14 := CensusHints.excluded (fun _=>false) (by simp) 13 s14 (by decide +kernel)

def s15 : Stage := ⟨12155,18,49786880,37159479⟩
theorem deads15 : ¬feasible s15 := CensusHints.excluded (fun _=>false) (by simp) 14 s15 (by decide +kernel)

def s16 : Stage := ⟨315,10,86016,65537⟩
private def kidss16 : List Stage := [s10,s11]
private theorem prevs16 (s : Stage) (ok : decide (s∈kidss16)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss16,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads10
  · exact deads11
theorem deads16 : ¬feasible s16 := CensusHints.excluded (fun s=>decide (s∈kidss16)) prevs16 14 s16 (by decide +kernel)

def s17 : Stage := ⟨385,12,788480,589833⟩
private def kidss17 : List Stage := [s12,s13]
private theorem prevs17 (s : Stage) (ok : decide (s∈kidss17)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss17,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads12
  · exact deads13
theorem deads17 : ¬feasible s17 := CensusHints.excluded (fun s=>decide (s∈kidss17)) prevs17 13 s17 (by decide +kernel)

def s18 : Stage := ⟨455,14,266240,196611⟩
private def kidss18 : List Stage := [s14]
private theorem prevs18 (s : Stage) (ok : decide (s∈kidss18)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss18,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads14
theorem deads18 : ¬feasible s18 := CensusHints.excluded (fun s=>decide (s∈kidss18)) prevs18 14 s18 (by decide +kernel)

def s19 : Stage := ⟨595,18,2437120,1769499⟩
theorem deads19 : ¬feasible s19 := CensusHints.excluded (fun _=>false) (by simp) 14 s19 (by decide +kernel)

def s20 : Stage := ⟨715,14,5857280,4128831⟩
private def kidss20 : List Stage := [s15]
private theorem prevs20 (s : Stage) (ok : decide (s∈kidss20)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss20,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads15
theorem deads20 : ¬feasible s20 := CensusHints.excluded (fun s=>decide (s∈kidss20)) prevs20 15 s20 (by decide +kernel)

def s21 : Stage := ⟨1105,18,18104320,12386493⟩
theorem deads21 : ¬feasible s21 := CensusHints.excluded (fun _=>false) (by simp) 16 s21 (by decide +kernel)

def s22 : Stage := ⟨693,12,473088,327685⟩
theorem deads22 : ¬feasible s22 := CensusHints.excluded (fun _=>false) (by simp) 13 s22 (by decide +kernel)

def s23 : Stage := ⟨819,14,479232,327685⟩
theorem deads23 : ¬feasible s23 := CensusHints.excluded (fun _=>false) (by simp) 14 s23 (by decide +kernel)

def s24 : Stage := ⟨1001,14,292864,196611⟩
theorem deads24 : ¬feasible s24 := CensusHints.excluded (fun _=>false) (by simp) 13 s24 (by decide +kernel)

def s25 : Stage := ⟨35,8,286720,196611⟩
private def kidss25 : List Stage := [s16,s17,s18,s19]
private theorem prevs25 (s : Stage) (ok : decide (s∈kidss25)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss25,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact deads16
  · exact deads17
  · exact deads18
  · exact deads19
theorem deads25 : ¬feasible s25 := CensusHints.excluded (fun s=>decide (s∈kidss25)) prevs25 15 s25 (by decide +kernel)

def s26 : Stage := ⟨45,10,98304,65537⟩
theorem deads26 : ¬feasible s26 := CensusHints.excluded (fun _=>false) (by simp) 17 s26 (by decide +kernel)

def s27 : Stage := ⟨55,12,901120,589833⟩
private def kidss27 : List Stage := [s20]
private theorem prevs27 (s : Stage) (ok : decide (s∈kidss27)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss27,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads20
theorem deads27 : ¬feasible s27 := CensusHints.excluded (fun s=>decide (s∈kidss27)) prevs27 16 s27 (by decide +kernel)

def s28 : Stage := ⟨65,14,2129920,1376277⟩
private def kidss28 : List Stage := [s21]
private theorem prevs28 (s : Stage) (ok : decide (s∈kidss28)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss28,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads21
theorem deads28 : ¬feasible s28 := CensusHints.excluded (fun s=>decide (s∈kidss28)) prevs28 17 s28 (by decide +kernel)

def s29 : Stage := ⟨63,10,516096,327685⟩
private def kidss29 : List Stage := [s22,s23]
private theorem prevs29 (s : Stage) (ok : decide (s∈kidss29)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss29,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads22
  · exact deads23
theorem deads29 : ¬feasible s29 := CensusHints.excluded (fun s=>decide (s∈kidss29)) prevs29 15 s29 (by decide +kernel)

def s30 : Stage := ⟨77,12,315392,196611⟩
private def kidss30 : List Stage := [s24]
private theorem prevs30 (s : Stage) (ok : decide (s∈kidss30)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss30,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads24
theorem deads30 : ¬feasible s30 := CensusHints.excluded (fun s=>decide (s∈kidss30)) prevs30 14 s30 (by decide +kernel)

def s31 : Stage := ⟨91,14,106496,65537⟩
theorem deads31 : ¬feasible s31 := CensusHints.excluded (fun _=>false) (by simp) 15 s31 (by decide +kernel)

def s32 : Stage := ⟨99,12,540672,327685⟩
theorem deads32 : ¬feasible s32 := CensusHints.excluded (fun _=>false) (by simp) 16 s32 (by decide +kernel)

def s33 : Stage := ⟨117,14,3833856,2293795⟩
theorem deads33 : ¬feasible s33 := CensusHints.excluded (fun _=>false) (by simp) 17 s33 (by decide +kernel)

def s34 : Stage := ⟨143,14,2342912,1376277⟩
theorem deads34 : ¬feasible s34 := CensusHints.excluded (fun _=>false) (by simp) 16 s34 (by decide +kernel)

def s35 : Stage := ⟨5,6,327680,196611⟩
private def kidss35 : List Stage := [s25,s26,s27,s28]
private theorem prevs35 (s : Stage) (ok : decide (s∈kidss35)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss35,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact deads25
  · exact deads26
  · exact deads27
  · exact deads28
theorem deads35 : ¬feasible s35 := CensusHints.excluded (fun s=>decide (s∈kidss35)) prevs35 18 s35 (by decide +kernel)

def s36 : Stage := ⟨7,8,114688,65537⟩
private def kidss36 : List Stage := [s29,s30,s31]
private theorem prevs36 (s : Stage) (ok : decide (s∈kidss36)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss36,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads29
  · exact deads30
  · exact deads31
theorem deads36 : ¬feasible s36 := CensusHints.excluded (fun s=>decide (s∈kidss36)) prevs36 16 s36 (by decide +kernel)

def s37 : Stage := ⟨9,10,589824,327685⟩
private def kidss37 : List Stage := [s32,s33]
private theorem prevs37 (s : Stage) (ok : decide (s∈kidss37)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss37,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads32
  · exact deads33
theorem deads37 : ¬feasible s37 := CensusHints.excluded (fun s=>decide (s∈kidss37)) prevs37 18 s37 (by decide +kernel)

def s38 : Stage := ⟨11,12,360448,196611⟩
private def kidss38 : List Stage := [s34]
private theorem prevs38 (s : Stage) (ok : decide (s∈kidss38)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss38,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads34
theorem deads38 : ¬feasible s38 := CensusHints.excluded (fun s=>decide (s∈kidss38)) prevs38 17 s38 (by decide +kernel)

def s39 : Stage := ⟨13,14,851968,458759⟩
theorem deads39 : ¬feasible s39 := CensusHints.excluded (fun _=>false) (by simp) 18 s39 (by decide +kernel)

def s40 : Stage := ⟨1,5,131072,65537⟩
private def kidss40 : List Stage := [s35,s36,s37,s38,s39]
private theorem prevs40 (s : Stage) (ok : decide (s∈kidss40)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss40,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact deads35
  · exact deads36
  · exact deads37
  · exact deads38
  · exact deads39
theorem deads40 : ¬feasible s40 := CensusHints.excluded (fun s=>decide (s∈kidss40)) prevs40 19 s40 (by decide +kernel)

theorem excluded : ¬feasible s40 := deads40
end ResolvedCensus16

/- The steps of this fixed-exponent census are checked at their exact numeric states. -/
namespace ResolvedCensus18
open ComponentRefutation
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 100000

def s0 : Stage := ⟨72407335,38,550528,503253⟩
theorem deads0 : ¬feasible s0 := CensusHints.excluded (fun _=>false) (by simp) 9 s0 (by decide +kernel)

def s1 : Stage := ⟨1956955,24,1101056,980019⟩
private def kidss1 : List Stage := [s0]
private theorem prevs1 (s : Stage) (ok : decide (s∈kidss1)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss1,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads0
theorem deads1 : ¬feasible s1 := CensusHints.excluded (fun s=>decide (s∈kidss1)) prevs1 10 s1 (by decide +kernel)

def s2 : Stage := ⟨3148145,38,191488,167751⟩
theorem deads2 : ¬feasible s2 := CensusHints.excluded (fun _=>false) (by simp) 12 s2 (by decide +kernel)

def s3 : Stage := ⟨85085,18,382976,326673⟩
private def kidss3 : List Stage := [s1,s2]
private theorem prevs3 (s : Stage) (ok : decide (s∈kidss3)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss3,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads1
  · exact deads2
theorem deads3 : ¬feasible s3 := CensusHints.excluded (fun s=>decide (s∈kidss3)) prevs3 13 s3 (by decide +kernel)

def s4 : Stage := ⟨5005,14,45056,36297⟩
private def kidss4 : List Stage := [s3]
private theorem prevs4 (s : Stage) (ok : decide (s∈kidss4)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss4,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads3
theorem deads4 : ¬feasible s4 := CensusHints.excluded (fun s=>decide (s∈kidss4)) prevs4 14 s4 (by decide +kernel)

def s5 : Stage := ⟨6545,18,5361664,4246749⟩
theorem deads5 : ¬feasible s5 := CensusHints.excluded (fun _=>false) (by simp) 14 s5 (by decide +kernel)

def s6 : Stage := ⟨7735,18,139264,108891⟩
theorem deads6 : ¬feasible s6 := CensusHints.excluded (fun _=>false) (by simp) 15 s6 (by decide +kernel)

def s7 : Stage := ⟨12155,18,3063808,2286711⟩
theorem deads7 : ¬feasible s7 := CensusHints.excluded (fun _=>false) (by simp) 16 s7 (by decide +kernel)

def s8 : Stage := ⟨9009,14,135168,100825⟩
theorem deads8 : ¬feasible s8 := CensusHints.excluded (fun _=>false) (by simp) 14 s8 (by decide +kernel)

def s9 : Stage := ⟨385,12,630784,471861⟩
private def kidss9 : List Stage := [s4,s5]
private theorem prevs9 (s : Stage) (ok : decide (s∈kidss9)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss9,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads4
  · exact deads5
theorem deads9 : ¬feasible s9 := CensusHints.excluded (fun s=>decide (s∈kidss9)) prevs9 15 s9 (by decide +kernel)

def s10 : Stage := ⟨455,14,16384,12099⟩
private def kidss10 : List Stage := [s6]
private theorem prevs10 (s : Stage) (ok : decide (s∈kidss10)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss10,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads6
theorem deads10 : ¬feasible s10 := CensusHints.excluded (fun s=>decide (s∈kidss10)) prevs10 16 s10 (by decide +kernel)

def s11 : Stage := ⟨595,18,1949696,1415583⟩
theorem deads11 : ¬feasible s11 := CensusHints.excluded (fun _=>false) (by simp) 16 s11 (by decide +kernel)

def s12 : Stage := ⟨715,14,360448,254079⟩
private def kidss12 : List Stage := [s7]
private theorem prevs12 (s : Stage) (ok : decide (s∈kidss12)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss12,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads7
theorem deads12 : ¬feasible s12 := CensusHints.excluded (fun s=>decide (s∈kidss12)) prevs12 17 s12 (by decide +kernel)

def s13 : Stage := ⟨1105,18,1114112,762237⟩
theorem deads13 : ¬feasible s13 := CensusHints.excluded (fun _=>false) (by simp) 18 s13 (by decide +kernel)

def s14 : Stage := ⟨693,12,1892352,1310725⟩
private def kidss14 : List Stage := [s8]
private theorem prevs14 (s : Stage) (ok : decide (s∈kidss14)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss14,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads8
theorem deads14 : ¬feasible s14 := CensusHints.excluded (fun s=>decide (s∈kidss14)) prevs14 15 s14 (by decide +kernel)

def s15 : Stage := ⟨819,14,147456,100825⟩
theorem deads15 : ¬feasible s15 := CensusHints.excluded (fun _=>false) (by simp) 16 s15 (by decide +kernel)

def s16 : Stage := ⟨1001,14,90112,60495⟩
theorem deads16 : ¬feasible s16 := CensusHints.excluded (fun _=>false) (by simp) 15 s16 (by decide +kernel)

def s17 : Stage := ⟨1309,18,10723328,7077915⟩
theorem deads17 : ¬feasible s17 := CensusHints.excluded (fun _=>false) (by simp) 15 s17 (by decide +kernel)

def s18 : Stage := ⟨35,8,229376,157287⟩
private def kidss18 : List Stage := [s9,s10,s11]
private theorem prevs18 (s : Stage) (ok : decide (s∈kidss18)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss18,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads9
  · exact deads10
  · exact deads11
theorem deads18 : ¬feasible s18 := CensusHints.excluded (fun s=>decide (s∈kidss18)) prevs18 17 s18 (by decide +kernel)

def s19 : Stage := ⟨55,12,720896,471861⟩
private def kidss19 : List Stage := [s12]
private theorem prevs19 (s : Stage) (ok : decide (s∈kidss19)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss19,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads12
theorem deads19 : ¬feasible s19 := CensusHints.excluded (fun s=>decide (s∈kidss19)) prevs19 18 s19 (by decide +kernel)

def s20 : Stage := ⟨65,14,131072,84693⟩
private def kidss20 : List Stage := [s13]
private theorem prevs20 (s : Stage) (ok : decide (s∈kidss20)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss20,List.mem_cons,List.not_mem_nil,or_false] at mem
  exact mem ▸ deads13
theorem deads20 : ¬feasible s20 := CensusHints.excluded (fun s=>decide (s∈kidss20)) prevs20 19 s20 (by decide +kernel)

def s21 : Stage := ⟨63,10,2064384,1310725⟩
private def kidss21 : List Stage := [s14,s15]
private theorem prevs21 (s : Stage) (ok : decide (s∈kidss21)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss21,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads14
  · exact deads15
theorem deads21 : ¬feasible s21 := CensusHints.excluded (fun s=>decide (s∈kidss21)) prevs21 17 s21 (by decide +kernel)

def s22 : Stage := ⟨77,12,1261568,786435⟩
private def kidss22 : List Stage := [s16,s17]
private theorem prevs22 (s : Stage) (ok : decide (s∈kidss22)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss22,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads16
  · exact deads17
theorem deads22 : ¬feasible s22 := CensusHints.excluded (fun s=>decide (s∈kidss22)) prevs22 16 s22 (by decide +kernel)

def s23 : Stage := ⟨91,14,32768,20165⟩
theorem deads23 : ¬feasible s23 := CensusHints.excluded (fun _=>false) (by simp) 17 s23 (by decide +kernel)

def s24 : Stage := ⟨119,18,3899392,2359305⟩
theorem deads24 : ¬feasible s24 := CensusHints.excluded (fun _=>false) (by simp) 17 s24 (by decide +kernel)

def s25 : Stage := ⟨99,12,2162688,1310725⟩
theorem deads25 : ¬feasible s25 := CensusHints.excluded (fun _=>false) (by simp) 18 s25 (by decide +kernel)

def s26 : Stage := ⟨117,14,1179648,705775⟩
theorem deads26 : ¬feasible s26 := CensusHints.excluded (fun _=>false) (by simp) 19 s26 (by decide +kernel)

def s27 : Stage := ⟨143,14,720896,423465⟩
theorem deads27 : ¬feasible s27 := CensusHints.excluded (fun _=>false) (by simp) 18 s27 (by decide +kernel)

def s28 : Stage := ⟨187,18,12255232,7077915⟩
theorem deads28 : ¬feasible s28 := CensusHints.excluded (fun _=>false) (by simp) 18 s28 (by decide +kernel)

def s29 : Stage := ⟨5,6,262144,157287⟩
private def kidss29 : List Stage := [s18,s19,s20]
private theorem prevs29 (s : Stage) (ok : decide (s∈kidss29)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss29,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact deads18
  · exact deads19
  · exact deads20
theorem deads29 : ¬feasible s29 := CensusHints.excluded (fun s=>decide (s∈kidss29)) prevs29 20 s29 (by decide +kernel)

def s30 : Stage := ⟨7,8,458752,262145⟩
private def kidss30 : List Stage := [s21,s22,s23,s24]
private theorem prevs30 (s : Stage) (ok : decide (s∈kidss30)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss30,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact deads21
  · exact deads22
  · exact deads23
  · exact deads24
theorem deads30 : ¬feasible s30 := CensusHints.excluded (fun s=>decide (s∈kidss30)) prevs30 18 s30 (by decide +kernel)

def s31 : Stage := ⟨9,10,2359296,1310725⟩
private def kidss31 : List Stage := [s25,s26]
private theorem prevs31 (s : Stage) (ok : decide (s∈kidss31)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss31,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads25
  · exact deads26
theorem deads31 : ¬feasible s31 := CensusHints.excluded (fun s=>decide (s∈kidss31)) prevs31 20 s31 (by decide +kernel)

def s32 : Stage := ⟨11,12,1441792,786435⟩
private def kidss32 : List Stage := [s27,s28]
private theorem prevs32 (s : Stage) (ok : decide (s∈kidss32)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss32,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact deads27
  · exact deads28
theorem deads32 : ¬feasible s32 := CensusHints.excluded (fun s=>decide (s∈kidss32)) prevs32 19 s32 (by decide +kernel)

def s33 : Stage := ⟨13,14,262144,141155⟩
theorem deads33 : ¬feasible s33 := CensusHints.excluded (fun _=>false) (by simp) 20 s33 (by decide +kernel)

def s34 : Stage := ⟨17,18,4456448,2359305⟩
theorem deads34 : ¬feasible s34 := CensusHints.excluded (fun _=>false) (by simp) 20 s34 (by decide +kernel)

def s35 : Stage := ⟨1,5,524288,262145⟩
private def kidss35 : List Stage := [s29,s30,s31,s32,s33,s34]
private theorem prevs35 (s : Stage) (ok : decide (s∈kidss35)=true) : ¬feasible s := by
  have mem:=of_decide_eq_true ok
  simp only [kidss35,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact deads29
  · exact deads30
  · exact deads31
  · exact deads32
  · exact deads33
  · exact deads34
theorem deads35 : ¬feasible s35 := CensusHints.excluded (fun s=>decide (s∈kidss35)) prevs35 21 s35 (by decide +kernel)

theorem excluded : ¬feasible s35 := deads35
end ResolvedCensus18

/- The full prime power at three is exactly three at binary exponents
sixteen and eighteen. The forced Fermat prime at sixteen occurs evenly. -/
namespace CertifiedSimpleThree

theorem at_sixteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 2=16) :
    n.factorization 3=1 := ForcedThree.necessary hn e ResolvedCensus16.excluded

theorem at_eighteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 2=18) :
    n.factorization 3=1 := ForcedThree.necessary hn e ResolvedCensus18.excluded

theorem fermat_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (e : n.factorization 2=16) :
    0<n.factorization 65537 ∧ Even (n.factorization 65537) :=
  ForcedThree.fermat_even_of_three hn e (at_sixteen hn e)

end CertifiedSimpleThree

#print axioms FourteenClassification.no_fourteen
#print axioms FourteenClassification.through_fifteen
#print axioms CertifiedSimpleThree.at_sixteen
#print axioms CertifiedSimpleThree.at_eighteen
#print axioms CertifiedSimpleThree.fermat_even
