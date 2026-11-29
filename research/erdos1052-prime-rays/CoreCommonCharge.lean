import CoreSaturation
import CoreMersenneRoot
import OddCoreOmegaExact

/-! Common terminal factors for several actual unitary perfect numbers with
the same repeated odd core and a shared divisor of their binary exponents.
The smaller-seed realization criterion is CoreSaturation.at_odd_divisor.
The exact normalization, its telescoping identity and the neutral Mersenne
estimate come from the fixed-core comparison. The exponent-one argument
uses @ubuwaits's disjoint ordinary support and the first odd layer bound. -/

namespace CoreCommonCharge
open CorePair CoreNormalForm CoreSaturation

def quotient (g t : ℕ) := (2^(g*t)+1)/(2^g+1)
def deficit (c g : ℕ) := c / ordCompl[2] (terminal c g)
def At (c g n : ℕ) := Erdos1052.IsUnitaryPerfect n ∧ core n=c ∧ n.factorization 2=g

private theorem seed_eq {g t : ℕ} (ot : Odd t) : (2^g+1)*quotient g t=2^(g*t)+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow,←pow_mul] using ot.nat_add_dvd_pow_add_pow ((2:ℕ)^g) 1

private theorem quotient_pos {g t : ℕ} (ot : Odd t) : 0<quotient g t := by
  have e := seed_eq (g:=g) ot
  by_contra! h
  have z : quotient g t=0 := by omega
  simp [z] at e

private theorem oddpart_of_odd {v : ℕ} (h : Odd v) : ordCompl[2] v=v :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    (.inr (fun d=>Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr d)))

private theorem terminal_pos (c g : ℕ) : 0<terminal c g := Nat.mul_pos (positive ..) (positive ..)

/-- The full terminal product, including all powers of 2. -/
theorem quotient_budget {m c g t : ℕ} (h : At c (g*t) m) (hg : 0<g) (ot : Odd t) :
    terminal c g*evaluate c false (quotient g t)=2^(g*t+1)*c := by
  obtain ⟨hm,sc,eq⟩ := h
  have b := (balance hm eq (Nat.mul_pos hg ot.pos)).2
  rw [sc,←seed_eq (g:=g) ot,mul c false (by positivity) (quotient_pos ot)] at b
  simpa [terminal,Nat.mul_assoc] using b

/-- All endpoints have exactly the same odd terminal charge, determined
solely by the fixed core and the common exponent. -/
theorem exact_charge {m c g t : ℕ} (h : At c (g*t) m) (hg : 0<g) (ot : Odd t) :
    ordCompl[2] (terminal c g)*ordCompl[2] (evaluate c false (quotient g t))=c ∧
    ordCompl[2] (evaluate c false (quotient g t))=deficit c g := by
  obtain ⟨oc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose h.1
  change Odd (core m) at oc
  rw [h.2.1] at oc
  have e := congrArg (fun x : ℕ=>ordCompl[2] x) (quotient_budget h hg ot)
  change ordCompl[2] (terminal c g*evaluate c false (quotient g t))=ordCompl[2] (2^(g*t+1)*c) at e
  rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,oddpart_of_odd oc] at e
  refine ⟨e,?_⟩
  exact ((Nat.mul_div_cancel_left _ (Nat.ordCompl_pos 2 (terminal_pos c g).ne')).symm).trans
    (congrArg (fun x : ℕ=>x / ordCompl[2] (terminal c g)) e)

/-- A common lower exponent is realized if and only if the fixed odd
deficit is one, as soon as there is an actual larger endpoint. -/
theorem realizes_iff_unit {m c g t : ℕ} (h : At c (g*t) m) (hg : 0<g) (ot : Odd t) :
    (∃n,At c g n) ↔ deficit c g=1 := by
  obtain ⟨oc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose h.1
  change Odd (core m) at oc
  rw [h.2.1] at oc
  constructor
  · rintro ⟨n,hn,sc,ng⟩
    have b := (balance hn ng hg).2
    rw [sc] at b
    change terminal c g=2^(g+1)*c at b
    unfold deficit
    rw [b,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,oddpart_of_odd oc,Nat.div_self oc.pos]
  · intro miss
    obtain ⟨e,ev⟩ := exact_charge h hg ot
    rw [ev,miss,Nat.mul_one] at e
    have yes : c∣terminal c g := e.symm.dvd.trans (Nat.ordCompl_dvd (terminal c g) 2)
    have sat : core m∣terminal (core m) g := h.2.1 ▸ yes
    obtain ⟨n,hn,sc,ng,_⟩ := (at_odd_divisor h.1 hg h.2.2 ot).mpr sat
    exact ⟨n,hn,sc.trans h.2.1,ng⟩

/-- For a prime of the fixed core, the original input and the shifted
ordinary factors contribute additively to the exact terminal valuation. -/
theorem raw_and_shifted {c x p : ℕ} (px : 0<x) (pp : p.Prime) (pc : p∣c) :
    (evaluate c false x).factorization p=x.factorization p+(shift (evaluate c true x)).factorization p := by
  let t := evaluate c true x
  have pt : 0<t := positive ..
  have pst : 0<shift t := by
    apply List.prod_pos
    intro z hz
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
    omega
  have h := congrArg (fun z : ℕ=>z.factorization p) (telescoping c px)
  change (x*shift t).factorization p=(evaluate c false x*t).factorization p at h
  have out : ¬p∣t := fun d=>pp.not_dvd_one ((trace_coprime c x).gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right pc _) d)
  rw [Nat.factorization_mul px.ne' pst.ne',Nat.factorization_mul (positive ..).ne' pt.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd out,add_zero] at h
  exact h.symm

/-- The odd p-adic charge counts the entire missing multiplicity. -/
theorem valuation {m c g t p : ℕ} (h : At c (g*t) m) (hg : 0<g) (ot : Odd t)
    (p2 : p≠2) : (terminal c g).factorization p+
      (evaluate c false (quotient g t)).factorization p=c.factorization p := by
  obtain ⟨oc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose h.1
  change Odd (core m) at oc
  rw [h.2.1] at oc
  have e := congrArg (fun x : ℕ=>x.factorization p) (quotient_budget h hg ot)
  change (terminal c g*evaluate c false (quotient g t)).factorization p=(2^(g*t+1)*c).factorization p at e
  rw [Nat.factorization_mul (terminal_pos c g).ne' (positive ..).ne',Nat.factorization_mul
    (by positivity : (2:ℕ)^(g*t+1)≠0) oc.pos.ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_apply,if_neg p2.symm,zero_add] at e
  exact e

/-- If the terminal prime p is absent from the raw quotient, some ordinary
prime in the quotient trace supplies p via its successor. -/
private theorem source_of_product {c x p : ℕ} (px : 0<x) (pp : p.Prime)
    (charge : p∣evaluate c false x*evaluate c true x) (absent : ¬p∣x) : ∃r,r.Prime ∧ r∣evaluate c true x ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1 := by
  let t := evaluate c true x
  have e := telescoping c px
  have div : p∣x*shift t := e ▸ charge
  have sd : p∣shift t := (pp.dvd_mul.mp div).resolve_left absent
  obtain ⟨u,hu,pu⟩ := pp.prime.dvd_prod_iff.mp sd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  have prime := Nat.prime_of_mem_primeFactorsList hr
  have rt := Nat.dvd_of_mem_primeFactorsList hr
  have cp := trace_coprime c x
  have dis : ¬r∣2*c := fun z=>prime.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd z rt)
  exact ⟨r,prime,rt,fun e=>dis (e ▸ dvd_mul_right 2 c),fun z=>dis (dvd_mul_of_dvd_right z _),by simpa [Nat.add_comm] using pu⟩

theorem downstream {c x p : ℕ} (px : 0<x) (pp : p.Prime) (charge : p∣evaluate c false x)
    (absent : ¬p∣x) : ∃r,r.Prime ∧ r∣evaluate c true x ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1 :=
  source_of_product px pp (dvd_mul_of_dvd_left charge _) absent

theorem trace_downstream {c x p : ℕ} (px : 0<x) (pp : p.Prime) (charge : p∣evaluate c true x)
    (absent : ¬p∣x) : ∃r,r.Prime ∧ r∣evaluate c true x ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1 :=
  source_of_product px pp (dvd_mul_of_dvd_right charge _) absent

theorem trace_dvd_number {g t m c : ℕ} (h : At c (g*t) m) (hg : 0<g) (ot : Odd t) :
    evaluate c true (quotient g t)∣m := by
  have v := (balance h.1 h.2.2 (Nat.mul_pos hg ot.pos)).1
  rw [h.2.1,←seed_eq (g:=g) ot,mul c true (by positivity) (quotient_pos ot)] at v
  rw [v]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

/-- The quotient trace is precisely the new odd simple factor of the
larger number whenever the lower exponent is also realized. -/
theorem extension_trace {c g t n m : ℕ} (lo : At c g n) (hi : At c (g*t) m)
    (hg : 0<g) (ot : Odd t) :
    m=2^(g*t-g)*n*evaluate c true (quotient g t) := by
  have low := (balance lo.1 lo.2.2 hg).1
  have high := (balance hi.1 hi.2.2 (Nat.mul_pos hg ot.pos)).1
  rw [lo.2.1] at low
  rw [hi.2.1,←seed_eq (g:=g) ot,mul c true (by positivity) (quotient_pos ot)] at high
  have sep : (2:ℕ)^(g*t)=2^(g*t-g)*2^g := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ ot.pos)]
  rw [high,low,sep]
  ring

theorem fresh_in_trace {c g t n m p : ℕ} (lo : At c g n) (hi : At c (g*t) m)
    (hg : 0<g) (ot : Odd t) (pp : p.Prime) (p2 : p≠2) (pm : p∣m) (pn : ¬p∣n) :
    p∣evaluate c true (quotient g t) := by
  rw [extension_trace lo hi hg ot] at pm
  apply (pp.dvd_mul.mp pm).resolve_left
  intro d
  have two := pp.dvd_of_dvd_pow ((pp.dvd_mul.mp d).resolve_right pn)
  exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)

/-- A single missing prime works for every endpoint. The final alternative
is on the input quotient and has an explicit ordinary prime witness. -/
def SharedCharge (c g p : ℕ) : Prop := p.Prime ∧ p∣c ∧ p≠2 ∧ (terminal c g).factorization p<c.factorization p ∧
      ∀t m,Odd t → At c (g*t) m →
        (evaluate c false (quotient g t)).factorization p=
          c.factorization p-(terminal c g).factorization p ∧
        (p∣quotient g t ∨ ∃r,r.Prime ∧ r∣evaluate c true (quotient g t) ∧ r∣m ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1)

theorem common_prime {c g : ℕ} (hg : 0<g)
    (endpoint : ∃t m, Odd t ∧ At c (g*t) m) (none : ¬∃n,At c g n) :
    ∃p,SharedCharge c g p := by
  obtain ⟨t,m,ot,am⟩ := endpoint
  have nosat : ¬c∣terminal c g := by
    intro yes
    have sat : core m∣terminal (core m) g := am.2.1 ▸ yes
    obtain ⟨n,hn,sc,ng,_⟩ := (at_odd_divisor am.1 hg am.2.2 ot).mpr sat
    exact none ⟨n,hn,sc.trans am.2.1,ng⟩
  obtain ⟨oc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose am.1
  change Odd (core m) at oc
  rw [am.2.1] at oc
  have nole : ¬c.factorization≤(terminal c g).factorization :=
    fun le=>nosat ((Nat.factorization_le_iff_dvd oc.pos.ne' (terminal_pos c g).ne').mp le)
  obtain ⟨p,low⟩ := show ∃p,(terminal c g).factorization p<c.factorization p from by
    by_contra! no;exact nole no
  have mem : p∈c.primeFactors := Nat.support_factorization c ▸ Finsupp.mem_support_iff.mpr (by omega)
  have pp := Nat.prime_of_mem_primeFactors mem
  have pc := Nat.dvd_of_mem_primeFactors mem
  have p2 : p≠2 := by rintro rfl;exact Nat.not_even_iff_odd.mpr oc (even_iff_two_dvd.mpr pc)
  refine ⟨p,pp,pc,p2,low,?_⟩
  intro u n ou an
  have v := valuation an hg ou p2
  refine ⟨by omega,?_⟩
  by_cases raw : p∣quotient g u
  · exact .inl raw
  have charge := (pp.dvd_iff_one_le_factorization (positive c false (quotient g u)).ne').mpr (by omega)
  obtain ⟨r,pr,rt,r2,rc,div⟩ := downstream (quotient_pos ou) pp charge raw
  exact .inr ⟨r,pr,rt,rt.trans (trace_dvd_number an hg ou),r2,rc,div⟩

/-- A realized base of exponent one has no proper odd multiple realized at
the same core. The old number supplies 3, so the new support omits it. -/
theorem no_lift_at_one {c n m t : ℕ} (lo : At c 1 n) (hi : At c t m)
    (ot : Odd t) (large : 1<t) : False := by
  obtain ⟨hn,cn,nn⟩ := lo
  obtain ⟨hm,cm,mm⟩ := hi
  have k3 : 3≤t := by obtain ⟨j,hj⟩ := ot;omega
  have seed : (2^1+1:ℕ)∣2^t+1 := by simpa only [one_pow,pow_one] using ot.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨V,e⟩ := ordinary_extension hn hm (cn.trans cm.symm) nn mm (by decide) large seed
  have th : 3∣n := by
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl
    all_goals decide
  have no : 3∉V := fun m=>e.fresh _ m th
  let A := (2^t+1)/3
  have ax : A*3=2^t+1 := Nat.div_mul_cancel seed
  have two : 2∣2^t := dvd_pow_self 2 ot.pos.ne'
  have oddA : Odd A := Nat.odd_iff.mpr (by omega)
  have oddV : Odd (down V) := by
    apply Nat.not_even_iff_odd.mp
    intro even
    obtain ⟨p,hp,dp⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp (even_iff_two_dvd.mp even)
    exact (e.valid p hp).2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two (e.valid p hp).1).mp dp).symm)
  have oddBal := congrArg (fun x : ℕ=>ordCompl[2] x) e.arithmetic
  change ordCompl[2] (A*up V)=ordCompl[2] (2^(t-1)*down V) at oddBal
  rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,oddpart_of_odd oddA,oddpart_of_odd oddV] at oddBal
  rw [show ordCompl[2] (up V)=Erdos1052.Core625.demands V from Erdos1052.CoreBounds.oddPart_prod V _] at oddBal
  exact OddCoreOmega.first_charge (D:=1) k3 ot ax e.valid no (by simpa [CorePair.down] using oddBal) rfl

/-- This per-core, per-scale statement applies simultaneously to every
realized odd multiplier. Pairwise coprimality is unnecessary for its
terminal and shared-Mersenne conclusions. -/
theorem dichotomy {c g : ℕ} (hg : 0<g) (endpoint : ∃t m,1<t ∧ Odd t ∧ At c (g*t) m) :
    ((¬∃n,At c g n) ∧ ∃p,SharedCharge c g p) ∨
    (2≤g ∧ Even g ∧ (g+1).Prime ∧ (2^(g+1)-1).Prime ∧
      ∃n,At c g n ∧ ¬2^(g+1)-1∣n ∧
        ∀t m,1<t → Odd t → At c (g*t) m →
          2^(g+1)-1∣m ∧ 2^(g+1)-1∣evaluate c true (quotient g t)) := by
  obtain ⟨t,m,big,ot,hi⟩ := endpoint
  by_cases base : ∃n,At c g n
  · obtain ⟨n,lo⟩ := base
    have g2 : 2≤g := by
      by_contra! no
      have one : g=1 := by omega
      subst g
      exact no_lift_at_one lo (by simpa only [one_mul] using hi) ot big
    have at_all {k v : ℕ} (b : 1<k) (o : Odd k) (h : At c (g*k) v) :=
      CoreMersennePath.fresh_mersenne lo.1 h.1 (lo.2.1.trans h.2.1.symm) lo.2.2 h.2.2 g2 o b
    obtain ⟨even,ep,mp,_,fresh⟩ := at_all big ot hi
    refine .inr ⟨g2,even,ep,mp,n,lo,fresh,?_⟩
    intro u v b o h
    have pm := (at_all b o h).2.2.2.1
    have lb : (8:ℕ)≤2^(g+1) := Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤g+1 by omega)
    exact ⟨pm,fresh_in_trace lo h hg o mp (by omega) pm fresh⟩
  · exact .inl ⟨base,common_prime hg ⟨t,m,ot,hi⟩ base⟩

/-- At a fixed odd powerful core, distinct realized odd binary exponents
are incomparable under divisibility, including exponent one. -/
theorem odd_antichain {c a b n m : ℕ} (ha : At c a n) (hb : At c b m)
    (oa : Odd a) (ob : Odd b) (ab : a∣b) : a=b := by
  obtain ⟨k,rfl⟩ := ab
  have ok := (Nat.odd_mul.mp ob).2
  by_cases one : k=1
  · simp [one]
  have big : 1<k := by have := ok.pos;omega
  rcases dichotomy oa.pos ⟨k,m,big,ok,hb⟩ with left|right
  · exact (left.1 ⟨n,ha⟩).elim
  · exact (Nat.not_even_iff_odd.mpr oa right.2.1).elim

/-- A single prime and a single type of contribution work for all proper
odd multipliers. If an input quotient itself omits the prime, the theorem
identifies a supplying ordinary prime in that quotient's own trace. -/
theorem common_normalized_prime {c g : ℕ} (hg : 0<g)
    (endpoint : ∃t m,1<t ∧ Odd t ∧ At c (g*t) m) :
    ∃mode : Bool,∃p,p.Prime ∧ (mode=true ↔ ∃n,At c g n) ∧
      ∀t m,1<t → Odd t → At c (g*t) m →
        p∣evaluate c mode (quotient g t) ∧
        (¬p∣quotient g t → ∃r,r.Prime ∧ r∣evaluate c true (quotient g t) ∧ r∣m ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1) := by
  rcases dichotomy hg endpoint with ⟨no,p,pp,_,_,low,H⟩|⟨_,_,_,pp,n,hn,_,H⟩
  · refine ⟨false,p,pp,⟨by simp,fun ex=>(no ex).elim⟩,?_⟩
    intro t m _ ot hm
    obtain ⟨e,src⟩ := H t m ot hm
    exact ⟨(pp.dvd_iff_one_le_factorization (positive ..).ne').mpr (by omega),fun miss=>src.resolve_left miss⟩
  · refine ⟨true,2^(g+1)-1,pp,⟨fun _=>⟨n,hn⟩,fun _=>rfl⟩,?_⟩
    intro t m big ot hm
    have pt := (H t m big ot hm).2
    refine ⟨pt,?_⟩
    intro missing
    obtain ⟨r,pr,rt,r2,rc,div⟩ := trace_downstream (quotient_pos ot) pp pt missing
    exact ⟨r,pr,rt,rt.trans (trace_dvd_number hm hg ot),r2,rc,div⟩

end CoreCommonCharge
