import CoreNormalForm

/-! A fixed-core test using only one squarefreeness test and one terminal
product. The accepted product formula for unitary divisors is due to
@adammcarter, and the original-number decomposition is due to @ubuwaits. -/

namespace CoreNormalForm
open CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

def shift (n : ℕ) := (n.primeFactorsList.map (fun p=>1+p)).prod

private theorem shift_mul {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    shift (x*y)=shift x*shift y := by
  have h := ((Nat.perm_primeFactorsList_mul hx.ne' hy.ne').map (fun p=>1+p)).prod_eq
  simpa [shift] using h

private theorem factor_congr {f g : ℕ→ℕ} (one : f 1=g 1)
    (fm : ∀x y,0<x → 0<y → f (x*y)=f x*f y)
    (gm : ∀x y,0<x → 0<y → g (x*y)=g x*g y)
    {m : ℕ} (hm : 0 < m) (atoms : ∀p∈m.primeFactorsList,f p=g p) : f m=g m := by
  have list (l : List ℕ) (good : ∀p∈l,0<p ∧ f p=g p) : f l.prod=g l.prod := by
    induction l with
    | nil => exact one
    | cons p l ih =>
      have hp := good p (by simp)
      have tail (q : ℕ) (hq : q∈l) := good q (by simp [hq])
      have pos := List.prod_pos fun q h=>(tail q h).1
      rw [List.prod_cons,fm p l.prod hp.1 pos,gm p l.prod hp.1 pos,hp.2,ih tail]
  simpa [Nat.prod_primeFactorsList hm.ne'] using list m.primeFactorsList
    (fun p hp=>⟨Nat.pos_of_mem_primeFactorsList hp,atoms p hp⟩)

private theorem small_child {p q : ℕ} (pr : p.Prime) (ne : p≠2) (h : q∈(1+p).primeFactorsList) : q<p := by
  have eq : 1+p=2*((1+p)/2) := by have := Nat.odd_iff.mp (pr.odd_of_ne_two ne);omega
  have dv := Nat.dvd_of_mem_primeFactorsList h
  have qp := Nat.prime_of_mem_primeFactorsList h
  rw [eq] at dv
  rcases qp.dvd_mul.mp dv with d|d
  · have := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d;have := pr.two_le;omega
  · have := Nat.le_of_dvd (show 0<(1+p)/2 by have := pr.two_le;omega) d;have := pr.two_le;omega

private theorem eval_terminal {c p : ℕ} (r : Bool) (pr : p.Prime) (term : p=2 ∨ p∣c) :
    evaluate c r p=if r then 1 else p := by
  rw [evaluate,Nat.primeFactorsList_prime pr,List.map_singleton,List.prod_singleton,atom,dif_neg]
  rintro ⟨_,b,n⟩
  rcases term with eq|d
  · omega
  · exact n d

/-- Each ordinary prime contributes exactly one shifted factor, with all
multiplicities retained even when the abstract descent has collisions. -/
theorem telescoping (c : ℕ) {m : ℕ} (hm : 0 < m) :
    m*shift (evaluate c true m)=evaluate c false m*evaluate c true m := by
  let T := evaluate c true
  let N := evaluate c false
  let f := fun x=>x*shift (T x)
  let g := fun x=>N x*T x
  have one : f 1=g 1 := by simp [f,g,T,N,evaluate,shift]
  have fm (x y : ℕ) (hx : 0<x) (hy : 0<y) : f (x*y)=f x*f y := by
    dsimp [f,T]
    rw [mul c true hx hy,shift_mul (positive ..) (positive ..)]
    ring
  have gm (x y : ℕ) (hx : 0<x) (hy : 0<y) : g (x*y)=g x*g y := by
    dsimp [g,T,N]
    rw [mul c true hx hy,mul c false hx hy]
    ring
  have pg (p : ℕ) (pr : p.Prime) : f p=g p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases term : p=2 ∨ p∣c
      · dsimp [f,g,T,N]
        rw [eval_terminal true pr term,eval_terminal false pr term];simp [shift]
      · push Not at term
        have u := factor_congr one fm gm (show 0<1+p by omega)
          (fun q h=>ih q (small_child pr term.1 h) (Nat.prime_of_mem_primeFactorsList h))
        change (1+p)*shift (T (1+p))=N (1+p)*T (1+p) at u
        dsimp only [f,g,T,N] at *
        rw [prime_step true pr term.1 term.2,prime_step false pr term.1 term.2]
        simp only [Bool.false_eq_true,if_false,if_true,one_mul]
        rw [shift_mul pr.pos (positive ..),show shift p=1+p by simp [shift,Nat.primeFactorsList_prime pr]]
        calc
          p*((1+p)*shift (evaluate c true (1+p))) = p*(evaluate c false (1+p)*evaluate c true (1+p)) := congrArg (p*·) u
          _ = _ := by ring
  exact factor_congr one fm gm hm (fun p h=>pg p (Nat.prime_of_mem_primeFactorsList h))

/-- Only ordinary primes are recorded. This holds for every input, including
inputs that cannot occur in a unitary perfect number. -/
theorem trace_coprime (c m : ℕ) : (2*c).Coprime (evaluate c true m) := by
  have atom_ok (p : ℕ) : (2*c).Coprime (atom c true p) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      rw [atom]
      split
      next u =>
        simp only [if_true]
        apply Nat.coprime_mul_iff_right.mpr
        refine ⟨Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes Nat.prime_two u.1).mpr (by omega),
          (u.1.coprime_iff_not_dvd.mpr u.2.2).symm⟩,Nat.coprime_list_prod_right_iff.mpr ?_⟩
        intro z hz
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
        apply ih q.val
        apply small_child u.1 (by omega)
        simpa [Nat.add_comm] using q.property
      next => simp
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact atom_ok p

private theorem outside {x p : ℕ} (nm : p∉x.primeFactors) : x.factorization p=0 := by
  by_contra ne
  exact nm (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr ne)

private theorem sigma_mul {x y : ℕ} (px : 0<x) (py : 0<y) (cp : x.Coprime y) :
    sig (x*y)=sig x*sig y := by
  have dis := cp.disjoint_primeFactors
  unfold sig
  rw [Nat.primeFactors_mul px.ne' py.ne',Finset.prod_union dis]
  congr 1
  · exact Finset.prod_congr rfl fun p h=>by
      rw [Nat.factorization_mul px.ne' py.ne',Finsupp.add_apply,outside (Finset.disjoint_left.mp dis h),add_zero]
  · exact Finset.prod_congr rfl fun p h=>by
      rw [Nat.factorization_mul px.ne' py.ne',Finsupp.add_apply,outside (Finset.disjoint_right.mp dis h),zero_add]

private theorem sigma_squarefree {t : ℕ} (sq : Squarefree t) : sig t=shift t := by
  calc
    sig t = ∏p∈t.primeFactors,(1+p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hi := sq.natFactorization_le_one p
      have lo := (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization sq.ne_zero |>.mp (Nat.dvd_of_mem_primeFactors hp)
      rw [show t.factorization p=1 by omega,pow_one]
    _ = shift t := by rw [←Nat.toFinset_factors,List.prod_toFinset _ sq.nodup_primeFactorsList];rfl

private theorem candidate_parts {c a t : ℕ} (odd : Odd c)
    (power : ∀p∈c.primeFactors,2≤c.factorization p) (sq : Squarefree t)
    (cp : (2*c).Coprime t) : core (2^a*c*t)=c ∧ (2^a*c*t).factorization 2=a := by
  have oc : ¬2∣c := Nat.not_even_iff_odd.mpr odd ∘ even_iff_two_dvd.mpr
  have tc := Nat.coprime_mul_iff_left.mp cp
  have nt : ¬2∣t := Nat.prime_two.coprime_iff_not_dvd.mp tc.1
  have ex (p : ℕ) : (2^a*c*t).factorization p =
      (if 2=p then a else 0)+c.factorization p+t.factorization p := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) odd.pos.ne') sq.ne_zero,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) odd.pos.ne',Finsupp.add_apply,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Finsupp.single_apply]
  have two : (2^a*c*t).factorization 2=a := by
    rw [ex,if_pos rfl,Nat.factorization_eq_zero_of_not_dvd oc,Nat.factorization_eq_zero_of_not_dvd nt];omega
  have ce (p : ℕ) (hp : p∈c.primeFactors) : (2^a*c*t).factorization p=c.factorization p := by
    have ne : 2≠p := fun h=>oc (h ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [ex,if_neg ne,outside (Finset.disjoint_left.mp tc.2.disjoint_primeFactors hp)];omega
  have sup : (2^a*c*t).primeFactors.filter (fun p=>p≠2 ∧ (2^a*c*t).factorization p≠1)=c.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨m,np,ne⟩ := Finset.mem_filter.mp hp
      by_contra noc
      have pos := (Nat.prime_of_mem_primeFactors m).dvd_iff_one_le_factorization (Nat.mem_primeFactors.mp m).2.2 |>.mp (Nat.dvd_of_mem_primeFactors m)
      rw [ex,if_neg np.symm,outside noc] at ne pos
      have := sq.natFactorization_le_one p
      omega
    · intro hp
      apply Finset.mem_filter.mpr
      have gt := power p hp
      have ve := ce p hp
      refine ⟨Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr (by omega),?_,by omega⟩
      rintro rfl
      exact oc (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨?_,two⟩
  rw [core,sup]
  exact (Finset.prod_congr rfl (fun p hp=>congrArg (p^·) (ce p hp))).trans (prod_primeFactors_pow_self odd.pos.ne')

/-- For a positive binary exponent and an odd powerful core, an actual
completion exists if and only if the recorded ordinary trace is squarefree
and the terminal product exhausts exactly the 2 and core budget. -/
theorem terminal_test {c a : ℕ} (odd : Odd c) (power : ∀p∈c.primeFactors,2≤c.factorization p)
    (ha : 0<a) :
    (∃n,Erdos1052.IsUnitaryPerfect n ∧ core n=c ∧ n.factorization 2=a) ↔
    Squarefree (evaluate c true (sig c)*evaluate c true (2^a+1)) ∧
    evaluate c false (sig c)*evaluate c false (2^a+1)=2^(a+1)*c := by
  constructor
  · rintro ⟨n,hn,rfl,ex⟩
    exact ⟨Nat.squarefree_mul_iff.mpr (unique_ownership hn ex ha),(balance hn ex ha).2⟩
  · rintro ⟨sq,budget⟩
    let b := 2^a*c
    let u := sig c*(2^a+1)
    let t := evaluate c true u
    have su : 0<sig c := Finset.prod_pos (fun p _=>by positivity)
    have pu : 0<u := Nat.mul_pos su (by positivity)
    have pt : 0<t := positive ..
    have pb : 0<b := Nat.mul_pos (by positivity) odd.pos
    have tc := trace_coprime c u
    have cp := Nat.coprime_mul_iff_left.mp tc
    have ct : b.Coprime t := Nat.coprime_mul_iff_left.mpr ⟨cp.1.pow_left a,cp.2⟩
    have et : t=evaluate c true (sig c)*evaluate c true (2^a+1) := mul c true su (by positivity)
    rw [←et] at sq
    have parts := candidate_parts odd power (a:=a) sq tc
    refine ⟨b*t,?_,parts⟩
    have sig2 : sig (2^a)=1+2^a := by
      simp [sig,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,Nat.prime_two.factorization_pow]
    have oc : ¬2∣c := Nat.not_even_iff_odd.mpr odd ∘ even_iff_two_dvd.mpr
    have eb : sig b=u := by
      dsimp only [b,u]
      rw [sigma_mul (by positivity) odd.pos ((Nat.prime_two.coprime_iff_not_dvd.mpr oc).pow_left a),sig2]
      ring
    have bt : sig (b*t)=2*(b*t) := by
      rw [sigma_mul pb pt ct,eb,sigma_squarefree sq]
      have h := telescoping c pu
      change u*shift t=evaluate c false (sig c*(2^a+1))*t at h
      rw [mul c false su (by positivity),budget] at h
      rw [h];dsimp [b];ring
    have pn := Nat.mul_pos pb pt
    have h := sum_udiv_eq_prod pn.ne'
    rw [sum_udiv_eq_sum_proper_add pn.ne'] at h
    change (∑q∈Erdos1052.properUnitaryDivisors (b*t),q)+b*t=sig (b*t) at h
    exact ⟨by rw [bt] at h;omega,pn⟩

end CoreNormalForm
