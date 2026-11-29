import CoreTerminalTest

/-! A neutral binary layer can be used at any actual completion whose prime
divisors avoid its ordinary support. The descending support expansion and the
fixed-core decomposition build on @ubuwaits, including his earlier argument
for multiples of 18 at core 625. `CoreNormalForm.terminal_test` recognizes the
result as an actual unitary perfect number.
https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L119-L145
-/

namespace CoreTransplant
open CorePair CoreNormalForm
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

private theorem evaluate_two_pow (c : ℕ) (r : Bool) (d : ℕ) :
    evaluate c r (2^d) = if r then 1 else 2^d := by
  have h : evaluate c r 2 = if r then 1 else 2 := by
    rw [evaluate, Nat.primeFactorsList_prime Nat.prime_two, List.map_singleton,
      List.prod_singleton, atom, dif_neg (by omega)]
  induction d with
  | zero => cases r <;> simp [evaluate]
  | succ d ih =>
    rw [pow_succ, mul c r (by positivity) (by decide), h, ih]
    cases r <;> simp

/-- Core independence of a neutral layer. Its record is exactly the product
of its ordinary primes, and its terminal value is a pure power of two. -/
theorem layer_evaluate {c Q d : ℕ} {T : Finset ℕ} (qp : 0<Q) (pr : Valid T)
    (avoid : ∀p∈T, ¬p∣c) (eq : Q*up T=2^d*down T) (r : Bool) :
    evaluate c r Q = if r then down T else 2^d := by
  let A := ∏p∈T,evaluate c r (1+p)
  have ap : 0<A := Finset.prod_pos (fun p _=>positive c r (1+p))
  have U : evaluate c r (up T)=A := finprod c r T (1+·) (fun p _=>by omega)
  have D : evaluate c r (down T)=(if r then down T else 1)*A := by
    rw [show evaluate c r (down T)=∏p∈T,evaluate c r p from
      finprod c r T id (fun p h=>(pr p h).1.pos)]
    calc
      _ = ∏p∈T,((if r then p else 1)*evaluate c r (1+p)) :=
        Finset.prod_congr rfl fun p h=>prime_step r (pr p h).1 (pr p h).2 (avoid p h)
      _ = _ := by rw [Finset.prod_mul_distrib]; cases r <;> simp [A,down]
  have e := congrArg (evaluate c r) eq
  have pu : 0<up T := Finset.prod_pos (fun p _=>by omega)
  have pd : 0<down T := Finset.prod_pos (fun p h=>(pr p h).1.pos)
  rw [mul c r qp pu, mul c r (by positivity : 0<(2:ℕ)^d) pd,
    U, D, evaluate_two_pow] at e
  apply Nat.eq_of_mul_eq_mul_right ap
  cases r <;> simpa using e

/-- The size threshold depends only on the binary seed and the neutral layer. -/
theorem prime_above {s d Q : ℕ} {T : Finset ℕ} (pr : Valid T)
    (seed : (2^s+1)*Q=2^(s+d)+1) (eq : Q*up T=2^d*down T) {p : ℕ} (hp : p∈T) :
    2^s<p := by
  let X := 2^s
  let E := 2^d
  have se : (X+1)*Q=E*X+1 := by simpa [X,E,pow_add,Nat.mul_comm] using seed
  have qp : 0<Q := by nlinarith only [se]
  have tail : down (T.erase p)≤up (T.erase p) := Finset.prod_le_prod' (fun _ _=>by omega)
  have rem : (1+p)*down T ≤ p*up T := by
    have sd : p*down (T.erase p)=down T := Finset.mul_prod_erase T id hp
    have su : (1+p)*up (T.erase p)=up T := Finset.mul_prod_erase T (1+·) hp
    rw [←sd,←su]
    simpa only [down,up,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,id_eq] using
      Nat.mul_le_mul_left (p*(1+p)) tail
  have z : Q*(1+p)≤E*p := by
    apply Nat.le_of_mul_le_mul_right (c:=down T) _ (Finset.prod_pos (fun q h=>(pr q h).1.pos))
    calc
      _ = Q*((1+p)*down T) := by ring
      _ ≤ Q*(p*up T) := Nat.mul_le_mul_left _ rem
      _ = p*(Q*up T) := by ring
      _ = _ := by rw [eq]; dsimp [E];ring
  change X<p
  by_contra! no
  have qe : Q≤E := by
    by_contra! smaller
    have w := Nat.mul_le_mul_right p smaller.le
    nlinarith only [w,z,qp]
  have delta := Nat.sub_add_cancel qe
  have w := Nat.mul_le_mul_left (E-Q) no
  nlinarith only [z,se,w,congrArg (·*p) delta,congrArg (·*X) delta]

/-- Transplant an abstract neutral quotient to an arbitrary actual recipient.
The new integer, its full repeated odd part, and its binary exponent are explicit. -/
theorem transplant {n s d Q : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ns : n.factorization 2=s) (hs : 0<s)
    (seed : (2^s+1)*Q=2^(s+d)+1) (pr : Valid T) (fresh : ∀p∈T, ¬p∣n)
    (eq : Q*up T=2^d*down T) :
    Erdos1052.IsUnitaryPerfect (2^d*n*down T) ∧ core (2^d*n*down T)=core n ∧
      (2^d*n*down T).factorization 2=s+d := by
  let c := core n
  let W := evaluate c true (sig c)*evaluate c true (2^s+1)
  have sn : n=2^s*c*W := (balance hn ns hs).1
  have cn : c∣n := ⟨2^s*W,by rw [sn];ring⟩
  have wn : W∣n := ⟨2^s*c,by rw [sn];ring⟩
  obtain ⟨oc,pc,_⟩ := decompose hn
  change Odd c at oc
  change ∀p∈c.primeFactors,2≤c.factorization p at pc
  have old := (terminal_test oc pc hs).mp ⟨n,hn,rfl,ns⟩
  have qp : 0<Q := by
    have pos : 0<(2^s+1)*Q := by rw [seed]; exact Nat.succ_pos _
    exact Nat.pos_of_mul_pos_left pos
  have extend (r : Bool) :
      evaluate c r (sig c)*evaluate c r (2^(s+d)+1) =
      (evaluate c r (sig c)*evaluate c r (2^s+1))*(if r then down T else 2^d) := by
    rw [←seed,mul c r (by positivity) qp,layer_evaluate qp pr (fun p h hpc=>fresh p h (hpc.trans cn)) eq]
    exact (Nat.mul_assoc ..).symm
  have square : Squarefree (down T) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p h=>(pr p h).1.squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr p hp).1 (pr q hq).1).mpr ne)
  have cop : W.Coprime (down T) := Nat.coprime_prod_right_iff.mpr fun p h=>
    ((pr p h).1.coprime_iff_not_dvd.mpr (fun hw=>fresh p h (hw.trans wn))).symm
  have test := (terminal_test oc pc (a:=s+d) (by omega)).mpr
  obtain ⟨m,hm,mc,ma⟩ := test <| by
    constructor
    · rw [extend true]
      exact Nat.squarefree_mul_iff.mpr ⟨cop,old.1,square⟩
    · rw [extend false,old.2,show s+d+1=s+1+d by omega,pow_add]
      simp only [Bool.false_eq_true,if_false];ring
  have value := (balance hm ma (by omega)).1
  rw [mc,extend true] at value
  have out : m=2^d*n*down T := by
    rw [value,sn,pow_add]
    change 2^s*2^d*c*(W*down T)=2^d*(2^s*c*W)*down T
    ring
  exact out ▸ ⟨hm,mc,ma⟩

/-- The power quotient in the question has the required integral factorization
for every odd multiplier. -/
theorem odd_quotient (s f : ℕ) (of : Odd f) :
    (2^s+1)*((2^(s*f)+1)/(2^s+1)) = 2^(s+s*(f-1))+1 := by
  have dv : 2^s+1 ∣ (2:ℕ)^(s*f)+1 := by
    simpa only [one_pow,←pow_mul] using of.nat_add_dvd_pow_add_pow ((2:ℕ)^s) 1
  have sf : s+s*(f-1)=s*f := by
    rw [show s+s*(f-1)=s*((f-1)+1) by ring, Nat.sub_add_cancel (by have := of.pos;omega)]
  rw [Nat.mul_div_cancel' dv,sf]

/-- The ordinary-prime layer equality with its natural odd exponent ratio. -/
def Neutral (s f : ℕ) (T : Finset ℕ) :=
  ((2^(s*f)+1)/(2^s+1))*up T = 2^(s*(f-1))*down T

/-- Transplantation in the original binary exponents. -/
theorem transplant_odd {n s f : ℕ} {T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ns : n.factorization 2=s) (hs : 0<s) (of : Odd f) (pr : Valid T)
    (fresh : ∀p∈T,¬p∣n) (eq : Neutral s f T) :
    let m := 2^(s*(f-1))*n*down T
    Erdos1052.IsUnitaryPerfect m ∧ core m=core n ∧ m.factorization 2=s*f := by
  have sf : s+s*(f-1)=s*f := by
    rw [show s+s*(f-1)=s*((f-1)+1) by ring, Nat.sub_add_cancel (by have := of.pos;omega)]
  simpa only [sf] using transplant hn ns hs (odd_quotient s f of) pr fresh eq

/-- When all primes of the original number are small, the disjointness
required for transplantation follows from the layer equality itself. -/
theorem fresh_of_small_factors {n s f : ℕ} {T : Finset ℕ} (nz : n ≠ 0)
    (small : ∀p∈n.primeFactors,p≤2^s) (of : Odd f) (pr : Valid T)
    (eq : Neutral s f T) : ∀p∈T,¬p∣n := by
  intro p h dv
  have low := small p (Nat.mem_primeFactors.mpr ⟨(pr p h).1,dv,nz⟩)
  exact (Nat.not_lt_of_ge low) (prime_above pr (odd_quotient s f of) eq h)

end CoreTransplant
#print axioms CoreTransplant.layer_evaluate
#print axioms CoreTransplant.prime_above
#print axioms CoreTransplant.transplant
#print axioms CoreTransplant.odd_quotient
#print axioms CoreTransplant.transplant_odd
#print axioms CoreTransplant.fresh_of_small_factors
