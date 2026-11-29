import CoreInterpolation
import Mathlib.NumberTheory.Fermat

/-! A fixed odd divisor that every binary seed must supply.

`CoreNormalForm` records the terminal product after replacing each ordinary
odd prime by its shift. Compare @ubuwaits's original unused-core factor in
the descending completion algorithm, and DeBoer's residue argument at core 9.
https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L16-L32
https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf
-/
namespace CoreDyadicCharge
open CorePair CoreNormalForm

def fixed (c : ℕ) := evaluate c false (sig c)
def w (c : ℕ) := (fixed c).factorization 2
def u (c : ℕ) := ordCompl[2] (fixed c)
def d (c : ℕ) := c / u c

private theorem sig_gt {c : ℕ} (hc : 1<c) : c<sig c := by
  calc
    c = ∏p∈c.primeFactors,p^c.factorization p := Nat.prod_primeFactors_pow_factorization (by omega)
    _ < sig c := Finset.prod_lt_prod_of_nonempty
      (fun p hp=>pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      (fun p _=>by omega) (Nat.nonempty_primeFactors.mpr hc)

/-- A genuine repeated core has a fixed odd deficit strictly between adjacent
powers of two. At each actual exponent the odd part of the binary terminal
product equals that deficit, with its exact power of two also determined. -/
theorem fixed_charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hc : 1<core n) :
    let c := core n
    let a := n.factorization 2
    c < fixed c ∧ fixed c < 2*c ∧ u c*d c=c ∧ u c<c ∧ 2≤w c ∧
      2^(w c-1)<d c ∧ d c<2^w c ∧
      evaluate c false (2^a+1)=2^(a+1-w c)*d c := by
  let c := core n
  let a := n.factorization 2
  let B := evaluate c false (2^a+1)
  change c < fixed c ∧ fixed c < 2*c ∧ u c*d c=c ∧ u c<c ∧ 2≤w c ∧
    2^(w c-1)<d c ∧ d c<2^w c ∧ B=2^(a+1-w c)*d c
  have ap : 0<a := by
    by_contra! no
    have zero : n.factorization 2=0 := by change a=0;omega
    rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with rfl|rfl|rfl
    all_goals revert zero; decide +kernel
  obtain ⟨oc,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd c at oc
  have cp := oc.pos
  have co := oc.not_two_dvd_nat
  have Apos : 0<fixed c := positive ..
  have Bpos : 0<B := positive ..
  have upos : 0<u c := Nat.ordCompl_pos 2 Apos.ne'
  have bal : fixed c * B=2^(a+1)*c := (balance hn rfl ap).2
  have strict : c<fixed c := (sig_gt hc).trans_le (CoreInterpolation.input_le_terminal c (Finset.prod_pos (fun _ _=>by omega)))
  have high : fixed c<2*c := by
    have lb : 2^a<B := (Nat.lt_succ_self _).trans_le (CoreInterpolation.input_le_terminal c (by positivity : 0<2^a+1))
    have h := Nat.mul_lt_mul_of_pos_left lb Apos
    rw [bal,pow_succ] at h
    exact Nat.lt_of_mul_lt_mul_left (show (2:ℕ)^a*fixed c<2^a*(2*c) by
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
  have oddparts : u c*ordCompl[2] B = c := by
    calc
      _ = ordCompl[2] (fixed c*B) := (Nat.ordCompl_mul ..).symm
      _ = c := by rw [bal,Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two co]
  have ud : u c*d c=c := Nat.mul_div_cancel' (show u c ∣ c from ⟨_,oddparts.symm⟩)
  have bo : ordCompl[2] B=d c := Nat.eq_of_mul_eq_mul_left upos (oddparts.trans ud.symm)
  have Aeq : 2^(w c)*u c=fixed c := Nat.ordProj_mul_ordCompl_eq_self ..
  have less : d c<2^(w c) := Nat.lt_of_mul_lt_mul_left <| calc
    u c*d c = c := ud
    _ < fixed c := strict
    _ = u c*2^(w c) := by rw [Nat.mul_comm,Aeq]
  have twice : 2^(w c)<2*d c := Nat.lt_of_mul_lt_mul_left <| calc
    u c*2^(w c) = fixed c := by rw [Nat.mul_comm,Aeq]
    _ < 2*c := high
    _ = 2*(u c*d c) := congrArg (2*·) ud.symm
    _ = u c*(2*d c) := by ring
  have wt : 2≤w c := by
    by_contra! bad
    have cases : w c=0 ∨ w c=1 := by omega
    rcases cases with z|z <;> norm_num [z] at less twice <;> omega
  have halve : 2^(w c-1)<d c := by
    have pow : (2:ℕ)^(w c)=2^(w c-1)*2 := by
      calc
        _ = 2^((w c-1)+1) := congrArg (2^·) (by omega)
        _ = _ := pow_succ ..
    rw [pow] at twice
    omega
  have du : u c<c := by
    have one : 1<d c := (Nat.one_le_pow _ _ (by decide)).trans_lt halve
    simpa only [Nat.mul_one,ud] using Nat.mul_lt_mul_of_pos_left one upos
  have valuation := congrArg (fun z : ℕ=>z.factorization 2) bal
  change (fixed c * B).factorization 2=(2^(a+1)*c).factorization 2 at valuation
  rw [Nat.factorization_mul Apos.ne' Bpos.ne', Nat.factorization_mul (by positivity : (2:ℕ)^(a+1)≠0) cp.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd co,add_zero] at valuation
  change w c + B.factorization 2=a+1 at valuation
  refine ⟨strict,high,ud,du,wt,halve,less,?_⟩
  calc
    B = 2^(B.factorization 2)*ordCompl[2] B := (Nat.ordProj_mul_ordCompl_eq_self B 2).symm
    _ = _ := by rw [bo,show B.factorization 2=a+1-w c by omega]

private theorem terminal_dvd {c x y : ℕ} (xp : 0<x) (yp : 0<y) (dv : x∣y) :
    evaluate c false x ∣ evaluate c false y := by
  obtain ⟨k,h⟩ := dv
  have kp : 0<k := Nat.pos_of_mul_pos_left (h ▸ yp)
  exact ⟨evaluate c false k,by rw [h,mul c false xp kp]⟩

private theorem charge_three {x : ℕ} (xp : 0<x) (h : 3∣x) : 3∣evaluate 9 false x := by
  have q := terminal_dvd (c:=9) (by decide : 0<3) xp h
  rwa [show evaluate 9 false 3 = 3 by decide +kernel] at q

private theorem charge_residue {x : ℕ} (odd : Odd x) (hx : x%3=2) : 3∣evaluate 9 false x := by
  induction x using induction_on_primes with
  | zero => simp at odd
  | one => norm_num at hx
  | prime_mul p a pp ih =>
    obtain ⟨po,ao⟩ := Nat.odd_mul.mp odd
    rw [mul 9 false pp.pos ao.pos]
    by_cases residue : p%3=2
    · have pn : ¬p∣9 := by
        intro dv
        have dp : p∣3 := pp.dvd_of_dvd_pow (show p∣3^2 from dv)
        have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp dp
        omega
      have nd : p≠2 := fun eq=>po.not_two_dvd_nat (eq ▸ dvd_refl _)
      have dv : 3∣evaluate 9 false p := by
        rw [prime_step false pp nd pn]
        simpa using charge_three (by omega : 0<1+p) (by omega : 3∣1+p)
      exact dvd_mul_of_dvd_left dv _
    · have ar : a%3=2 := by
        rw [Nat.mul_mod] at hx
        have pl := Nat.mod_lt p (by decide : 0<3)
        have al := Nat.mod_lt a (by decide : 0<3)
        interval_cases v : p%3 <;> simp_all
      exact dvd_mul_of_dvd_right (ih ao ar) _

/-- The missing divisor of the realized core 9 divides the terminal for
every positive binary exponent, including every Fermat seed. -/
theorem nine_every_seed {a : ℕ} (ha : 0<a) : 3∣evaluate 9 false (2^a+1) := by
  rcases Nat.even_or_odd a with ev|od
  · obtain ⟨k,hk⟩ := ev
    have h4 : (2:ℕ)^a=4^k := by rw [show a=2*k by omega,pow_mul];rfl
    have mod4 := (show (4:ℕ)≡1 [MOD 3] by decide).pow k
    have hmod : (4:ℕ)^k%3=1 := by simpa [Nat.ModEq] using mod4
    apply charge_residue ((even_two.pow_of_ne_zero ha.ne').add_one)
    rw [h4,Nat.add_mod,hmod]
    decide
  · apply charge_three (by positivity)
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 2 1

/-- The coprime seeds have growing prime divisors, yet all share the
terminal divisor 3. -/
theorem fermat_reconvergence :
    Pairwise (fun k l=>Nat.Coprime (Nat.fermatNumber k) (Nat.fermatNumber l)) ∧
    (∀k, 3∣evaluate 9 false (Nat.fermatNumber k)) ∧
    (∀k p, p.Prime → p∣Nat.fermatNumber k → 2^(k+1)<p) := by
  refine ⟨Nat.pairwise_coprime_fermatNumber,fun k=>nine_every_seed (by positivity : 0<(2:ℕ)^k),?_⟩
  intro k p hp dv
  have np : p≠2 := fun h=>(Nat.odd_fermatNumber k).not_two_dvd_nat (h ▸ dv)
  obtain ⟨j,e⟩ := Nat.pow_pow_add_primeFactors_one_lt hp np dv
  have jp : 0<j := by
    by_contra! h
    have z : j=0 := by omega
    exact hp.ne_one (by simpa only [z,Nat.zero_mul,Nat.zero_add] using e)
  have := Nat.le_mul_of_pos_left (2^(k+1)) jp
  omega

/-- Actual core data at 90. The seeds at one and two pass the same exact
terminal test, while the latter records the ordinary prime 5 twice. -/
theorem nine_small :
    Erdos1052.IsUnitaryPerfect 90 ∧ core 90=9 ∧ sig 9=10 ∧
    fixed 9=12 ∧ w 9=2 ∧ u 9=3 ∧ d 9=3 ∧
    fixed 9*evaluate 9 false (2^1+1)=2^(1+1)*9 ∧
    fixed 9*evaluate 9 false (2^2+1)=2^(2+1)*9 ∧
    evaluate 9 true (sig 9)*evaluate 9 true (2^2+1)=25 ∧ ¬Squarefree 25 := by
  constructor
  · exact ⟨by decide +kernel,by decide⟩
  · decide +kernel

end CoreDyadicCharge
#print axioms CoreDyadicCharge.fixed_charge
#print axioms CoreDyadicCharge.nine_every_seed
#print axioms CoreDyadicCharge.fermat_reconvergence
#print axioms CoreDyadicCharge.nine_small
