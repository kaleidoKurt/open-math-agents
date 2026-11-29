import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-! # Odd indices in a binary-seed quotient

The fixed-core support argument supplies the hypothesis that every prime factor
of (2^(ak)+1)/(2^a+1) exceeds 2^a. Here only that numerical premise is used.
The proof applies Riccardo Brasca's Mathlib theorem
`Polynomial.cyclotomic_expand_eq_cyclotomic_mul` prime by prime, then compares
a positive cyclotomic divisor against its degree bound. -/
namespace BinaryQuotientIndex
open Polynomial

/-- The cyclotomic factor at twice an odd prime, written as a natural number. -/
def block (x d : ℕ) := (x^d+1)/(x+1)

private theorem block_mul {d : ℕ} (hd : Odd d) (x : ℕ) :
    block x d*(x+1)=x^d+1 := by
  apply Nat.div_mul_cancel
  simpa using hd.nat_add_dvd_pow_add_pow (x:=x) (y:=1)

private theorem poly_factor {d : ℕ} (prime : d.Prime) (odd : Odd d) :
    cyclotomic (2*d) ℤ * (X+1) = X^d+1 := by
  let : Fact d.Prime := ⟨prime⟩
  have prime_eq := cyclotomic_prime_mul_X_sub_one ℤ d
  have squared := congrArg (expand ℤ 2) prime_eq
  simp only [map_mul,map_sub,map_one,map_pow,expand_X,
    cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (show ¬2∣d by
      have := Nat.odd_iff.mp odd;omega) ℤ,Nat.mul_comm d 2] at squared
  have nz : (X:ℤ[X])^d-1≠0 := by
    intro h
    have h0 := congrArg (eval (0:ℤ)) h
    simp [prime.ne_zero] at h0
  apply mul_left_cancel₀ nz
  calc
    (X^d-1)*(cyclotomic (2*d) ℤ*(X+1)) =
        (cyclotomic (2*d) ℤ*cyclotomic d ℤ)*(X^2-1) := by
          rw [←prime_eq];ring
    _ = (X^2)^d-1 := squared
    _ = (X^d-1)*(X^d+1) := by rw [←pow_mul,Nat.mul_comm 2 d,pow_mul];ring

theorem block_eq_eval {d : ℕ} (prime : d.Prime) (odd : Odd d) (x : ℕ) :
    (block x d:ℤ)=(cyclotomic (2*d) ℤ).eval (x:ℤ) := by
  have h := congrArg (eval (x:ℤ)) (poly_factor prime odd)
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_pow] at h
  have ar := congrArg ((↑):ℕ→ℤ) (block_mul odd x)
  push_cast at ar
  exact mul_right_cancel₀ (by positivity : (x:ℤ)+1≠0) (ar.trans h.symm)

private theorem eval_raise_dvd (n m : ℕ) (nz : 0<m) (cop : n.Coprime m) (z : ℤ) :
    (cyclotomic n ℤ).eval z ∣ (cyclotomic n ℤ).eval (z^m) := by
  induction m using induction_on_primes generalizing z with
  | zero => omega
  | one => simp
  | prime_mul p t hp ih =>
    have nc := Nat.coprime_mul_iff_right.mp cop
    have div : ¬p∣n := hp.coprime_iff_not_dvd.mp nc.1.symm
    have poly : cyclotomic n ℤ ∣ expand ℤ p (cyclotomic n ℤ) := by
      rw [cyclotomic_expand_eq_cyclotomic_mul hp div]
      exact dvd_mul_left _ _
    have step := eval_dvd (x:=z^t) poly
    rw [expand_eval,←pow_mul,Nat.mul_comm t p] at step
    have tpos : 0<t := by
      by_contra! small
      have hz : t=0 := by omega
      simp [hz] at nz
    exact (ih tpos nc.2 z).trans step

/-- The two successive divisibilities, and the strict degree bound on their first factor. -/
theorem block_chain {x d m k : ℕ} (hx : 1<x) (prime : d.Prime) (od : Odd d)
    (om : Odd m) (dm : ¬d∣m) (ok : Odd k) (dk : d∣k) :
    1<block x d ∧ block x d<x^(d-1) ∧ block x d∣block (x^m) d ∧
      block (x^m) d∣block (x^m) k := by
  have dn := prime.one_lt
  have pos := Nat.sub_pos_of_lt dn
  have powgt : 1<x^(d-1) := one_lt_pow₀ hx pos.ne'
  have eq := block_mul od x
  have recurrence : x^d=x^(d-1)*x := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤d)]
  have lo : 1<block x d := by
    by_contra! h
    have w := Nat.mul_le_mul_right (x+1) h
    have gr := Nat.pow_lt_pow_right hx dn
    simp only [pow_one] at gr
    omega
  have hi : block x d<x^(d-1) := by
    refine Nat.lt_of_mul_lt_mul_right (show block x d*(x+1)<x^(d-1)*(x+1) from ?_)
    rw [eq,recurrence,Nat.mul_add,Nat.mul_one]
    omega
  have cp : (2*d).Coprime m := om.coprime_two_left.mul_left (prime.coprime_iff_not_dvd.mpr dm)
  have lift := eval_raise_dvd (2*d) m om.pos cp (x:ℤ)
  rw [←block_eq_eval prime od,←Nat.cast_pow,←block_eq_eval prime od] at lift
  refine ⟨lo,hi,Int.natCast_dvd_natCast.mp lift,?_⟩
  obtain ⟨v,hv⟩ := dk
  have ov : Odd v := (Nat.odd_mul.mp (hv ▸ ok)).2
  have div : (x^m)^d+1 ∣ (x^m)^k+1 := by
    rw [hv,pow_mul]
    simpa using ov.nat_add_dvd_pow_add_pow (x:=(x^m)^d) (y:=1)
  rw [←block_mul od (x^m),←block_mul ok (x^m)] at div
  exact (Nat.dvd_of_mul_dvd_mul_right (Nat.succ_pos _) div)

/-- Every odd divisor m of a coprime to the chosen odd prime d dividing k is at most d−2. -/
theorem index_bound {a k d m : ℕ} (ha : 0<a) (ok : Odd k) (prime : d.Prime)
    (od : Odd d) (dk : d∣k) (om : Odd m) (ma : m∣a) (dm : ¬d∣m)
    (large : ∀p : ℕ, p.Prime → p∣(2^(a*k)+1)/(2^a+1) → 2^a<p) : m ≤ d-2 := by
  let x : ℕ := 2^(a/m)
  have iz : 0<a/m := Nat.div_pos (Nat.le_of_dvd ha ma) om.pos
  have hx : 1<x := one_lt_pow₀ (by decide) iz.ne'
  have power : x^m=2^a := by dsimp [x];rw [←pow_mul,Nat.div_mul_cancel ma]
  obtain ⟨lo,hi,lift,div⟩ := block_chain hx prime od om dm ok dk
  let p := (block x d).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have dq : p∣block (x^m) k := (Nat.minFac_dvd _).trans (lift.trans div)
  rw [power,block,←pow_mul] at dq
  have lp := large p pp dq
  have le := Nat.minFac_le (by omega : 0<block x d)
  change p ≤ block x d at le
  by_contra! bad
  have md : d-1 ≤ m := by have := prime.two_le;omega
  have hpow := Nat.pow_le_pow_right (by omega : 0<x) md
  rw [power] at hpow
  omega

/-- Remove all factors of 2 and all factors of d from a to obtain its largest eligible divisor. -/
theorem odd_coprime_part_bound {a k d : ℕ} (ha : 0<a) (ok : Odd k)
    (prime : d.Prime) (od : Odd d) (dk : d∣k)
    (large : ∀p : ℕ, p.Prime → p∣(2^(a*k)+1)/(2^a+1) → 2^a<p) :
    ordCompl[d] (ordCompl[2] a) ≤ d-2 := by
  let b := ordCompl[2] a
  let m := ordCompl[d] b
  have bp : b≠0 := (Nat.ordCompl_pos 2 ha.ne').ne'
  have no2 : ¬2∣b := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
  have mb : m∣b := Nat.ordCompl_dvd _ _
  have oddm : Odd m := Nat.odd_iff.mpr (by have h : ¬2∣m := fun d => no2 (d.trans mb);omega)
  exact index_bound ha ok prime od dk oddm (mb.trans (Nat.ordCompl_dvd a 2))
    (Nat.not_dvd_ordCompl prime bp) large

#print axioms block_eq_eval
#print axioms block_chain
#print axioms index_bound
#print axioms odd_coprime_part_bound
end BinaryQuotientIndex
