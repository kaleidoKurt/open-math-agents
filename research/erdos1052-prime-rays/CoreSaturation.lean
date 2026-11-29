import CoreInterpolation

/-! # Which smaller binary exponents are realized below an actual completion?

The terminal products and ordinary trace are the fixed-core normalization.
At an exponent whose binary seed divides that of an actual solution, a
single divisibility by the given odd core suffices to determine existence.
-/
namespace CoreSaturation
open CorePair CoreNormalForm CoreInterpolation

def terminal (c g : ℕ) := evaluate c false (sig c) * evaluate c false (2^g+1)

private theorem le_sigma {c : ℕ} (hc : 0<c) : c ≤ sig c := by
  calc
    c = ∏ p ∈ c.primeFactors,p^c.factorization p := Nat.prod_primeFactors_pow_factorization hc.ne'
    _ ≤ sig c := Finset.prod_le_prod' (fun p _ => by omega)

/-- The full odd terminal budget at a smaller seed is necessary and sufficient.
The realizing number divides the original number. -/
theorem at_smaller_seed {m a g : ℕ} (hm : Erdos1052.IsUnitaryPerfect m)
    (ma : m.factorization 2=a) (hg : 0<g) (ga : g≤a) (sd : 2^g+1 ∣ 2^a+1) :
    (∃n,Erdos1052.IsUnitaryPerfect n ∧ core n=core m ∧ n.factorization 2=g ∧ n∣m) ↔
      core m ∣ terminal (core m) g := by
  let c := core m
  obtain ⟨oc,pc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hm
  change Odd c at oc
  change ∀p∈c.primeFactors,2≤c.factorization p at pc
  have ha := hg.trans_le ga
  constructor
  · rintro ⟨n,hn,sc,ng,_⟩
    have h := (balance hn ng hg).2
    rw [sc] at h
    unfold terminal
    rw [h]
    exact dvd_mul_left _ _
  intro sat
  obtain ⟨q,sq⟩ := sd
  have qp : 0<q := by
    by_contra! h
    have z : q=0 := by omega
    simp [z] at sq
  let w := evaluate c false q
  have high := (terminal_test oc pc ha).mp ⟨m,hm,rfl,ma⟩
  have hsq := high.1
  rw [sq,mul c true (by positivity) qp,←Nat.mul_assoc] at hsq
  have hb := high.2
  rw [sq,mul c false (by positivity) qp,←Nat.mul_assoc] at hb
  change terminal c g * w=2^(a+1)*c at hb
  change c∣terminal c g at sat
  obtain ⟨t,ht⟩ := sat
  have tw : t*w=2^(a+1) := by
    apply Nat.eq_of_mul_eq_mul_left oc.pos
    calc
      c*(t*w) = (c*t)*w := by ring
      _ = 2^(a+1)*c := by rw [←ht,hb]
      _ = c*2^(a+1) := Nat.mul_comm ..
  obtain ⟨j,_,tj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show t∣2^(a+1) from tw ▸ dvd_mul_right _ _)
  obtain ⟨i,_,wi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show w∣2^(a+1) from tw ▸ dvd_mul_left _ _)
  have upper := exponent_lower sq ((input_le_terminal c qp).trans_eq wi)
  have seed_le : c*(2^g+1) ≤ terminal c g := Nat.mul_le_mul
    ((le_sigma oc.pos).trans (input_le_terminal c ((oc.pos.trans_le (le_sigma oc.pos)))))
    (input_le_terminal c (by positivity))
  have hj : g<j := by
    rw [ht,tj] at seed_le
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).1
      (Nat.le_of_mul_le_mul_left seed_le oc.pos)
  rw [tj,wi,←pow_add] at tw
  have exps := Nat.pow_right_injective (by decide : 2≤2) tw
  have small : terminal c g=2^(g+1)*c := by
    rw [ht,tj,show j=g+1 by omega,Nat.mul_comm]
  have sqg := (Nat.squarefree_mul_iff.mp hsq).2.1
  obtain ⟨n,hn,cn,ng⟩ := (terminal_test oc pc hg).mpr ⟨sqg,small⟩
  refine ⟨n,hn,cn,ng,?_⟩
  have en := (balance hn ng hg).1
  rw [cn] at en
  have em := (balance hm ma ha).1
  change n=candidate c g at en
  change m=candidate c a at em
  rw [en,em]
  exact candidate_dvd ga ⟨q,sq⟩

theorem at_odd_divisor {m g k : ℕ} (hm : Erdos1052.IsUnitaryPerfect m)
    (hg : 0<g) (eq : m.factorization 2=g*k) (ok : Odd k) :
    (∃n,Erdos1052.IsUnitaryPerfect n ∧ core n=core m ∧ n.factorization 2=g ∧ n∣m) ↔
      core m ∣ terminal (core m) g := by
  apply at_smaller_seed hm eq hg (Nat.le_mul_of_pos_right g ok.pos)
  simpa only [one_pow,←pow_mul] using ok.nat_add_dvd_pow_add_pow (2^g) 1

end CoreSaturation
#print axioms CoreSaturation.at_smaller_seed
#print axioms CoreSaturation.at_odd_divisor
