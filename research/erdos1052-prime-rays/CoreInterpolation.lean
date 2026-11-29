import CoreTerminalTest

/-! # Interpolation between two unitary-perfect completions of the same odd core

The fixed-core normal form uses Maciejewski's descending prime closure,
ubuwaits's maximal-prime cancellation, and adammcarter's unitary divisor product.
Here the terminal exponents of two successive pieces are forced separately by
their sizes. This permits reconstruction at every intermediate divisor index. -/
namespace CoreInterpolation
open CorePair CoreNormalForm

theorem input_le_terminal (c : ℕ) {x : ℕ} (pos : 0<x) : x ≤ evaluate c false x := by
  have shift_ge {v : ℕ} (hv : 0<v) : v ≤ shift v := by
    have ge (l : List ℕ) : l.prod ≤ (l.map (fun p=>1+p)).prod := by
      induction l with
      | nil => simp
      | cons p t ih =>
        simp only [List.prod_cons,List.map_cons]
        exact Nat.mul_le_mul (by omega) ih
    simpa only [shift,Nat.prod_primeFactorsList hv.ne'] using ge v.primeFactorsList
  have le := Nat.mul_le_mul_left x (shift_ge (positive c true x))
  rw [telescoping c pos] at le
  exact Nat.le_of_mul_le_mul_right le (positive c true x)

/-- Comparing a seed quotient against a power of two determines a lower bound for its exponent. -/
theorem exponent_lower {a b x t : ℕ} (seed : 2^b+1=(2^a+1)*x) (le : x ≤ 2^t) :
    b ≤ a+t := by
  by_contra! h
  have large := Nat.pow_le_pow_right (by decide : 0<2) (show a+t+1 ≤ b by omega)
  have upper := Nat.mul_le_mul_left (2^a+1) le
  have shift : (2^a+1)*2^t ≤ 2^(a+t+1) := by
    rw [pow_succ,pow_add,Nat.add_mul,one_mul]
    have w := Nat.mul_le_mul_right (2^t) (Nat.one_le_pow a 2 (by decide))
    omega
  omega

private theorem forced_first {a b z x y : ℕ} (c : ℕ) (ab : a ≤ b) (_bz : b ≤ z)
    (sx : 2^b+1=(2^a+1)*x) (sy : 2^z+1=(2^b+1)*y)
    (total : evaluate c false x*evaluate c false y=2^(z-a)) :
    evaluate c false x=2^(b-a) := by
  have px : 0<x := by
    by_contra! h
    have zero : x=0 := by omega
    simp [zero] at sx
  have py : 0<y := by
    by_contra! h
    have zero : y=0 := by omega
    simp [zero] at sy
  have dx : evaluate c false x ∣ 2^(z-a) := total ▸ dvd_mul_right _ _
  have dy : evaluate c false y ∣ 2^(z-a) := total ▸ dvd_mul_left _ _
  obtain ⟨t,_,tx⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dx
  obtain ⟨u,_,uy⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dy
  have ht := exponent_lower sx ((input_le_terminal c px).trans_eq tx)
  have hu := exponent_lower sy ((input_le_terminal c py).trans_eq uy)
  rw [tx,uy,←pow_add] at total
  have sum := (Nat.pow_right_injective (by decide : 2 ≤ 2)) total
  rw [tx,show t=b-a by omega]

theorem candidate_dvd {a b c : ℕ} (ab : a≤b) (seed : 2^a+1∣2^b+1) :
    candidate c a ∣ candidate c b := by
  obtain ⟨x,sx⟩ := seed
  have px : 0<x := by
    by_contra! h
    have zero : x=0 := by omega
    simp [zero] at sx
  unfold candidate
  apply Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 ab) (dvd_refl c))
  apply Nat.mul_dvd_mul_left
  rw [sx,mul c true (by positivity) px]
  exact dvd_mul_right _ _

private theorem interpolate_seeds {n m a b z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (na : n.factorization 2=a) (mz : m.factorization 2=z) (ha : 0<a)
    (ab : a≤b) (bz : b≤z) (first : 2^a+1∣2^b+1) (second : 2^b+1∣2^z+1) :
    ∃l,Erdos1052.IsUnitaryPerfect l ∧ core l=core n ∧ l.factorization 2=b ∧ n∣l ∧ l∣m := by
  let c := core n
  obtain ⟨oc,pc,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd c at oc
  change ∀p∈c.primeFactors,2≤c.factorization p at pc
  have hb := ha.trans_le ab
  have hz := hb.trans_le bz
  have low := (terminal_test oc pc ha).mp ⟨n,hn,rfl,na⟩
  have high := (terminal_test oc pc hz).mp ⟨m,hm,same.symm,mz⟩
  obtain ⟨x,sx⟩ := first
  obtain ⟨y,sy⟩ := second
  have px : 0<x := by
    by_contra! h
    have zero : x=0 := by omega
    simp [zero] at sx
  have py : 0<y := by
    by_contra! h
    have zero : y=0 := by omega
    simp [zero] at sy
  have square := high.1
  rw [sy,mul c true (by positivity) py,←Nat.mul_assoc] at square
  have sqa := Nat.squarefree_mul_iff.mp square |>.2.1
  have total : evaluate c false x*evaluate c false y=2^(z-a) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0<2^(a+1)) oc.pos)
    calc
      _ = evaluate c false (sig c)*(evaluate c false (2^a+1)*evaluate c false x*
          evaluate c false y) := by rw [←low.2];ring
      _ = 2^(z+1)*c := by
        have h := high.2
        rw [sy,mul c false (by positivity) py,sx,mul c false (by positivity) px] at h
        exact h
      _ = _ := by rw [Nat.mul_right_comm,←pow_add,show a+1+(z-a)=z+1 by omega]
  have forced := forced_first c ab bz sx sy total
  have finalBudget : evaluate c false (sig c)*evaluate c false (2^b+1)=2^(b+1)*c := by
    rw [sx,mul c false (by positivity) px,←Nat.mul_assoc,low.2,forced,Nat.mul_right_comm,←pow_add]
    congr 2
    omega
  obtain ⟨l,hl,lc,lb⟩ := (terminal_test oc pc hb).mpr ⟨sqa,finalBudget⟩
  have en : n=candidate c a := (balance hn na ha).1
  have em := (balance hm mz hz).1
  rw [←same] at em
  change m=candidate c z at em
  have el := (balance hl lb hb).1
  rw [lc] at el
  change l=candidate c b at el
  refine ⟨l,hl,lc,lb,?_,?_⟩
  · rw [en,el];exact candidate_dvd ab ⟨x,sx⟩
  · rw [el,em];exact candidate_dvd bz ⟨y,sy⟩

/-- Every divisor index is realized by an actual unitary-perfect number between
the two given numbers under divisibility, with exactly their same odd powerful core. -/
theorem interpolate {n m k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (ha : 0<n.factorization 2) (ratio : m.factorization 2=n.factorization 2*k) (ok : Odd k)
    {d : ℕ} (dk : d∣k) :
    ∃l,Erdos1052.IsUnitaryPerfect l ∧ core l=core n ∧
      l.factorization 2=n.factorization 2*d ∧ n∣l ∧ l∣m := by
  obtain ⟨v,hk⟩ := dk
  have odds := Nat.odd_mul.mp (hk ▸ ok)
  let a := n.factorization 2
  apply interpolate_seeds hn hm same (a:=a) rfl ratio ha
  · exact Nat.le_mul_of_pos_right a odds.1.pos
  · exact Nat.mul_le_mul_left a (Nat.le_of_dvd ok.pos ⟨v,hk⟩)
  · simpa only [one_pow,←pow_mul] using odds.1.nat_add_dvd_pow_add_pow (2^a) 1
  · rw [hk,←Nat.mul_assoc,pow_mul (2:ℕ) (a*d) v]
    simpa using odds.2.nat_add_dvd_pow_add_pow ((2:ℕ)^(a*d)) 1

#print axioms input_le_terminal
#print axioms exponent_lower
#print axioms candidate_dvd
#print axioms interpolate
end CoreInterpolation
