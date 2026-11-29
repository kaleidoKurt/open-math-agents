import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! # Finitely many unitary perfect numbers at each binary exponent

The bounded-exponent finiteness statement was already proved by @Salofe
in merged event PR 41143. This version gives an explicit size bound using
the fixed-exponent argument of @ubuwaits, LargePrimeBranches, section 7.
https://github.com/lefttosolve2/open-math-agents/pull/41143
The registered `odd_component_data` supplies the full odd prime
powers using the unitary-divisor product of @adammcarter. The rational-gap
estimate below comes from `OddFiveSize.component_bound`. Its hypotheses
allow arbitrary positive components.
https://github.com/kaleidoKurt/open-math-agents/blob/862dd7d37ed72a2cbc9991c81f6946a1902973c4/research/erdos1052-five-classification/OddFivePrimeFactors.lean
No restriction is imposed on the repeated odd core. -/
namespace VariableComponentSize

def up (L : List ℕ) := (L.map (· + 1)).prod

private theorem prod_le_up (L : List ℕ) : L.prod ≤ up L := by
  induction L with
  | nil => rfl
  | cons h T ih =>
    change h*T.prod ≤ (h+1)*up T
    exact Nat.mul_le_mul (by omega) ih

/-- An elementary product form of the union bound. -/
private theorem shortfall (m : ℕ) (L : List ℕ) (h : ∀ x ∈ L, m ≤ x) :
    (m+1)*up L ≤ (m+1)*L.prod + L.length*up L := by
  induction L with
  | nil => simp [up]
  | cons x T ih =>
    have hx := h x (by simp)
    have hi := ih (fun z hz => h z (by simp [hz]))
    have h1 := Nat.mul_le_mul_left x hi
    have h2 := Nat.mul_le_mul_right (up T) (show m+1 ≤ x+1 by omega)
    change (m+1)*((x+1)*up T) ≤ (m+1)*(x*T.prod)+(T.length+1)*((x+1)*up T)
    nlinarith only [h1,h2,Nat.zero_le (T.length*up T)]

private theorem up_pos (L : List ℕ) : 0 < up L := by
  induction L with
  | nil => decide
  | cons x T ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem prod_lt_up (x : ℕ) (T : List ℕ) : (x::T).prod < up (x::T) := by
  change x*T.prod < (x+1)*up T
  have h := Nat.mul_le_mul_left x (prod_le_up T)
  have hh := up_pos T
  nlinarith only [h,hh]

private theorem next_le {U V x : ℕ} {T : List ℕ} (hV : 0<V)
    (E : U*up (x::T) = V*(x::T).prod) (hs : ∀ y ∈ T, x ≤ y) :
    x+1 ≤ (T.length+1)*V := by
  let L := x::T
  have h : ∀ y ∈ L, x ≤ y := by simpa [L] using And.intro (le_refl x) hs
  have hlt := prod_lt_up x T
  have hu : U < V := by
    by_contra! hv
    have h₁ := Nat.mul_le_mul_right (up L) hv
    have h₂ : V*L.prod < V*up L := Nat.mul_lt_mul_of_pos_left hlt hV
    change U*up L = V*L.prod at E
    omega
  have hn := shortfall x L h
  have hprod := Nat.mul_le_mul_left V hn
  have hplus := Nat.mul_le_mul_right ((x+1)*up L) (show U+1 ≤ V by omega)
  change U*up L = V*L.prod at E
  have hEq := congrArg ((x+1)*·) E
  have hfin : (x+1)*up L ≤ (L.length*V)*up L := by
    nlinarith only [hprod,hplus,hEq]
  exact Nat.le_of_mul_le_mul_right hfin (up_pos L)

/-- If the denominators of a finite exact completion are ordered increasingly,
each update multiplies the current denominator by at most m times itself. -/
theorem component_bound {U V M : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0<x)
    (hs : L.Pairwise (· ≤ ·)) (hV : 0<V) (hM : L.length≤M)
    (E : U*up L=V*L.prod) :
    ∀ z ∈ L, z ≤ (M*V)^(2^(L.length-1)) := by
  induction L generalizing U V with
  | nil => simp
  | cons x T ih =>
    have hx := hpos x (by simp)
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    have hnext := next_le hV E hl
    have hn : x ≤ M*V := by
      have h := Nat.mul_le_mul_right V hM
      simp only [List.length_cons] at h
      omega
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hzt
    · exact hn.trans (Nat.le_self_pow (by positivity) _)
    · have hT : T ≠ [] := by rintro rfl; simp at hzt
      have hTlen : 0<T.length := List.length_pos_iff.mpr hT
      have E' : (U*(x+1))*up T=(V*x)*T.prod := by
        change U*((x+1)*up T) = V*(x*T.prod) at E
        simpa [Nat.mul_assoc] using E
      have h := ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj)) ht
        (Nat.mul_pos hV hx) (by simpa using Nat.le_trans (Nat.le_succ _) hM) E' z hzt
      have hsq : M*(V*x)≤(M*V)^2 := by
        rw [pow_two,← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ hn
      have hpow := Nat.pow_le_pow_left hsq (2^(T.length-1))
      apply h.trans (le_trans hpow ?_)
      rw [← pow_mul, List.length_cons, Nat.add_sub_cancel]
      rw [show 2*2^(T.length-1) = 2^T.length by
        rw [Nat.mul_comm, ← pow_succ]; congr 1; omega]

end VariableComponentSize

namespace VariableExponentFinite
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main

/-- An explicit, coarse bound for the size of a unitary-perfect number. -/
def ceiling (a : ℕ) := 2^a * (((a+1)*2^(a+1))^(2^a))^(a+1)

theorem size {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : n.factorization 2=a) :
    n≤ceiling a := by
  classical
  obtain ⟨Q,odd,_,number,balance⟩ := odd_component_data hn
  rw [ha] at number balance
  have two : 2^Q.card∣∏q∈Q,(1+q) := by
    rw [←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    rw [Nat.add_comm,←even_iff_two_dvd]
    exact (odd q hq).1.add_one
  have div : 2^Q.card∣2*n := balance ▸ dvd_mul_of_dvd_right two _
  have cnt := (Nat.factorization_le_iff_dvd (pow_ne_zero Q.card (by decide : (2:ℕ)≠0))
    (Nat.mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mpr div 2
  rw [Nat.prime_two.factorization_pow,Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_eq_same,ha] at cnt
  have card : Q.card≤a+1 := by omega
  let L := Q.toList.mergeSort (fun x y=>decide (x≤y))
  have perm : L.Perm Q.toList := List.mergeSort_perm _ _
  have sorted : L.Pairwise (·≤·) := List.pairwise_mergeSort' _ _
  have positive : ∀x∈L, 0<x := fun x hx=>
    (by have h:= (odd x (Finset.mem_toList.mp (perm.mem_iff.mp hx))).2;omega)
  have length : L.length=Q.card := by simpa using perm.length_eq
  have eq : (if a=0 then 1 else 1+2^a)*VariableComponentSize.up L=2^(a+1)*L.prod := by
    rw [VariableComponentSize.up,(perm.map _).prod_eq,perm.prod_eq,Finset.prod_map_toList,Finset.prod_toList]
    rw [number] at balance
    simpa only [pow_succ,Nat.add_comm 1,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using balance
  let B := ((a+1)*2^(a+1))^(2^a)
  have bp : 0<B := by dsimp [B];positivity
  have cap (x : ℕ) (hx : x∈Q) : x≤B := by
    have step := VariableComponentSize.component_bound L positive sorted (by positivity : 0<2^(a+1))
      (length.trans_le card) eq x (perm.mem_iff.mpr (Finset.mem_toList.mpr hx))
    apply step.trans (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by decide : 0<2) _))
    omega
  have product : (∏x∈Q,x) ≤ B^Q.card := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod' cap
  rw [number]
  exact Nat.mul_le_mul_left _ (product.trans (Nat.pow_le_pow_right bp card))

/-- This fiber is finite even when the odd powerful core varies. -/
theorem fixed (a : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2=a}.Finite :=
  (Set.finite_Iic (ceiling a)).subset fun _ h=>size h.1 h.2

/-- A uniform bound on the binary exponent is equivalent to Erdős 1052. -/
theorem root_iff : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    ∃ A : ℕ, ∀n, Erdos1052.IsUnitaryPerfect n → n.factorization 2≤A := by
  constructor
  · intro finite
    obtain ⟨A,up⟩ := (finite.image (fun n : ℕ=>n.factorization 2)).bddAbove
    exact ⟨A,fun n h=>up ⟨n,h,rfl⟩⟩
  · rintro ⟨A,up⟩
    apply ((Set.finite_Iic A).biUnion (fun a _=>fixed a)).subset
    intro n h
    exact Set.mem_iUnion₂.mpr ⟨n.factorization 2,up n h,h,rfl⟩

#print axioms size
#print axioms fixed
#print axioms root_iff
end VariableExponentFinite
