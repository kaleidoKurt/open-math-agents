import Mathlib

/-! # A simultaneous gap bound for finitely many positive dyadic approximants

A strictly larger dyadic approximation to a rational product cannot be
arbitrarily close relative to its denominator. All coordinates may use
different truncation indices. -/

namespace DyadicRayGap

/-- A binary tail whose first remaining digit has position K 0. -/
theorem dyadic_tail (K : ℕ → ℕ) (inc : StrictMono K) :
    0 < ∑'n,(1/2:ℝ)^(K n) ∧
    (∑'n,(1/2:ℝ)^(K n)) ≤ 2/(2:ℝ)^(K 0) := by
  have spread (n : ℕ) : K 0+n ≤ K n := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact Nat.succ_le_succ ih |>.trans (inc (Nat.lt_succ_self n))
  have nonnegative (i : ℕ) : 0 ≤ (1/2:ℝ)^(K i) := by positivity
  have geom := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have major := geom.mul_left ((1/2:ℝ)^(K 0))
  have compare (i : ℕ) : (1/2:ℝ)^(K i) ≤ (1/2:ℝ)^(K 0)*(1/2:ℝ)^i := by
    rw [←pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (spread i)
  have summable := Summable.of_nonneg_of_le nonnegative compare major
  refine ⟨summable.tsum_pos nonnegative 0 (by positivity),?_⟩
  have ub := summable.tsum_le_tsum compare major
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)] at ub
  norm_num [div_pow,div_eq_mul_inv,mul_comm] at ub ⊢
  exact ub

theorem rational_separation {C D N Q : ℕ} (d : 0 < D) (q : 0 < Q)
    (lt : (C:ℝ)/D < (N:ℝ)/Q) :
    (1:ℝ)/((D:ℝ)*Q) ≤ (N:ℝ)/Q - (C:ℝ)/D := by
  have dr : 0 < (D:ℝ) := by exact_mod_cast d
  have qr : 0 < (Q:ℝ) := by exact_mod_cast q
  have crossed : C*Q<N*D := by exact_mod_cast (div_lt_div_iff₀ dr qr).mp lt
  have step : (C:ℝ)*Q+1 ≤ (N:ℝ)*D := by exact_mod_cast (Nat.succ_le_of_lt crossed)
  apply (div_le_iff₀ (mul_pos dr qr)).mpr
  calc (1:ℝ) ≤ N*D-C*Q := by linarith
       _ = ((N:ℝ)/Q-(C:ℝ)/D)*(D*Q) := by field_simp

private theorem contracted_error {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (pos : ∀i∈s,0≤x i) (xy : ∀i∈s,x i≤y i) (cap : ∀i∈s,y i≤1) :
    (∏i∈s,y i)-(∏i∈s,x i) ≤ ∑i∈s,(y i-x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have inside (i) (h : i∈s) : i∈insert j s := Finset.mem_insert_of_mem h
    have here : j∈insert j s := Finset.mem_insert_self _ _
    have err := ih (fun i h => pos i (inside i h)) (fun i h => xy i (inside i h))
      (fun i h => cap i (inside i h))
    have sum_nonneg : 0 ≤ ∑i∈s,(y i-x i) :=
      Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (xy i (inside i hi)))
    have yp : (∏i∈s,y i) ≤ 1 := by
      calc (∏i∈s,y i) ≤ ∏_i∈s,(1:ℝ) :=
             Finset.prod_le_prod (fun i hi => (pos i (inside i hi)).trans (xy i (inside i hi)))
               (fun i hi => cap i (inside i hi))
           _ = _ := by simp
    have first := mul_le_mul_of_nonneg_left yp (sub_nonneg.mpr (xy j here))
    have second := mul_le_mul_of_nonneg_left err (pos j here)
    have third := mul_le_mul_of_nonneg_right ((xy j here).trans (cap j here)) sum_nonneg
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    linarith only [first,second,third]

theorem product_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (x y P : ι → ℝ)
    (pos : ∀i∈s,0<x i) (xy : ∀i∈s,x i≤y i) (cap : ∀i∈s,y i≤P i) :
    (∏i∈s,y i)-(∏i∈s,x i) ≤ ∑i∈s, (∏j∈s.erase i,P j)*(y i-x i) := by
  have pp (i) (hi : i∈s) : 0<P i := (pos i hi).trans_le ((xy i hi).trans (cap i hi))
  have normalized := contracted_error s (fun i=>x i/P i) (fun i=>y i/P i)
    (fun i hi => div_nonneg (pos i hi).le (pp i hi).le)
    (fun i hi => div_le_div_of_nonneg_right (xy i hi) (pp i hi).le)
    (fun i hi => (div_le_one (pp i hi)).mpr (cap i hi))
  simp only [Finset.prod_div_distrib, ←sub_div] at normalized
  apply ((div_le_iff₀ (Finset.prod_pos pp)).mp normalized).trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.prod_erase_mul s P hi]
  field_simp [(pp i hi).ne']

theorem no_common_gap {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (p P k : ι → ℕ) {L C D : ℕ} (d : 0<D)
    (pos : ∀i∈s,0<x i) (strict : ∀i∈s,x i < (p i:ℝ)/2^(k i))
    (cap : ∀i∈s,(p i:ℝ)/2^(k i) ≤ P i)
    (tail : ∀i∈s,(p i:ℝ)/2^(k i)-x i ≤ 2/(2:ℝ)^L)
    (product : (∏i∈s,x i)=(C:ℝ)/D) :
    2^L ≤ (2*D*(∑i∈s, ∏j∈s.erase i,P j))*2^(∑i∈s,k i) := by
  let y := fun i => (p i:ℝ)/2^(k i)
  let Q : ℕ := 2^(∑i∈s,k i)
  let N := ∏i∈s,p i
  let W := ∑i∈s,∏j∈s.erase i,P j
  have numerator : (∏i∈s,y i)=(N:ℝ)/Q := by
    simp [y,N,Q,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
  have lt := Finset.prod_lt_prod_of_nonempty pos strict hs
  change (∏i∈s,x i) < ∏i∈s,y i at lt
  rw [product,numerator] at lt
  have sep := rational_separation d (show 0<Q by dsimp [Q];positivity) lt
  rw [←numerator,←product] at sep
  have err := product_error s x y (fun i => (P i:ℝ)) pos (fun i hi=>(strict i hi).le) cap
  have upper : (∑i∈s,(∏j∈s.erase i,(P j:ℝ))*(y i-x i)) ≤ (W:ℝ)*(2/2^L) := by
    dsimp [W]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (tail i hi) (by positivity))
  have entire := sep.trans (err.trans upper)
  have dr : 0<(D:ℝ) := by exact_mod_cast d
  have qr : 0<(Q:ℝ) := by dsimp [Q];positivity
  rw [←mul_div_assoc] at entire
  have out := (div_le_div_iff₀ (mul_pos dr qr) (by positivity : 0<(2:ℝ)^L)).mp entire
  have rr : (2:ℝ)^L ≤ (2*D*W)*Q := by linarith only [out]
  exact_mod_cast rr

/-- Logarithmic form of the separation bound, with an explicit additive constant. -/
theorem log_gap {L T H : ℕ} (h : 2^L ≤ H*2^T) :
    L ≤ T + H.log2 := by
  have nz : H ≠ 0 := by rintro rfl; simp at h
  have prod (t : ℕ) : Nat.log 2 (H*2^t) = Nat.log 2 H + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,←Nat.mul_assoc,Nat.log_mul_base (by decide) (by positivity),ih]
      omega
  have bound := (Nat.le_log2 (show H*2^T ≠ 0 by positivity)).mpr h
  rw [Nat.log2_eq_log_two,prod] at bound
  rw [Nat.log2_eq_log_two]
  omega

/-- The tail exponents can start at different positions in different rays. -/
theorem no_simultaneous_supergap {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (p P k : ι → ℕ) (K : ι → ℕ → ℕ) {L C D : ℕ} (d : 0<D)
    (pos : ∀i∈s,0<x i) (cap : ∀i∈s,(p i:ℝ)/2^(k i) ≤ P i)
    (digits : ∀i∈s,(p i:ℝ)/2^(k i)-x i = ∑'n,(1/2:ℝ)^(K i n))
    (steps : ∀i∈s,StrictMono (K i)) (first : ∀i∈s,L ≤ K i 0)
    (product : (∏i∈s,x i)=(C:ℝ)/D) :
    L ≤ (∑i∈s,k i) + (2*D*(∑i∈s, ∏j∈s.erase i,P j)).log2 := by
  have error (i) (hi : i∈s) := dyadic_tail (K i) (steps i hi)
  apply log_gap (no_common_gap s hs x p P k d pos ?_ cap ?_ product)
  · intro i hi
    exact sub_pos.mp ((digits i hi).symm ▸ (error i hi).1)
  · intro i hi
    rw [digits i hi]
    exact (error i hi).2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (first i hi)))

/-- For a chronological merge of two rays, each jump replaces one last
exponent and the other is at most the preceding event time. -/
theorem two_ray_fibonacci (k₁ k₂ t : ℕ → ℕ) (A M : ℕ)
    (updates : ∀m, (k₁ (m+1)=t (m+1) ∧ k₂ (m+1)≤t m) ∨
      (k₂ (m+1)=t (m+1) ∧ k₁ (m+1)≤t m))
    (gap : ∀m,t (m+1)≤k₁ m+k₂ m+A)
    (start₀ : t 0+A≤M) (start₁ : t 1+A≤M) :
    ∀m,t m+A ≤ M*Nat.fib (m+1) := by
  have step (m) : t (m+2)+A ≤ (t (m+1)+A)+(t m+A) := by
    have g := gap (m+1)
    change t (m+2)≤k₁ (m+1)+k₂ (m+1)+A at g
    rcases updates m with h|h <;> omega
  have pair (m) : t m+A ≤ M*Nat.fib (m+1) ∧ t (m+1)+A ≤ M*Nat.fib (m+2) := by
    induction m with
    | zero => simpa using And.intro start₀ start₁
    | succ m ih =>
      refine ⟨ih.2,?_⟩
      have bound := (step m).trans (Nat.add_le_add ih.2 ih.1)
      change t (m+2)+A ≤ M*Nat.fib ((m+1)+2)
      rw [Nat.fib_add_two (n:=m+1),Nat.mul_add]
      exact bound.trans_eq (Nat.add_comm _ _)
  exact fun m => (pair m).1

end DyadicRayGap
