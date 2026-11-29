import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R1

/-! A bound on the binary exponent of unitary perfect numbers coprime to three.
Credit: @kaleidoKurt. The public source reductions used below are cited at the
path decomposition and the Euler-product estimate. -/


namespace DenseNoThree

def risingWeight (p : ℕ) : ℚ :=
  (∑ u ∈ Finset.Icc 1 8, if (2^u*p-1).Prime ∧ (2^u*p-1)%3 = 1 then
    2 / (2^u*(p:ℚ)-2) else 0) + 2/(256*(p:ℚ)-1)

def removal (p : ℕ) : ℚ :=
  if p = 7 then (8/7)*(56/54)
  else if p = 13 then ((14/13)*(104/102))/(56/54)
  else if p = 31 then (32/31)*(248/246)
  else if p = 61 then ((62/61)*(488/486))/(248/246)
  else if p = 127 then (128/127)*(1016/1014)
  else 1

def discount (p : ℕ) : ℚ := 2*(removal p-1)/(removal p+1)

def base : ℚ := (1025/1024)*((8/7)*(14/13)*(104/102))*((32/31)*(62/61)*(488/486))*
  ((128/127)*(1016/1014))*(2048/2047)

def gamma (m : ℕ) : ℚ := 4*(m:ℚ)^2/(3*((m:ℚ)^2-1))

def cmin (m : ℕ) : ℚ := 1+1/(2*((m:ℚ)-1))

def expPoly (x : ℚ) : ℚ := 1+x+x^2/2+x^3/6+x^4/24+x^5/100

end DenseNoThree


namespace DenseNoThree
open scoped BigOperators

-- An exact bound for the logarithm of each Euler factor, with uniform minimum m.
theorem log_geom_le {m p : ℝ} (hm : 1 < m) (hp : m ≤ p) :
    Real.log (p/(p-1)) ≤ (1+1/(2*(m-1)))/p := by
  have hp1 : 1 < p := hm.trans_le hp
  have hpos : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have hge : 1 ≤ p/(p-1) := (le_div_iff₀ (by linarith)).2 (by linarith)
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hge)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos] at h
  have hiden : (p/(p-1)-(p/(p-1))⁻¹)/2 = (1+1/(2*(p-1)))/p := by
    rw [inv_div]
    field_simp [show p-1 ≠ 0 by linarith, show p ≠ 0 by linarith]; ring
  rw [hiden] at h
  apply h.trans
  gcongr

-- Bound a positive Euler product by the exponential of the reciprocal sum.
theorem euler_le {S : Finset ℕ} {m : ℕ} (hm : 2 ≤ m) (hmin : ∀ p∈S, m ≤ p) :
    (∏ p∈S, ((p:ℝ)/(p-1))) ≤ Real.exp ((1+1/(2*((m:ℝ)-1)))*(∑ p∈S, 1/(p:ℝ))) := by
  have hp (p) (h : p∈S) : 1 < (p:ℝ) := by exact_mod_cast (show 1<p by have := hmin p h; omega)
  have hprod : 0 < ∏ p∈S, ((p:ℝ)/(p-1)) := Finset.prod_pos fun p h => div_pos (by linarith [hp p h]) (by linarith [hp p h])
  rw [← Real.exp_log hprod,Real.exp_le_exp, Real.log_prod (fun p h => (div_pos (by linarith [hp p h]) (by linarith [hp p h])).ne'),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p h
  simpa only [div_eq_mul_inv,one_mul] using log_geom_le (m:=(m:ℝ)) (p:=(p:ℝ)) (by exact_mod_cast (show 1 < m by omega)) (by exact_mod_cast hmin p h)

-- Pass the nonlinear surplus to an additive charge for each repeated prime.
theorem secant {c R r E : ℝ} (hR : 0≤R) (hr : 0<r) (hRr : R≤r)
    (hE : Real.exp (c*r) ≤ E) :
    Real.exp (c*R)-1-R ≤ ((E-1-r)/r)*R := by
  have hu : 0≤R/r := div_nonneg hR hr.le
  have hv : 0≤1-R/r := by rw [sub_nonneg,div_le_one hr];exact hRr
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (c*r)) hv hu (by ring : 1-R/r+R/r=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  have heq : R/r*(c*r) = c*R := by field_simp <;> ring
  rw [heq] at h
  calc Real.exp (c*R)-1-R ≤ (1-R/r+(R/r)*E)-1-R := by linarith [mul_le_mul_of_nonneg_left hE hu]
    _ = _ := by field_simp <;> ring

theorem exp_poly {x : ℚ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x:ℝ) ≤ ((expPoly x:ℚ):ℝ) := by
  have h := Real.exp_bound' (x := (x:ℝ)) (n := 5) (by exact_mod_cast hx) (by exact_mod_cast hx1) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold expPoly
  push_cast
  linarith

end DenseNoThree


namespace DenseNoThree
open Finset

def leafCost (q : ℕ) : ℚ := 2/((q:ℚ)-1)

def part (q : ℕ) := (q+1)/2^(q+1).factorization 2

-- Positive terms in a geometrically spaced fiber of shifted primes.
theorem gap_sum (d : ℕ) (hd : 2 ≤ d) : ∀ (k : ℕ) (Q : Finset ℕ) (b : ℕ),
    Q.card = k → 3 ≤ b → (∀ q∈Q, b ≤ q+1) →
    (∀ q∈Q, ∀ t∈Q, q<t → d*(q+1) ≤ t+1) →
    ∑ q∈Q, leafCost q ≤ 2*(d:ℚ)/(((d:ℚ)-1)*((b:ℚ)-2)) := by
  intro k; induction k with
  | zero =>
    intro Q b h hb hq hs
    rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
    have h1 : (2:ℚ) ≤ d := by exact_mod_cast hd
    have h2 : (3:ℚ) ≤ b := by exact_mod_cast hb
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  | succ k ih =>
    intro Q b h hb hq hs
    have hn : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q := Q.min' hn
    have hqin : q ∈ Q := Finset.min'_mem _ _
    have hqr := hq q hqin
    have hbd : 3 ≤ d*(q+1) := by nlinarith
    have hh := ih (Q.erase q) (d*(q+1)) (by rw [Finset.card_erase_of_mem hqin,h];omega) hbd
      (fun t ht => hs q hqin t (Finset.mem_of_mem_erase ht) (by
        have := Finset.min'_le Q t (Finset.mem_of_mem_erase ht)
        have := Finset.ne_of_mem_erase ht
        change q ≤ t at ‹Q.min' _ ≤ t›
        omega))
      (fun x hx y hy => hs x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [← Finset.add_sum_erase Q _ hqin]
    have hdq : (2:ℚ) ≤ d := by exact_mod_cast hd
    have hbq : (3:ℚ) ≤ b := by exact_mod_cast hb
    have hqq : (b:ℚ) ≤ (q:ℚ)+1 := by exact_mod_cast hqr
    have hd0 : 0 < (d:ℚ)-1 := by linarith
    have hq0 : 0 < (q:ℚ)-1 := by linarith
    have hden : 0 < (d:ℚ)*((q:ℚ)+1)-2 := by nlinarith
    push_cast at hh
    calc leafCost q + ∑ t ∈ Q.erase q, leafCost t
        ≤ leafCost q + 2*(d:ℚ)/(((d:ℚ)-1)*((d:ℚ)*((q:ℚ)+1)-2)) := by linarith
      _ ≤ 2/((q:ℚ)-1) + 2/(((d:ℚ)-1)*((q:ℚ)-1)) := by
        apply add_le_add (le_refl _)
        rw [div_le_div_iff₀ (mul_pos hd0 hden) (mul_pos hd0 hq0)]
        have haux : (d:ℚ)*((q:ℚ)-1) ≤ (d:ℚ)*((q:ℚ)+1)-2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left haux hd0.le]
      _ = 2*((d:ℚ))/(((d:ℚ)-1)*((q:ℚ)-1)) := by field_simp;ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hd0 (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) hd0.le)

theorem fiber_spacing {m : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q+1=2^(q+1).factorization 2*m) :
    ∀ q∈Q, ∀ t∈Q, q<t → 2*(q+1) ≤ t+1 := by
  intro q hq t ht hlt
  let u := (q+1).factorization 2
  let v := (t+1).factorization 2
  have e : q+1=2^u*m := hQ q hq
  have e' : t+1=2^v*m := hQ t ht
  have huv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide) h)
    omega
  have h := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide) huv)
  have he : 2^(u+1)*m = 2*(2^u*m) := by ring
  change 2^(u+1)*m ≤ 2^v*m at h
  rw [he,← e, ← e'] at h
  exact h

theorem fiber_spacing_four {m : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, (q+1)%3=2 ∧ q+1=2^(q+1).factorization 2*m) :
    ∀ q∈Q, ∀ t∈Q, q<t → 4*(q+1) ≤ t+1 := by
  intro q hq t ht hlt
  obtain ⟨h3,e⟩ := hQ q hq
  obtain ⟨h3',e'⟩ := hQ t ht
  let u := (q+1).factorization 2
  let v := (t+1).factorization 2
  change q+1=2^u*m at e
  change t+1=2^v*m at e'
  have huv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide) h)
    omega
  have hh : v ≠ u+1 := by
    intro h
    have : t+1=2*(q+1) := by rw [e',h,e];ring
    omega
  have h := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : u+2 ≤ v))
  have he : 2^(u+2)*m = 4*(2^u*m) := by ring
  omega

theorem prime_fiber (p : ℕ) (hp : 2 ≤ p) (Q : Finset ℕ)
    (hQ : ∀ q∈Q, q.Prime ∧ q%3=1 ∧ 1≤(q+1).factorization 2 ∧ q+1=2^(q+1).factorization 2*p) :
    ∑ q∈Q, leafCost q ≤ risingWeight p := by
  classical
  let u := fun q : ℕ => (q+1).factorization 2
  let A := Q.filter (fun q => u q ≤ 8)
  let B := Q.filter (fun q => ¬ u q ≤ 8)
  let w := fun j : ℕ => if (2^j*p-1).Prime ∧ (2^j*p-1)%3 = 1 then 2/((2:ℚ)^j*(p:ℚ)-2) else 0
  have hi : ∀ q∈A, ∀ t∈A, u q = u t → q=t := by
    intro q hq t ht h
    have e := (hQ q (Finset.mem_filter.mp hq).1).2.2.2
    have e' := (hQ t (Finset.mem_filter.mp ht).1).2.2.2
    change q+1=2^(u q)*p at e
    change t+1=2^(u t)*p at e'
    rw [h] at e
    omega
  have hu : A.image u ⊆ Finset.Icc 1 8 := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Icc.mpr ⟨(hQ q (Finset.mem_filter.mp hq).1).2.2.1,(Finset.mem_filter.mp hq).2⟩
  have hpq : (2:ℚ) ≤ p := by exact_mod_cast hp
  have ha : (∑ q∈A, leafCost q) ≤ ∑ j∈Finset.Icc 1 8, w j := by
    calc _ = ∑ j∈A.image u, w j := by
           rw [Finset.sum_image hi]
           apply Finset.sum_congr rfl
           intro q hq
           obtain ⟨pr,hmod,_,e⟩ := hQ q (Finset.mem_filter.mp hq).1
           change q+1=2^(u q)*p at e
           have en : 2^(u q)*p-1=q := by omega
           have er : (2:ℚ)^(u q)*(p:ℚ)=(q:ℚ)+1 := by exact_mod_cast e.symm
           simp only [w,en,if_pos (And.intro pr hmod), er,leafCost]
           ring_nf
         _ ≤ _ := by
           apply Finset.sum_le_sum_of_subset_of_nonneg hu
           intro j hj _
           dsimp only [w]; split_ifs <;> try rfl
           have hpow : (1:ℚ) ≤ 2^j := one_le_pow₀ (by norm_num)
           exact div_nonneg (by norm_num) (by nlinarith)
  have hb := gap_sum 2 (by decide) B.card B (512*p) rfl (by omega)
    (fun q hq => by
      obtain ⟨hmem,hbig⟩ := Finset.mem_filter.mp hq
      have e := (hQ q hmem).2.2.2
      have h9 : 9 ≤ u q := by omega
      exact e ▸ (Nat.mul_le_mul_right p (Nat.pow_le_pow_right (n:=2) (by decide) h9)))
    (fiber_spacing (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).2.2.2))
  have hb' : ∑ q∈B, leafCost q ≤ 2/(256*(p:ℚ)-1) := by
    refine hb.trans_eq ?_
    push_cast
    have h1 : 512*(p:ℚ)-2 ≠ 0 := by linarith
    have h2 : 256*(p:ℚ)-1 ≠ 0 := by linarith
    norm_num only [Nat.cast_ofNat, mul_one, Nat.cast_mul, one_mul, Nat.reduceSub] at *
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  have hsum := add_le_add ha hb'
  rw [Finset.sum_filter_add_sum_filter_not] at hsum
  exact hsum


-- The finite geometric and smooth-sum bounds are reproduced from the public SixteenKernel
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1 (PR 51490).
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

-- The degree-at-least-two fibers are disjoint from 1 and the generators.
theorem smooth_surplus {S U : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    (hu : ∀ v∈U, 0 < v ∧ v≠1 ∧ v∉S ∧ ∀ r, r.Prime → r∣v → r∈S) :
    ∑ v∈U, 1/(v:ℚ) ≤ (∏ z∈S, ((z:ℚ)/((z:ℚ)-1)))-1-∑ p∈S, 1/(p:ℚ) := by
  have ds : Disjoint U S := Finset.disjoint_left.mpr (fun v hv => (hu v hv).2.2.1)
  have h1 : 1 ∉ U∪S := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (hu 1 h).2.1 rfl
    · exact Nat.not_prime_one (hs 1 h)
  have hfull := smooth_recip S hs (insert 1 (U∪S)) (fun u hg => by
    rcases Finset.mem_insert.mp hg with rfl|hg
    · exact ⟨one_ne_zero,fun r hr hd => (hr.not_dvd_one hd).elim⟩
    rcases Finset.mem_union.mp hg with hg|hg
    · exact ⟨(hu u hg).1.ne', (hu u hg).2.2.2⟩
    · exact ⟨(hs u hg).ne_zero, fun r hr hd => ((Nat.prime_dvd_prime_iff_eq hr (hs u hg)).mp hd) ▸ hg⟩)
  rw [Finset.sum_insert h1, Finset.sum_union ds] at hfull
  norm_num only [Nat.cast_one,div_one] at hfull
  linarith

theorem mixed_fiber {m v : ℕ} (hm : 2 ≤ m) (hv : m^2 ≤ v) (Q : Finset ℕ)
    (hq : ∀ q∈Q, (q+1)%3=2 ∧ 1≤(q+1).factorization 2 ∧ q+1=2^(q+1).factorization 2*v) :
    ∑ q∈Q, leafCost q ≤ gamma m*(1/(v:ℚ)) := by
  have hv2 : 2 ≤ v := by nlinarith
  have hb := gap_sum 4 (by decide) Q.card Q (2*v) rfl (by omega) (fun q h => by
    obtain ⟨-,hu,he⟩ := hq q h
    exact he ▸ Nat.mul_le_mul_right v (Nat.pow_le_pow_right (n:=2) (by decide) hu))
    (fiber_spacing_four (fun q h => ⟨(hq q h).1,(hq q h).2.2⟩))
  have hmr : (2:ℚ) ≤ m := by exact_mod_cast hm
  have hvr : (m:ℚ)^2 ≤ v := by exact_mod_cast hv
  have hvpos : 0 < (v:ℚ) := by exact_mod_cast (by omega : 0 < v)
  refine hb.trans ?_
  unfold gamma
  push_cast
  rw [← div_eq_mul_one_div,div_div, div_le_div_iff₀ (by nlinarith) (mul_pos (by nlinarith) hvpos)]
  nlinarith

-- Group all non-Mersenne roots by the odd part of the successor.
set_option maxHeartbeats 800000 in
theorem nonmersenne_mass {S L : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (hs : ∀ p∈S, p.Prime ∧ m ≤ p)
    (hl : ∀ q∈L, q.Prime ∧ q%3=1 ∧ 2∣q+1 ∧ part q ≠ 1 ∧
      ∀ r, r.Prime → r ≠ 2 → r ∣ q+1 → r∈S) :
    ∑ q∈L, leafCost q ≤ (∑ p∈S, risingWeight p) + gamma m *
      ((∏ p∈S, (p:ℚ)/((p:ℚ)-1))-1-∑ p∈S,1/(p:ℚ)) := by
  classical
  let U := L.image part
  let V := U \ S
  let Q := fun v => L.filter (fun q => part q = v)
  let f := fun v => ∑ q∈Q v, leafCost q
  have hu (v) (h : v∈U) : 0 < v ∧ v≠1 ∧ ∀ r, r.Prime → r∣v → r∈S := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    have hq0 : q+1 ≠ 0 := by omega
    refine ⟨Nat.ordCompl_pos 2 hq0,(hl q hq).2.2.2.1, fun r hr hd => ?_⟩
    exact (hl q hq).2.2.2.2 r hr (fun e => by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two hq0 hd)
      (hd.trans (Nat.ordCompl_dvd (q+1) 2))
  have hqcond (v q) (hq : q∈Q v) : q.Prime ∧ q%3=1 ∧ 1≤(q+1).factorization 2 ∧
      q+1=2^(q+1).factorization 2*v := by
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hq
    exact ⟨(hl q h).1,(hl q h).2.1, Nat.prime_two.factorization_pos_of_dvd (by omega) (hl q h).2.2.1,
      he ▸ (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have hv (v) (h : v∈V) : m^2 ≤ v := by
    obtain ⟨hU,hS⟩ := Finset.mem_sdiff.mp h
    have hprime := Nat.minFac_prime (hu v hU).2.1
    have hmin := (hs _ ((hu v hU).2.2 _ hprime (Nat.minFac_dvd v))).2
    have hcomp : ¬v.Prime := fun hpr => hS ((hu v hU).2.2 v hpr (dvd_refl _))
    exact (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (hu v hU).1 hcomp)
  have hgen : ∑ v∈U∩S, f v ≤ ∑ v∈S,risingWeight v := by
    apply (Finset.sum_le_sum (g:=risingWeight) (fun v h => prime_fiber v (hm.trans (hs v (Finset.mem_inter.mp h).2).2) _ (hqcond v))).trans
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro p hp _
    unfold risingWeight
    have hpp : (2:ℚ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
    apply add_nonneg
    · apply Finset.sum_nonneg;intro u _;split_ifs <;> try rfl
      exact div_nonneg (by norm_num) (by nlinarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=u)])
    · exact div_nonneg (by norm_num) (by linarith)
  have hg : 0 ≤ gamma m := by
    have hmq : (2:ℚ) ≤ m := by exact_mod_cast hm
    unfold gamma
    exact div_nonneg (by positivity) (by nlinarith)
  have hsur := smooth_surplus (U:=V) (fun p h => (hs p h).1) (fun v h =>
    ⟨(hu v (Finset.mem_sdiff.mp h).1).1,(hu v (Finset.mem_sdiff.mp h).1).2.1,(Finset.mem_sdiff.mp h).2,
     (hu v (Finset.mem_sdiff.mp h).1).2.2⟩)
  have hmix := Finset.sum_le_sum (g:=fun (v : ℕ) => gamma m*(1/(v:ℚ))) (s:=V) (fun v h =>
    mixed_fiber hm (hv v h) (Q v) (fun q hq => by
      obtain ⟨-,h3,hd,he⟩ := hqcond v q hq
      exact ⟨by omega,hd,he⟩))
  rw [← Finset.mul_sum] at hmix
  have hsum : ∑ q∈L,leafCost q = ∑ v∈U, f v :=
    (Finset.sum_fiberwise_of_maps_to (g:=part) (t:=U) (f:=leafCost) (fun q h => Finset.mem_image_of_mem _ h)).symm
  rw [hsum, ← Finset.sum_inter_add_sum_sdiff U S f]
  exact add_le_add hgen (hmix.trans (mul_le_mul_of_nonneg_left hsur hg))

end DenseNoThree


namespace DenseNoThree
open scoped BigOperators

theorem euler_charge_bound {S : Finset ℕ} {m : ℕ} {r a : ℚ}
    (hm : 3 ≤ m) (hmin : ∀ p∈S, m ≤ p) (hr : 0 < r) (hx : cmin m * r ≤ 1)
    (ha : gamma m*(expPoly (cmin m*r)-1-r)/r ≤ a)
    (hs : (∑ p∈S, 1/(p:ℚ)) ≤ r) :
    gamma m*((∏ p∈S, (p:ℚ)/((p:ℚ)-1))-1-∑ p∈S,1/(p:ℚ)) ≤
      a*(∑ p∈S,1/(p:ℚ)) := by
  have hmq : (3:ℚ) ≤ m := by exact_mod_cast hm
  have hg : 0 ≤ gamma m := by
    unfold gamma
    exact div_nonneg (by positivity) (by nlinarith)
  have hc : 0 ≤ cmin m := by
    unfold cmin
    exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith))
  let R : ℝ := ∑ p∈S,1/(p:ℝ)
  have hR : 0 ≤ R := Finset.sum_nonneg (fun p _ => by positivity)
  have hRr : R ≤ (r:ℝ) := by
    have h := Rat.cast_le (K:=ℝ).mpr hs
    push_cast at h
    exact h
  have he := euler_le (by omega : 2 ≤ m) hmin
  have he' : (∏ p∈S,(p:ℝ)/(p-1)) ≤ Real.exp ((cmin m:ℝ)*R) := by
    simpa [cmin,R] using he
  have hep := exp_poly (mul_nonneg hc hr.le) hx
  push_cast at hep
  have hsec := secant hR (show (0:ℝ)<r by exact_mod_cast hr) hRr hep
  have hsur := (sub_le_sub_right (sub_le_sub_right he' 1) R).trans hsec
  have hbound := mul_le_mul_of_nonneg_left hsur (show 0 ≤ (gamma m:ℝ) by exact_mod_cast hg)
  have hac : (gamma m:ℝ)*((expPoly (cmin m*r):ℝ)-1-r)/r ≤ a := by exact_mod_cast ha
  have hfin := mul_le_mul_of_nonneg_right hac hR
  have hshift : (gamma m:ℝ)*(((expPoly (cmin m*r):ℝ)-1-r)/r*R) =
       ((gamma m:ℝ)*((expPoly (cmin m*r):ℝ)-1-r)/r)*R := by ring
  rw [hshift] at hbound
  have hf := hbound.trans hfin
  dsimp [R] at hf
  apply Rat.cast_le (K:=ℝ).mp
  push_cast
  exact hf

theorem removal_ge_one (p : ℕ) : 1 ≤ removal p := by
  unfold removal
  split_ifs <;> norm_num

theorem discount_le_log (p : ℕ) : (discount p:ℝ) ≤ Real.log (removal p:ℝ) := by
  have hg : 1 ≤ (removal p:ℝ) := by exact_mod_cast removal_ge_one p
  have h := Real.le_log_one_add_of_nonneg (show 0 ≤ (removal p:ℝ)-1 by linarith)
  rw [show 1+((removal p:ℝ)-1) = removal p by ring,
      show (removal p:ℝ)-1+2 = removal p + 1 by ring] at h
  simpa [discount] using h

theorem log_pressure {S L : Finset ℕ}
    (hs : ∀ p∈S, 2 ≤ p) (hl : ∀ q∈L, 2 ≤ q)
    (hp : 2 ≤ base*(∏ q∈L, ((q:ℚ)+1)/((q:ℚ)-1))*(∏ p∈S,(1+1/(p:ℚ)^2))/(∏ p∈S,removal p)) :
    Real.log 2 ≤ Real.log (base:ℝ) +
      ((∑ q∈L,leafCost q) + (∑ p∈S,1/(p:ℚ)^2) - (∑ p∈S,discount p) : ℚ) := by
  have hb : (0:ℝ) < base := by norm_num [base]
  have hr (p : ℕ) (_ : p∈S) : 0 < (removal p:ℝ) := by
    have h : 1 ≤ (removal p:ℝ) := by exact_mod_cast removal_ge_one p
    linarith
  have hc (p : ℕ) (_ : p∈S) : (0:ℝ) < 1+1/(p:ℝ)^2 := by positivity
  have hq (q : ℕ) (h : q∈L) : (0:ℝ) < ((q:ℝ)+1)/((q:ℝ)-1) := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hl q h
    exact div_pos (by linarith) (by linarith)
  have hp' := Rat.cast_le (K:=ℝ).mpr hp
  push_cast at hp'
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hp'
  rw [Real.log_div (mul_pos (mul_pos hb (Finset.prod_pos hq)) (Finset.prod_pos hc)).ne' (Finset.prod_pos hr).ne',
      Real.log_mul (mul_pos hb (Finset.prod_pos hq)).ne' (Finset.prod_pos hc).ne',
      Real.log_mul hb.ne' (Finset.prod_pos hq).ne', Real.log_prod (fun p h => (hq p h).ne'),
      Real.log_prod (fun p h => (hc p h).ne'), Real.log_prod (fun p h => (hr p h).ne')] at hlog
  have hL := Finset.sum_le_sum (s:=L) (g:=fun (q : ℕ) => (leafCost q:ℝ)) (fun q h => by
    have h1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by have := hl q h; omega)
    exact (Real.log_le_sub_one_of_pos (hq q h)).trans_eq (by
      unfold leafCost
      push_cast
      field_simp [show (q:ℝ)-1 ≠ 0 by linarith]
      <;> ring))
  have hS := Finset.sum_le_sum (s:=S) (g:=fun (p : ℕ) => 1/(p:ℝ)^2) (fun p h =>
    (Real.log_le_sub_one_of_pos (hc p h)).trans_eq (by ring))
  have hD := Finset.sum_le_sum (s:=S) (fun p _ => discount_le_log p)
  push_cast
  linarith

theorem charge_contradiction {S L : Finset ℕ} {m : ℕ} {r a : ℚ}
    (hm : 3 ≤ m) (hs : ∀ p∈S, p.Prime ∧ m ≤ p)
    (hl : ∀ q∈L, q.Prime ∧ q%3=1 ∧ 2∣q+1 ∧ part q ≠ 1 ∧
      ∀ t, t.Prime → t ≠ 2 → t ∣ q+1 → t∈S)
    (hp : 2 ≤ base*(∏ q∈L, ((q:ℚ)+1)/((q:ℚ)-1))*(∏ p∈S,(1+1/(p:ℚ)^2))/(∏ p∈S,removal p))
    (hr : 0 < r) (hx : cmin m * r ≤ 1)
    (ha : gamma m*(expPoly (cmin m*r)-1-r)/r ≤ a)
    (hR : (∑ p∈S, 1/(p:ℚ)) ≤ r)
    (hC : (∑ p∈S,(risingWeight p+1/(p:ℚ)^2-discount p+a/p)) ≤ 397/1000) : False := by
  have hpart := nonmersenne_mass (by omega : 2 ≤ m) hs hl
  have he := euler_charge_bound hm (fun p h => (hs p h).2) hr hx ha hR
  rw [Finset.mul_sum] at he
  simp only [← div_eq_mul_one_div] at he
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hC
  have hsuf : (∑ q∈L,leafCost q)+(∑ p∈S,1/(p:ℚ)^2)-(∑ p∈S,discount p) ≤ 397/1000 := by linarith
  have hlog := log_pressure (fun p h => (hs p h).1.two_le) (fun q h => (hl q h).1.two_le) hp
  have hsuf' := Rat.cast_le (K:=ℝ).mpr hsuf
  have hsuf'' : Real.log 2 ≤ Real.log (base:ℝ)+(397/1000:ℝ) := by norm_num only [Rat.cast_div,Rat.cast_ofNat] at hsuf';linarith
  have hbad := Real.exp_le_exp.mpr hsuf''
  rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log (by norm_num [base] : (0:ℝ)<base)] at hbad
  have hpoly := exp_poly (by norm_num : (0:ℚ) ≤ 397/1000) (by norm_num)
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hpoly
  have hfinal := hbad.trans (mul_le_mul_of_nonneg_left hpoly (by norm_num [base] : 0 ≤ (base:ℝ)))
  norm_num [base,expPoly] at hfinal

theorem large_charge {S : Finset ℕ} (hmin : ∀ p∈S, 20000 ≤ p)
    (hR : (∑ p∈S, 1/(p:ℚ)) ≤ 2/5) (hW : (∑ p∈S,risingWeight p) ≤ 53/200) :
    (∑ p∈S,(risingWeight p+1/(p:ℚ)^2-discount p+(31/100:ℚ)/p)) ≤ 397/1000 := by
  have hsq := Finset.sum_le_sum (s:=S)
    (f:=fun (p : ℕ) => 1/(p:ℚ)^2) (g:=fun (p : ℕ) => (1/20000:ℚ)*(1/p)) (fun p h => by
      have hP : (20000:ℚ) ≤ p := by exact_mod_cast hmin p h
      rw [← div_eq_mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  have hdisc : 0 ≤ ∑ p∈S,discount p := Finset.sum_nonneg (fun p _ => by
    have h := removal_ge_one p
    unfold discount
    exact div_nonneg (by linarith) (by linarith))
  rw [← Finset.mul_sum] at hsq
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [div_eq_mul_one_div (31/100:ℚ), ← Finset.mul_sum]
  linarith

theorem large_slope :
    gamma 20000*(expPoly (cmin 20000*(2/5))-1-2/5)/(2/5) ≤ 31/100 := by
  norm_num [gamma,cmin,expPoly]

end DenseNoThree


/-! Graham's path weights, with the restrictions at 7 and 13 used in earlier
Erdos1052 reductions. The membership tests give simultaneous removals at
7, 13, 31, 61 and 127. The generic envelope is the B_anti estimate in the cited reduction. -/
namespace DenseNoThree


def pathB (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def pathWeight (S : Finset ℕ) (p : ℕ) : ℚ :=
  if p = 3 ∨ p ∈ S then 1
  else if p = 7 then
    if 13 ∈ S then (8/7)*(56/54) else (8/7)*(14/13)*(104/102)
  else if p = 13 then (14/13)*(104/102)
  else if p = 31 then
    if 61 ∈ S then (32/31)*(248/246) else (32/31)*(62/61)*(488/486)
  else if p = 61 then (62/61)*(488/486)
  else if p = 127 then (128/127)*(1016/1014)
  else pathB p

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem pathWeight_bounds {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (h3 : p % 3 = 1) (hs : p ∉ S) :
    1 + 1/(p : ℚ) ≤ pathWeight S p ∧ pathWeight S p ≤ pathB p := by
  have hn : p ≠ 3 := by omega
  simp only [pathWeight, hn, hs, or_self, if_false]
  split_ifs <;> subst_vars <;>
    first | exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B hp.two_le, le_rfl⟩ | norm_num [pathB]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
private theorem successor {c p : ℕ} (hc : c % 6 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (h3 : p % 3 = 1) (hd : c ∣ p+1) :
    p + 1 = 2*c ∨ 8*c ≤ p+1 := by
  obtain ⟨u,hu⟩ := hd
  have he := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hmod := congrArg (· % 6) hu
  rw [Nat.mul_mod, hc, one_mul, Nat.mod_mod] at hmod
  have hu' : u = 2 ∨ 8 ≤ u := by omega
  rcases hu' with rfl | h
  · exact Or.inl (hu.trans (Nat.mul_comm ..))
  · apply Or.inr
    rw [hu, Nat.mul_comm c u]
    exact Nat.mul_le_mul_right c h

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem pathWeight_step {p c : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p % 3 = 1) (hps : p ∉ S)
    (hc3 : c % 3 = 1) (hcs : c ∉ S) (hd : c ∣ p+1)
    (hne : pathWeight S c ≠ pathB c) :
    (1 + 1/(c : ℚ))*pathWeight S p ≤ pathWeight S c := by
  have hpB := (pathWeight_bounds hp hp3 hps).2
  have bound (t : ℕ) (ht : 2 ≤ t) (h : t ≤ p) : pathWeight S p ≤ pathB t :=
    hpB.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_anti ht h)
  have hc : c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
    by_contra! h
    rcases h with ⟨a,b,e,f,g⟩
    exact hne (by simp [pathWeight, show c ≠ 3 by omega, hcs,a,b,e,f,g])
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · rcases successor (by decide) hp hp2 hp3 hd with e | e
    · have eq : p = 13 := by omega
      subst p
      norm_num [pathWeight,hcs,hps]
    · have h := bound 55 (by decide) (by omega)
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 + 1 / (7:ℚ)))).trans
      by_cases h' : 13 ∈ S <;> norm_num [pathWeight,hcs,h',pathB]
  · rcases successor (by decide) hp hp2 hp3 hd with e | e
    · have eq : p = 25 := by omega
      exact ((by decide : ¬Nat.Prime 25) (eq ▸ hp)).elim
    · have h := bound 103 (by decide) (by omega)
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 + 1 / (13:ℚ)))).trans
      norm_num [pathWeight,hcs,pathB]
  · rcases successor (by decide) hp hp2 hp3 hd with e | e
    · have eq : p = 61 := by omega
      subst p
      norm_num [pathWeight,hcs,hps]
    · have h := bound 247 (by decide) (by omega)
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 + 1 / (31:ℚ)))).trans
      by_cases h' : 61 ∈ S <;> norm_num [pathWeight,hcs,h',pathB]
  · rcases successor (by decide) hp hp2 hp3 hd with e | e
    · have eq : p = 121 := by omega
      exact ((by decide : ¬Nat.Prime 121) (eq ▸ hp)).elim
    · have h := bound 487 (by decide) (by omega)
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 + 1 / (61:ℚ)))).trans
      norm_num [pathWeight,hcs,pathB]
  · rcases successor (by decide) hp hp2 hp3 hd with e | e
    · have eq : p = 253 := by omega
      exact ((by decide : ¬Nat.Prime 253) (eq ▸ hp)).elim
    · have h := bound 1015 (by decide) (by omega)
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (1 + 1 / (127:ℚ)))).trans
      norm_num [pathWeight,hcs,pathB]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
private theorem removal_product (S : Finset ℕ) :
    (∏ p ∈ S, removal p) =
    (if 7 ∈ S then removal 7 else 1)*(if 13 ∈ S then removal 13 else 1)*
    (if 31 ∈ S then removal 31 else 1)*(if 61 ∈ S then removal 61 else 1)*
    (if 127 ∈ S then removal 127 else 1) := by
  have eq (p : ℕ) : removal p =
      (if p=7 then removal 7 else 1)*(if p=13 then removal 13 else 1)*
      (if p=31 then removal 31 else 1)*(if p=61 then removal 61 else 1)*
      (if p=127 then removal 127 else 1) := by
    by_cases a : p=7 <;> by_cases b : p=13 <;> by_cases c : p=31 <;>
      by_cases d : p=61 <;> by_cases e : p=127 <;> simp [removal,a,b,c,d,e]
  conv_lhs => arg 2; ext p; rw [eq p]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq']

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem path_mersenne_constants (S : Finset ℕ) :
    1025/1024 * ((pathWeight S 3 * pathWeight S 7 * pathWeight S 31 * pathWeight S 127)*
      (2048/2047)) * (∏ p ∈ S, removal p) ≤ base := by
  rw [removal_product]
  by_cases h7 : 7 ∈ S <;> by_cases h13 : 13 ∈ S <;> by_cases h31 : 31 ∈ S <;>
    by_cases h61 : 61 ∈ S <;> by_cases h127 : 127 ∈ S <;>
    norm_num [pathWeight,base,removal,h7,h13,h31,h61,h127]

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1200000 in
theorem path_small (S : Finset ℕ) :
    1 ≤ pathWeight S 3 ∧ 1 ≤ pathWeight S 7 ∧ 1 ≤ pathWeight S 31 ∧ 1 ≤ pathWeight S 127 := by
  refine ⟨by simp [pathWeight], ?_, ?_, ?_⟩ <;>
    norm_num [pathWeight] <;> split_ifs <;> norm_num

end DenseNoThree



/-! The kernel balance and path estimate are from the cited
formalization of Graham's argument. The square-repeated factor estimate
is the one used in SixteenKernel.certificate_upper. Here the exact
non-Mersenne roots are retained and their complementary path weights
are discounted simultaneously. -/

namespace DenseNoThree
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance master_gen)

theorem path_bound_dense {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 10 ≤ padicValNat 2 n) :
    ∃ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q%3=1 ∧ 2 ∣ q+1 ∧
      (q+1)/2^(q+1).factorization 2 ≠ 1 ∧
      ∀ r, r.Prime → r≠2 → r ∣ q+1 → r∈S) ∧
      (2:ℚ) ≤ base * (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) *
        (∏ p ∈ S, (1+1/(p:ℚ)^2)) / (∏ p ∈ S, removal p) := by
  classical
  have h0 := hn.2.ne'
  have hfac (z : ℕ) (hz : z ∈ S) : 2 ≤ n.factorization z :=
    (((hS z).1 hz).1.pow_dvd_iff_le_factorization h0).mp ((hS z).1 hz).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    obtain ⟨hp',_⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'), Finset.ne_of_mem_erase hp'⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrs
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hh := hrp.factorization_pos_of_dvd h0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hrs ((hS r).2 ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization h0).mpr (by omega)⟩)
  have heq : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext r
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro hr
      obtain ⟨pp, hn2, hd⟩ := (hS r).1 hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,Nat.mem_primeFactors.mpr
        ⟨pp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd, h0⟩⟩,hr⟩
  have E := kernel_balance hn (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn) hsimp
  rw [heq, Nat.factorization_def n Nat.prime_two] at E
  let K := ∏ z ∈ S, z^n.factorization z
  let K' := ∏ z ∈ S, (1+z^n.factorization z)
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := by
    intro c hcp hd
    obtain ⟨z,hz,hdz⟩ := (Prime.dvd_finsetProd_iff hcp.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hcp ((hS z).1 hz).1).mp (hcp.dvd_of_dvd_pow hdz)]
  have hk : 0 < K := Finset.prod_pos fun z hz => pow_pos ((hS z).1 hz).1.pos _
  have hratio : (K' : ℚ)/K ≤ ∏ z ∈ S, (1+1/(z : ℚ)^2) := by
    dsimp only [K,K']
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (by intros; positivity)
    intro z hz
    have hq : (2:ℚ) ≤ z := by exact_mod_cast ((hS z).1 hz).1.two_le
    have hh := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ z) (hfac z hz)
    have hpos : (0 : ℚ) < (z : ℚ) ^ n.factorization z := by positivity
    have hrew : (1+(z : ℚ)^n.factorization z)/(z : ℚ)^n.factorization z =
        1+1/(z : ℚ)^n.factorization z := by field_simp; ring
    rw [hrew]
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℚ) < (z : ℚ)^2) hh]
  have simpleMod {p : ℕ} (h : p ∈ P) : p%3=1 := by
    obtain ⟨hee,hs⟩ := Finset.mem_filter.mp h
    have hf := Finset.mem_of_mem_erase hee
    have hne := Finset.ne_of_mem_erase hee
    have hp0 : ¬ 3 ∣ p := fun hd => h3 (hd.trans (Nat.dvd_of_mem_primeFactors hf))
    have hnprod := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod h0] at hnprod
    have hd : 1+p^n.factorization p ∣ 2*n := by
      rw [←hnprod]
      exact Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hf
    rw [hsimp p hf hne hs, pow_one] at hd
    have hb : ¬ 3 ∣ 1+p := by
      intro hbad
      exact h3 ((Nat.prime_three.dvd_mul.mp (hbad.trans hd)).resolve_left (by decide))
    omega
  have nonrep {p : ℕ} (h : p ∈ P) : p ∉ S := (Finset.mem_filter.mp h).2
  let β := pathWeight S
  have hb (p : ℕ) (h : p∈P) := pathWeight_bounds (hp p h).1 (simpleMod h) (nonrep h)
  obtain ⟨L,hLP,hL,hin⟩ := master_gen hp hK hk E β hb (fun p h c hc hd _ he =>
    pathWeight_step (hp p h).1 (hp p h).2 (simpleMod h) (nonrep h) (simpleMod hc) (nonrep hc) hd he)
  let H := L.filter fun q => (q+1)/2^(q+1).factorization 2 ≠ 1
  let M := L.filter fun q => ¬ (q+1)/2^(q+1).factorization 2 ≠ 1
  have hpos {q : ℕ} (hq : q∈L) : 0 < β q := by
    have h := (hb q (hLP hq)).1
    dsimp [β]
    linarith [show (0:ℚ) ≤ 1/(q:ℚ) by positivity]
  have wh := Finset.prod_le_prod (s:=H) (g:=pathB) (fun q hq => (hpos (Finset.mem_filter.mp hq).1).le)
    (fun q hq => (hb q (hLP (Finset.mem_filter.mp hq).1)).2)
  let pm : ℚ := (β 3 * β 7 * β 31 * β 127) * (2048/2047)
  have wm : (∏ q ∈ M, β q) ≤ pm := by
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.mersenne_bound
    · exact fun q hq => (hp q (hLP (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      have h1 := not_not.mp (Finset.mem_filter.mp hq).2
      have hm := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
      rw [h1,mul_one] at hm
      exact ⟨_,hm.symm⟩
    · exact fun q hq => ⟨hpos (Finset.mem_filter.mp hq).1,(hb q (hLP (Finset.mem_filter.mp hq).1)).2⟩
    · exact path_small S
  have Hpos : 0 ≤ ∏ q ∈ H, pathB q := by
    apply Finset.prod_nonneg
    intro q hq
    exact (hpos (Finset.mem_filter.mp hq).1).le.trans (hb q (hLP (Finset.mem_filter.mp hq).1)).2
  have prod := mul_le_mul wh wm (Finset.prod_nonneg fun q hq => (hpos (Finset.mem_filter.mp hq).1).le) Hpos
  change (∏ q ∈ L.filter _, β q)*(∏ q ∈ L.filter _, β q) ≤ _ at prod
  rw [Finset.prod_filter_mul_prod_filter_not] at prod
  have hbin : 1 + 1/(2:ℚ)^padicValNat 2 n ≤ 1025/1024 := by
    have h := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^10)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
    norm_num at h ⊢
    linarith
  have hh : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hpos hq).le
  have hx : 0 ≤ ∏ p ∈ S, (1+1/(p:ℚ)^2) := Finset.prod_nonneg fun _ _ => by positivity
  have hrem : 0 < ∏ p ∈ S, removal p := Finset.prod_pos fun p _ => by
    unfold removal; split_ifs <;> norm_num
  refine ⟨H, ?_, ?_⟩
  · intro q hq
    obtain ⟨hl,hpart⟩ := Finset.mem_filter.mp hq
    have hpq := hp q (hLP hl)
    have ho := hpq.1.odd_of_ne_two hpq.2
    exact ⟨hpq.1,simpleMod (hLP hl),by obtain ⟨t,ht⟩ := ho; omega,hpart,hL q hl⟩
  · apply (le_div_iff₀ hrem).mpr
    have hcoeff := mul_le_mul hbin hratio (by positivity : (0:ℚ) ≤ (K':ℚ)/K) (by norm_num)
    have hu := hin.trans (mul_le_mul hcoeff prod hh (mul_nonneg (by norm_num) hx))
    have hv := mul_le_mul_of_nonneg_right hu hrem.le
    have hc : (1025/1024 :ℚ) * pm * (∏ p∈S,removal p) ≤ base := path_mersenne_constants S
    calc
      _ ≤ _ := hv
      _ = (1025/1024 * pm * (∏ p∈S,removal p)) * (∏ q ∈ H,pathB q) *
          (∏ p ∈ S, (1+1/(p:ℚ)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc Hpos) hx

end DenseNoThree




namespace DenseNoThree

open Finset

/- Charge every selected prime a base threshold and pay just the positive
    excess over it from the full finite list of possible exceptions. -/
set_option maxHeartbeats 2000000 in
theorem mass_threshold (S P : Finset ℕ) (f : ℕ → ℚ) (t : ℚ)
    (outside : ∀ p ∈ S, p ∉ P → f p ≤ t) :
    ∑ p ∈ S, f p ≤ S.card * t + ∑ p ∈ P, max (f p - t) 0 := by
  classical
  calc
    _ ≤ ∑ p ∈ S, (t + if p ∈ P then max (f p - t) 0 else 0) := by
      apply sum_le_sum
      intro p hp
      split_ifs with h
      · linarith [le_max_left (f p-t) 0]
      · simpa using outside p hp h
    _ = S.card * t + ∑ p ∈ S ∩ P, max (f p - t) 0 := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter]
      congr 2

    _ ≤ _ := by
      apply add_le_add_right
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro p _ _
      exact le_max_right _ _

set_option maxHeartbeats 2000000 in
theorem discount_nonneg (p : ℕ) : 0 ≤ discount p := by
  unfold discount removal
  split_ifs <;> norm_num

set_option maxHeartbeats 2000000 in
theorem rising_raw (p : ℕ) (hp : 3 ≤ p) : risingWeight p ≤ 2/((p:ℚ)-1) := by
  have h : (3:ℚ) ≤ p := by exact_mod_cast hp
  unfold risingWeight
  have major : (∑ u ∈ Icc 1 8, if (2^u*p-1).Prime ∧ (2^u*p-1)%3=1 then
        2/(2^u*(p:ℚ)-2) else 0) ≤ ∑ u ∈ Icc 1 8, 2/(2^u*((p:ℚ)-1)) := by
    apply sum_le_sum
    intro u hu
    have hpow : (2:ℚ) ≤ 2^u := by
      have ht : (2:ℚ)^1 ≤ 2^u := pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hu).1
      simpa using ht
    have hpos : 0 < (2:ℚ)^u*((p:ℚ)-1) := mul_pos (pow_pos (by norm_num) _) (by linarith)
    split_ifs
    · apply div_le_div_of_nonneg_left (by norm_num) hpos
      nlinarith
    · positivity
  have fac : (∑ u ∈ Icc 1 8, 2/(2^u*((p:ℚ)-1))) =
      (255/128)/((p:ℚ)-1) := by
    simp_rw [← div_div]
    rw [← sum_div]
    congr 1
    decide +kernel
  rw [fac] at major
  have tail : 2/(256*(p:ℚ)-1) ≤ (1/128)/((p:ℚ)-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith [show (255/128:ℚ)/((p:ℚ)-1)+(1/128)/((p:ℚ)-1) = 2/((p:ℚ)-1) by ring]


def finiteCharge (a : ℚ) (p : ℕ) : ℚ :=
  risingWeight p + 1/(p:ℚ)^2 - discount p + a/p

set_option maxHeartbeats 2000000 in
theorem charge_raw {p m : ℕ} (hp : 3 ≤ m) (hm : m ≤ p) {a : ℚ} (ha : 0 ≤ a) :
    finiteCharge a p ≤ (2 + a + 1/(m:ℚ))/((p:ℚ)-1) := by
  have hmp : (m:ℚ) ≤ p := by exact_mod_cast hm
  have hm3 : (3:ℚ) ≤ m := by exact_mod_cast hp
  have hp1 : 0 < (p:ℚ)-1 := by linarith
  have hp0 : 0 < (p:ℚ) := by linarith
  have hm0 : 0 < (m:ℚ) := by linarith
  have hfrac : 1/(p:ℚ)^2 ≤ (1/(m:ℚ))/((p:ℚ)-1) := by
    rw [div_div, one_div_le_one_div (sq_pos_of_pos hp0) (mul_pos hm0 hp1)]
    nlinarith [mul_le_mul_of_nonneg_right hmp hp1.le]
  have hmul : a/(p:ℚ) ≤ a/((p:ℚ)-1) :=
    div_le_div_of_nonneg_left ha hp1 (by linarith)
  unfold finiteCharge
  rw [add_div,add_div]
  linarith [rising_raw p (hp.trans hm), discount_nonneg p]

def trialDivisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
  61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]

def trialPass (p : ℕ) : Bool := trialDivisors.all fun d => decide (p = d ∨ p % d ≠ 0)

set_option maxHeartbeats 2000000 in
theorem prime_pass {p : ℕ} (hp : p.Prime) : trialPass p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_contra! bad
  have db : d = 1 ∨ d = p := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad.2)
  have two : ∀ j∈trialDivisors, 2 ≤ j := by decide +kernel
  have := two d hd
  omega

def fastCharge (a : ℚ) (p : ℕ) : ℚ :=
  (∑ u ∈ Icc 1 8, if trialPass (2^u*p-1) ∧ (2^u*p-1)%3=1 then
    2/(2^u*(p:ℚ)-2) else 0) + 2/(256*(p:ℚ)-1) + 1/(p:ℚ)^2 - discount p + a/p

set_option maxHeartbeats 2000000 in
theorem charge_le_fast (a : ℚ) (p : ℕ) (hp : 3≤p) : finiteCharge a p ≤ fastCharge a p := by
  unfold finiteCharge fastCharge risingWeight
  have hq : (3:ℚ) ≤ p := by exact_mod_cast hp
  gcongr with u hu
  split_ifs with ht ht'
  · exact le_rfl
  · exact False.elim (ht' ⟨prime_pass ht.1,ht.2⟩)
  · have hr : (1:ℚ) ≤ 2^u := one_le_pow₀ (by norm_num)
    have hpos : 0 < (2:ℚ)^u*p-2 := by nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (p:ℚ) by linarith)]
    positivity
  · exact le_rfl

structure SmallBin where
  lo : ℕ
  hi : ℕ
  m : ℕ
  nr : ℕ
  n : ℕ
  r : ℚ
  a : ℚ
  tr : ℚ
  t : ℚ
  deriving DecidableEq

def primeInterval (m n : ℕ) : Finset ℕ := (Ico m n).filter (fun p => trialPass p = true)

def SmallBin.Valid (d : SmallBin) : Prop :=
  3 ≤ d.m ∧ d.m ≤ d.n ∧ 0 < d.nr ∧ 0 < d.r ∧ 0 ≤ d.a ∧ 0 ≤ d.t ∧ 0 ≤ d.tr ∧
  (primeInterval (d.lo+3) d.m).card = 0 ∧
  1/(d.nr:ℚ) ≤ d.tr ∧ (2+d.a+1/(d.m:ℚ))/((d.n:ℚ)-1) ≤ d.t ∧
  cmin d.m*d.r ≤ 1 ∧ gamma d.m * (expPoly (cmin d.m*d.r)-1-d.r) / d.r ≤ d.a ∧
  d.hi*d.tr + ∑ p ∈ primeInterval d.m d.nr, max (1/(p:ℚ)-d.tr) 0 ≤ d.r ∧
  d.hi*d.t + ∑ p ∈ primeInterval d.m d.n, max (fastCharge d.a p-d.t) 0 ≤ 397/1000

set_option maxHeartbeats 2000000 in
instance (d : SmallBin) : Decidable d.Valid := by unfold SmallBin.Valid; infer_instance

def FiniteConclusion (S : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (r a : ℚ), 3 ≤ m ∧ (∀ p∈S,m≤p) ∧ 0<r ∧ 0≤a ∧
  cmin m*r ≤ 1 ∧ gamma m*(expPoly (cmin m*r)-1-r)/r ≤ a ∧
  (∑ p ∈ S, 1/(p:ℚ)) ≤ r ∧ (∑ p ∈ S, finiteCharge a p) ≤ 397/1000

set_option maxHeartbeats 2000000 in
theorem SmallBin.sound (d : SmallBin) (valid : d.Valid) (S : Finset ℕ)
    (lo : d.lo ≤ S.card) (hi : S.card ≤ d.hi) (prime : ∀ p∈S,p.Prime)
    (hmin : ∀ p∈S,S.card+3≤p) : FiniteConclusion S := by
  obtain ⟨hm,hmn,hnr,hr,ha,ht,htr,skip,rtail,tail,poly,coeff,recip,charge⟩ := valid
  have minimum (p : ℕ) (hp : p∈S) : d.m ≤ p := by
    by_contra! smaller
    have H : p∈primeInterval (d.lo+3) d.m :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by have := hmin p hp; omega,smaller⟩,prime_pass (prime p hp)⟩
    rw [card_eq_zero.mp skip] at H
    simpa using H
  refine ⟨d.m,d.r,d.a,hm,minimum,hr,ha,poly,coeff,?_,?_⟩
  · calc
      _ ≤ _ := mass_threshold S (primeInterval d.m d.nr) _ d.tr (by
        intro p hp hno
        have hh : d.nr ≤ p := by
          by_contra! h
          exact hno (mem_filter.mpr ⟨mem_Ico.mpr ⟨minimum p hp,h⟩,prime_pass (prime p hp)⟩)
        apply le_trans _ rtail
        apply one_div_le_one_div_of_le (by exact_mod_cast hnr)
        exact_mod_cast hh)
      _ ≤ d.hi*d.tr + ∑ p ∈ primeInterval d.m d.nr, max (1/(p:ℚ)-d.tr) 0 :=
        add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) htr) _
      _ ≤ _ := recip
  · calc
      _ ≤ _ := mass_threshold S (primeInterval d.m d.n) _ d.t (by
        intro p hp hno
        have hh : d.n ≤ p := by
          by_contra! h
          exact hno (mem_filter.mpr ⟨mem_Ico.mpr ⟨minimum p hp,h⟩,prime_pass (prime p hp)⟩)
        apply (charge_raw hm (minimum p hp) ha).trans
        apply le_trans _ tail
        have mn : (3:ℚ) ≤ d.n := by exact_mod_cast (hm.trans hmn)
        apply div_le_div_of_nonneg_left (by positivity) (by linarith)
        exact sub_le_sub_right (by exact_mod_cast hh) _)
      _ ≤ d.hi*d.t + ∑ p ∈ primeInterval d.m d.n, max (finiteCharge d.a p-d.t) 0 :=
        add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ht) _
      _ ≤ d.hi*d.t + ∑ p ∈ primeInterval d.m d.n, max (fastCharge d.a p-d.t) 0 := by
        apply add_le_add_right
        apply sum_le_sum
        intro p hp
        exact max_le_max_right 0 (sub_le_sub_right (charge_le_fast d.a p (hm.trans (mem_Ico.mp (mem_filter.mp hp).1).1)) d.t)
      _ ≤ _ := charge

end DenseNoThree

namespace DenseNoThree

def bin3 : SmallBin := ⟨3,3,7,14,33,(3107/10000),(49/125),(1/13),(8371/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid3 : bin3.Valid := by decide +kernel

def bin4 : SmallBin := ⟨4,4,7,18,40,(231/625),(1131/2500),(1/17),(7009/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid4 : bin4.Valid := by decide +kernel

def bin5 : SmallBin := ⟨5,5,11,24,105,(807/2500),(42/125),(1/23),(2367/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid5 : bin5.Valid := by decide +kernel

def bin6 : SmallBin := ⟨6,6,11,30,114,(3573/10000),(1843/5000),(1/29),(2213/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid6 : bin6.Valid := by decide +kernel

def bin7 : SmallBin := ⟨7,7,11,32,118,(487/1250),(1999/5000),(1/31),(269/12500)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid7 : bin7.Valid := by decide +kernel

def bin8 : SmallBin := ⟨8,8,11,38,125,(2083/5000),(853/2000),(1/37),(41/2000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid8 : bin8.Valid := by decide +kernel

def bin9 : SmallBin := ⟨9,9,13,44,172,(3733/10000),(733/2000),(1/43),(1439/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid9 : bin9.Valid := by decide +kernel

def bin10 : SmallBin := ⟨10,10,13,48,194,(1973/5000),(3869/10000),(1/47),(257/20000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid10 : bin10.Valid := by decide +kernel

def bin11 : SmallBin := ⟨11,11,17,60,204,(707/2000),(3269/10000),(1/59),(237/20000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid11 : bin11.Valid := by decide +kernel

def bin12 : SmallBin := ⟨12,12,17,62,230,(3699/10000),(171/500),(1/61),(1057/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid12 : bin12.Valid := by decide +kernel

def bin13 : SmallBin := ⟨13,13,17,68,233,(481/1250),(1779/5000),(1/67),(131/12500)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid13 : bin13.Valid := by decide +kernel

def bin14 : SmallBin := ⟨14,14,17,72,254,(3989/10000),(369/1000),(1/71),(967/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid14 : bin14.Valid := by decide +kernel

def bin15 : SmallBin := ⟨15,15,19,80,300,(229/625),(3317/10000),(1/79),(801/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid15 : bin15.Valid := by decide +kernel

def bin16 : SmallBin := ⟨16,16,19,84,333,(757/2000),(857/2500),(1/83),(181/25000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid16 : bin16.Valid := by decide +kernel

def bin17 : SmallBin := ⟨17,17,23,98,376,(1737/5000),(1523/5000),(1/97),(157/25000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid17 : bin17.Valid := by decide +kernel

def bin18 : SmallBin := ⟨18,18,23,102,376,(3573/10000),(627/2000),(1/101),(631/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid18 : bin18.Valid := by decide +kernel

def bin19 : SmallBin := ⟨19,19,23,104,388,(367/1000),(1611/5000),(1/103),(613/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid19 : bin19.Valid := by decide +kernel

def bin20 : SmallBin := ⟨20,20,23,108,386,(3763/10000),(1653/5000),(1/107),(619/100000)⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem valid20 : bin20.Valid := by decide +kernel


set_option maxRecDepth 250000 in
set_option maxHeartbeats 8000000 in
theorem finite_small (S : Finset ℕ) (lo : 3 ≤ S.card) (hi : S.card ≤ 20)
    (prime : ∀ p∈S,p.Prime) (hmin : ∀ p∈S,S.card+3≤p) : FiniteConclusion S := by
  generalize hk : S.card = k at lo hi
  interval_cases k
  · exact (SmallBin.sound bin3 valid3 S (by change 3 ≤ S.card; omega) (by change S.card ≤ 3; omega) prime hmin)
  · exact (SmallBin.sound bin4 valid4 S (by change 4 ≤ S.card; omega) (by change S.card ≤ 4; omega) prime hmin)
  · exact (SmallBin.sound bin5 valid5 S (by change 5 ≤ S.card; omega) (by change S.card ≤ 5; omega) prime hmin)
  · exact (SmallBin.sound bin6 valid6 S (by change 6 ≤ S.card; omega) (by change S.card ≤ 6; omega) prime hmin)
  · exact (SmallBin.sound bin7 valid7 S (by change 7 ≤ S.card; omega) (by change S.card ≤ 7; omega) prime hmin)
  · exact (SmallBin.sound bin8 valid8 S (by change 8 ≤ S.card; omega) (by change S.card ≤ 8; omega) prime hmin)
  · exact (SmallBin.sound bin9 valid9 S (by change 9 ≤ S.card; omega) (by change S.card ≤ 9; omega) prime hmin)
  · exact (SmallBin.sound bin10 valid10 S (by change 10 ≤ S.card; omega) (by change S.card ≤ 10; omega) prime hmin)
  · exact (SmallBin.sound bin11 valid11 S (by change 11 ≤ S.card; omega) (by change S.card ≤ 11; omega) prime hmin)
  · exact (SmallBin.sound bin12 valid12 S (by change 12 ≤ S.card; omega) (by change S.card ≤ 12; omega) prime hmin)
  · exact (SmallBin.sound bin13 valid13 S (by change 13 ≤ S.card; omega) (by change S.card ≤ 13; omega) prime hmin)
  · exact (SmallBin.sound bin14 valid14 S (by change 14 ≤ S.card; omega) (by change S.card ≤ 14; omega) prime hmin)
  · exact (SmallBin.sound bin15 valid15 S (by change 15 ≤ S.card; omega) (by change S.card ≤ 15; omega) prime hmin)
  · exact (SmallBin.sound bin16 valid16 S (by change 16 ≤ S.card; omega) (by change S.card ≤ 16; omega) prime hmin)
  · exact (SmallBin.sound bin17 valid17 S (by change 17 ≤ S.card; omega) (by change S.card ≤ 17; omega) prime hmin)
  · exact (SmallBin.sound bin18 valid18 S (by change 18 ≤ S.card; omega) (by change S.card ≤ 18; omega) prime hmin)
  · exact (SmallBin.sound bin19 valid19 S (by change 19 ≤ S.card; omega) (by change S.card ≤ 19; omega) prime hmin)
  · exact (SmallBin.sound bin20 valid20 S (by change 20 ≤ S.card; omega) (by change S.card ≤ 20; omega) prime hmin)

end DenseNoThree


namespace DenseNoThree
open Finset

def wheelUnits := (range 2310).filter (fun h => h.Coprime 2310)
def wheelTest (h u : ℕ) : Prop :=
  let z := (2^u*h+2309)%2310
  z.Coprime 2310 ∧ z%3=1
set_option maxHeartbeats 2400000 in
instance (h u : ℕ) : Decidable (wheelTest h u) := by unfold wheelTest;infer_instance

def wheelCoef (h : ℕ) : ℕ :=
  1 + ∑ u ∈ Icc 1 8, if wheelTest h u then 256/2^u else 0

set_option maxHeartbeats 2400000 in
theorem wheel_prime {p : ℕ} (hp : p.Prime) (h : 11<p) : p.Coprime 2310 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 2310=2*3*5*7*11 by decide, hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul]
  intro hbad
  rcases hbad with (((hh | hh) | hh) | hh) | hh <;>
    have := Nat.le_of_dvd (by decide) hh <;> omega

set_option maxHeartbeats 2400000 in
theorem wheel_mod_coprime (p : ℕ) (hc : p.Coprime 2310) : (p%2310).Coprime 2310 := by
  simpa only [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm 2310 p] using hc

set_option maxHeartbeats 2400000 in
theorem wheel_rising (p : ℕ) (hp : 12≤p) :
    risingWeight p ≤ (wheelCoef (p%2310):ℚ)/(128*((p:ℚ)-1)) := by
  have hpq : (12:ℚ) ≤ p := by exact_mod_cast hp
  have hn : 0 < (p:ℚ)-1 := by linarith
  let G (u:ℕ) : ℕ := if wheelTest (p%2310) u then 256/2^u else 0
  have pt (u : ℕ) (hu : u∈Icc 1 8) :
      (if (2^u*p-1).Prime ∧ (2^u*p-1)%3=1 then 2/(2^u*(p:ℚ)-2) else 0)
          ≤ (G u:ℚ)/(128*((p:ℚ)-1)) := by
    split_ifs with H
    · obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
      have hg : wheelTest (p%2310) u := by
        unfold wheelTest
        have mod_eq : (2^u*(p%2310)+2309)%2310=(2^u*p-1)%2310 := by
          interval_cases u <;> norm_num [Nat.pow_succ] <;> omega
        rw [mod_eq]
        have big : 11<2^u*p-1 := by
          have h1 : 2≤2^u := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hu₁
          have hh := Nat.mul_le_mul_right p h1
          omega
        refine ⟨wheel_mod_coprime _ (wheel_prime H.1 big),?_⟩
        omega
      simp only [G,if_pos hg]
      have fraction : (2:ℚ) / (2^u*((p:ℚ)-1)) = (↑(256/2^u : ℕ):ℚ)/(128*((p:ℚ)-1)) := by
        interval_cases u <;> norm_num <;> field_simp <;> ring
      rw [← fraction]
      apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos (by norm_num) _) hn)
      have hw : (2:ℚ) ≤ 2^u := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu₁
      nlinarith
    · positivity
  have ss := sum_le_sum pt
  rw [← sum_div] at ss
  have tail : 2/(256*(p:ℚ)-1) ≤ 1/(128*((p:ℚ)-1)) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  unfold risingWeight
  apply (add_le_add ss tail).trans_eq
  rw [← add_div]
  simp [wheelCoef,G,Nat.cast_sum,add_comm]

def cellCount (l u h : ℕ) := (u+2309-h)/2310-(l+2309-h)/2310

/- Each of the selected points in one residue class uses a different quotient. -/
set_option maxHeartbeats 2400000 in
theorem band_sum (S : Finset ℕ) (l u : ℕ) (g : ℕ → ℚ)
    (inside : ∀ p ∈ S, l≤p ∧ p<u ∧ p%2310∈wheelUnits)
    (hg : ∀ h, 0≤g h) :
    ∑ p∈S, g (p%2310) ≤ ∑ h ∈ wheelUnits, (cellCount l u h:ℚ)*g h := by
  rw [← sum_fiberwise_of_maps_to (fun p hp => (inside p hp).2.2)]
  apply sum_le_sum
  intro h hh
  have hh' := mem_range.mp (mem_filter.mp hh).1
  let F := S.filter (fun p => p%2310=h)
  have cnt : F.card ≤ cellCount l u h := by
    rw [cellCount, ← Nat.card_Ico]
    apply card_le_card_of_injOn (fun p => p/2310)
    · intro p hp
      obtain ⟨hs,hr⟩ := mem_filter.mp hp
      obtain ⟨hl,hu,_⟩ := inside p hs
      apply mem_Ico.mpr
      change (l+2309-h)/2310 ≤ p/2310 ∧ p/2310 < (u+2309-h)/2310
      have := Nat.div_add_mod p 2310
      omega
    · intro p hp q hq heq
      have ha := (mem_filter.mp hp).2
      have hb := (mem_filter.mp hq).2
      change p/2310=q/2310 at heq
      omega
  calc
    _ = ∑ _p∈F,g h := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
    _ = (F.card:ℚ)*g h := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (hg h)

end DenseNoThree


namespace DenseNoThree
open Finset

def cellScore (l u : ℕ) (score : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ h∈wheelUnits, cellCount l u h * (score h-t)

def sumGrid (score : ℕ → ℕ → ℕ) (t l : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: rest => cellScore l (l+w) (score l) t + sumGrid score t (l+w) rest

set_option maxHeartbeats 2000000 in
theorem grid_majorant (S : Finset ℕ) (l : ℕ) (widths : List ℕ) (score : ℕ → ℕ → ℕ)
    (t : ℕ) (f : ℕ → ℚ) (hs : ∀ p∈S,l≤p ∧ p%2310∈wheelUnits)
    (he : ∀ p∈S, l+widths.sum≤p → f p≤t)
    (hscore : ∀ p∈S, ∀ j, l≤j → j≤p → f p ≤ score j (p%2310)) :
    ∑ p∈S, f p ≤ S.card*t + (sumGrid score t l widths : ℕ) := by
  let g (p : ℕ) := max (f p - (t:ℚ)) 0
  suffices bound : ∑ p∈S, g p ≤ (sumGrid score t l widths : ℕ) by
    calc
      _ ≤ ∑ p∈S, ((t:ℚ)+g p) := by
        apply sum_le_sum; intro p _
        dsimp [g]; linarith [le_max_left (f p-(t:ℚ)) 0]
      _ = (S.card:ℚ)*t+∑ p∈S,g p := by simp [sum_add_distrib,nsmul_eq_mul]
      _ ≤ _ := add_le_add_right bound _
  induction widths generalizing S l with
  | nil =>
    have ev : ∀ p∈S, g p=0 := by
      intro p hp
      apply max_eq_right
      exact sub_nonpos.mpr (he p hp (by simpa using (hs p hp).1))
    simp [sumGrid,sum_eq_zero ev]
  | cons w rest ih =>
    let A := S.filter (fun p => p<l+w)
    let B := S.filter (fun p => ¬p<l+w)
    have upper : ∑ p∈A, g p ≤ (cellScore l (l+w) (score l) t : ℕ) := by
      calc
        _ ≤ ∑ p∈A, (↑(score l (p%2310)-t):ℚ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hS,_⟩ := mem_filter.mp hp
          have h := hscore p hS l le_rfl (hs p hS).1
          dsimp [g]
          apply max_le _ (Nat.cast_nonneg _)
          have v : score l (p%2310) ≤ (score l (p%2310)-t)+t := by omega
          exact sub_le_iff_le_add.mpr (h.trans (by exact_mod_cast v))
        _ ≤ ∑ h∈wheelUnits, (cellCount l (l+w) h:ℚ)*↑(score l h-t) := by
          apply band_sum
          · intro p hp
            obtain ⟨hS,hA⟩ := mem_filter.mp hp
            exact ⟨(hs p hS).1,hA,(hs p hS).2⟩
          · intro h; positivity
        _ = _ := by simp only [cellScore,Nat.cast_sum,Nat.cast_mul]
    have restBound : ∑ p∈B,g p ≤ (sumGrid score t (l+w) rest : ℕ) := by
      apply ih
      · intro p hp
        obtain ⟨hS,hB⟩ := mem_filter.mp hp
        exact ⟨Nat.le_of_not_gt hB,(hs p hS).2⟩
      · intro p hp z
        apply he p (mem_filter.mp hp).1
        simpa [add_assoc] using z
      · intro p hp j jl jp
        exact hscore p (mem_filter.mp hp).1 j (by omega) jp
    rw [← sum_filter_add_sum_filter_not S (fun p => p<l+w) g]
    exact_mod_cast add_le_add upper restBound

def den : ℕ := 10000000000
def ceilN (a b : ℕ) := a/b+1
def rScore (l _h : ℕ) := ceilN den l
def hScore (a l h : ℕ) :=
  ceilN (den*wheelCoef h) (128*(l-1)) + ceilN den (l*l) + ceilN (den*a) (1000*l)

set_option maxHeartbeats 2000000 in
theorem rat_le_ceil (a b : ℕ) (hb : 0<b) : (a:ℚ)/b ≤ (ceilN a b : ℕ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  have ha := (Nat.lt_mul_div_succ a hb).le
  exact_mod_cast (by simpa only [ceilN,Nat.mul_comm] using ha : a ≤ ceilN a b*b)

set_option maxHeartbeats 2000000 in
theorem recip_score {j p : ℕ} (hj : 0<j) (hjp : j≤p) :
    (den:ℚ) * (1/(p:ℚ)) ≤ (rScore j (p%2310) : ℕ) := by
  calc
    _ = (den:ℚ)/p := by ring
    _ ≤ (den:ℚ)/j := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hj) (by exact_mod_cast hjp)
    _ ≤ _ := rat_le_ceil _ _ hj

set_option maxHeartbeats 2000000 in
theorem charge_score {j p : ℕ} (a : ℕ) (hj : 12≤j) (hjp : j≤p) :
    (den:ℚ)*finiteCharge ((a:ℚ)/1000) p ≤ (hScore a j (p%2310) : ℕ) := by
  have j12 : (12:ℚ)≤j := by exact_mod_cast hj
  have jp : (j:ℚ)≤p := by exact_mod_cast hjp
  have j1 : 0<(j:ℚ)-1 := by linarith
  have j0 : 0<(j:ℚ) := by linarith
  have perp := wheel_rising p (hj.trans hjp)
  have a1 : 0 ≤ (a:ℚ)/1000 := by positivity
  have dj : 0≤(den:ℚ) := Nat.cast_nonneg _
  have b1 : (wheelCoef (p%2310):ℚ) / (128*((p:ℚ)-1))
      ≤ (wheelCoef (p%2310):ℚ) / (128*((j:ℚ)-1)) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity);linarith
  have b2 : 1/(p:ℚ)^2 ≤ 1/(j:ℚ)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg ((p:ℚ)-j),mul_nonneg j0.le (sub_nonneg.mpr jp)]
  have b3 : ((a:ℚ)/1000)/p ≤ ((a:ℚ)/1000)/j :=
    div_le_div_of_nonneg_left a1 j0 jp
  have c1 := rat_le_ceil (den*wheelCoef (p%2310)) (128*(j-1)) (by omega)
  have c2 := rat_le_ceil den (j*j) (Nat.mul_pos (by omega) (by omega))
  have c3 := rat_le_ceil (den*a) (1000*j) (by omega)
  push_cast [Nat.cast_sub (show 1≤j by omega)] at c1 c2 c3
  unfold finiteCharge hScore
  push_cast
  have weight := mul_le_mul_of_nonneg_left (perp.trans b1) dj
  have rep := mul_le_mul_of_nonneg_left b2 dj
  have mix := mul_le_mul_of_nonneg_left b3 dj
  have dis := mul_nonneg dj (discount_nonneg p)
  have e1 : (den:ℚ)*(wheelCoef (p%2310)/(128*((j:ℚ)-1))) =
      (den*↑(wheelCoef (p%2310)))/(128*((j:ℚ)-1)) := by ring
  have e2 : (den:ℚ)*(1/(j:ℚ)^2) = den/((j:ℚ)*j) := by ring
  have e3 : (den:ℚ)*(((a:ℚ)/1000)/j) = (den*a)/(1000*(j:ℚ)) := by ring
  rw [e1] at weight
  rw [e2] at rep
  rw [e3] at mix
  linarith

end DenseNoThree


namespace DenseNoThree
open Finset

structure MedBin where
  lo : ℕ
  hi : ℕ
  widths : List ℕ
  r : ℕ
  a : ℕ
  tr : ℕ
  t : ℕ

def MedBin.m (d : MedBin) := d.lo+3
def MedBin.n (d : MedBin) := d.m+d.widths.sum

def MedBin.Valid (d : MedBin) : Prop :=
  12 ≤ d.m ∧ 0 < d.r ∧
  cmin d.m*(d.r/1000:ℚ) ≤ 1 ∧
  gamma d.m*(expPoly (cmin d.m*(d.r/1000:ℚ))-1-(d.r/1000:ℚ))/(d.r/1000:ℚ) ≤ d.a/1000 ∧
  (den:ℚ)/d.n ≤ d.tr ∧
  (den:ℚ)*((2+d.a/1000+1/(d.m:ℚ))/((d.n:ℚ)-1)) ≤ d.t ∧
  (d.hi*d.tr + sumGrid rScore d.tr d.m d.widths)*1000 ≤ den*d.r ∧
  (d.hi*d.t + sumGrid (hScore d.a) d.t d.m d.widths)*1000 ≤ den*397

set_option maxHeartbeats 2000000 in
instance (d : MedBin) : Decidable d.Valid := by unfold MedBin.Valid; infer_instance

set_option maxHeartbeats 2000000 in
theorem MedBin.sound (d : MedBin) (valid : d.Valid) (S : Finset ℕ)
    (lo : d.lo≤S.card) (hi : S.card≤d.hi)
    (prime : ∀p∈S,p.Prime) (hmin : ∀p∈S,S.card+3≤p) : FiniteConclusion S := by
  obtain ⟨dm,dr,cr,coef,tr,tt,recip,chg⟩ := valid
  have hsmall (p : ℕ) (hp : p∈S) : d.m≤p := by
    unfold MedBin.m; have := hmin p hp; omega
  have domain (p : ℕ) (hp : p∈S) : d.m≤p ∧ p%2310∈wheelUnits := by
    refine ⟨hsmall p hp,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩⟩
    apply wheel_mod_coprime
    apply wheel_prime (prime p hp)
    have := hsmall p hp;omega
  have mn : d.m≤d.n := Nat.le_add_right _ _
  have n12 : (12:ℚ) ≤ d.n := by exact_mod_cast (dm.trans mn)
  have dpos : (0:ℚ)<den := by decide
  have hm3 : 3≤d.m := by omega
  refine ⟨d.m,(d.r/1000:ℚ),(d.a/1000:ℚ),hm3,hsmall,by positivity,by positivity,cr,coef,?_,?_⟩
  · let f (p:ℕ) : ℚ := (den:ℚ)*(1/(p:ℚ))
    have bound := grid_majorant S d.m d.widths rScore d.tr f domain (by
      intro p hp h
      change d.n≤p at h
      change (den:ℚ)*(1/(p:ℚ)) ≤ d.tr
      rw [mul_one_div]
      apply le_trans _ tr
      apply div_le_div_of_nonneg_left dpos.le (by linarith)
      exact_mod_cast h) (by
      intro p hp j hj jp
      exact recip_score (by omega) jp)
    dsimp only [f] at bound
    rw [← mul_sum] at bound
    have cap : (d.hi:ℚ)*d.tr + (sumGrid rScore d.tr d.m d.widths : ℕ) ≤ (den:ℚ)*(d.r/1000) := by
      have hh : ((d.hi:ℚ)*d.tr + ↑(sumGrid rScore d.tr d.m d.widths))*1000 ≤ ↑den*d.r := by exact_mod_cast recip
      linarith
    have hle : (S.card:ℚ)*d.tr ≤ d.hi*d.tr := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (bound.trans ((add_le_add_left hle _).trans cap)) dpos
  · let f (p:ℕ) : ℚ := (den:ℚ)*finiteCharge (d.a/1000) p
    have bound := grid_majorant S d.m d.widths (hScore d.a) d.t f domain (by
      intro p hp h
      change d.n≤p at h
      apply le_trans _ tt
      apply mul_le_mul_of_nonneg_left _ dpos.le
      apply (charge_raw hm3 (hsmall p hp) (by positivity)).trans
      apply div_le_div_of_nonneg_left (by positivity) (by linarith)
      exact sub_le_sub_right (by exact_mod_cast h) _) (by
      intro p hp j hj jp
      exact charge_score _ (dm.trans hj) jp)
    dsimp only [f] at bound
    rw [← mul_sum] at bound
    have cap : (d.hi:ℚ)*d.t + (sumGrid (hScore d.a) d.t d.m d.widths : ℕ) ≤ (den:ℚ)*(397/1000) := by
      have hh : ((d.hi:ℚ)*d.t + ↑(sumGrid (hScore d.a) d.t d.m d.widths))*1000 ≤ ↑den*397 := by exact_mod_cast chg
      linarith
    have hle : (S.card:ℚ)*d.t ≤ d.hi*d.t := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (bound.trans ((add_le_add_left hle _).trans cap)) dpos

end DenseNoThree

namespace DenseNoThree

def medium21 : MedBin := ⟨21,29,[2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 25, 28, 31, 34, 38, 42, 47, 52, 58, 64, 71, 79, 88, 43],422,371,65789474,63494222⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid21 : medium21.Valid := by decide +kernel

def medium30 : MedBin := ⟨30,41,[3, 4, 4, 4, 5, 5, 6, 7, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 21, 23, 26, 29, 32, 36, 40, 44, 49, 54, 60, 67, 74, 83, 92, 102, 113, 126, 48],430,366,46728972,44528167⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid30 : medium30.Valid := by decide +kernel

def medium42 : MedBin := ⟨42,59,[5, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 25, 28, 31, 34, 38, 42, 47, 52, 58, 64, 71, 79, 88, 98, 109, 121, 134, 149, 166, 184, 42],433,359,32051283,31038607⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid42 : medium42.Valid := by decide +kernel

def medium60 : MedBin := ⟨60,78,[7, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 21, 23, 26, 29, 32, 35, 39, 44, 49, 54, 60, 67, 74, 82, 91, 102, 113, 125, 139, 155, 172, 191, 212, 236, 133],420,341,25188917,21711296⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid60 : medium60.Valid := by decide +kernel

def medium79 : MedBin := ⟨79,101,[9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 25, 28, 31, 34, 38, 42, 47, 52, 58, 64, 71, 79, 88, 98, 109, 121, 134, 149, 166, 184, 205, 227, 253, 281, 312, 108],417,334,19047620,17012363⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid79 : medium79.Valid := by decide +kernel

def medium102 : MedBin := ⟨102,131,[11, 12, 14, 15, 17, 19, 21, 23, 26, 29, 32, 36, 40, 44, 49, 54, 60, 67, 74, 83, 92, 102, 113, 126, 140, 156, 173, 192, 213, 237, 263, 293, 325, 361, 401, 174],418,332,14836796,12829501⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid102 : medium102.Valid := by decide +kernel

def medium132 : MedBin := ⟨132,152,[15, 16, 18, 20, 22, 25, 27, 30, 34, 38, 42, 46, 52, 57, 64, 71, 79, 87, 97, 108, 120, 133, 148, 164, 183, 203, 226, 251, 279, 310, 344, 382, 425, 472, 141],407,320,12642226,10747778⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid132 : medium132.Valid := by decide +kernel

def medium153 : MedBin := ⟨153,173,[17, 19, 21, 23, 26, 29, 32, 35, 39, 44, 49, 54, 60, 67, 74, 82, 91, 102, 113, 125, 139, 155, 172, 191, 212, 236, 262, 291, 324, 360, 400, 444, 493, 548, 51],406,318,10893247,9542191⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid153 : medium153.Valid := by decide +kernel

def medium174 : MedBin := ⟨174,207,[19, 21, 24, 26, 29, 32, 36, 40, 44, 49, 55, 61, 68, 75, 84, 93, 103, 115, 127, 142, 157, 175, 194, 216, 240, 266, 296, 329, 365, 406, 451, 501, 557, 619, 432],412,323,8688098,7959445⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid174 : medium174.Valid := by decide +kernel

def medium208 : MedBin := ⟨208,242,[23, 26, 28, 32, 35, 39, 43, 48, 53, 59, 66, 73, 81, 90, 100, 111, 124, 138, 153, 170, 189, 210, 233, 259, 288, 320, 355, 395, 439, 487, 542, 602, 669, 743, 310],414,324,8051530,6915860⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid208 : medium208.Valid := by decide +kernel

def medium243 : MedBin := ⟨243,294,[27, 30, 33, 37, 41, 46, 51, 56, 63, 70, 77, 86, 95, 106, 118, 131, 145, 162, 180, 200, 222, 246, 274, 304, 338, 376, 417, 464, 515, 572, 636, 707, 785, 872, 680],418,327,6172840,5665121⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid243 : medium243.Valid := by decide +kernel

def medium295 : MedBin := ⟨295,361,[33, 36, 40, 45, 50, 55, 61, 68, 76, 84, 94, 104, 116, 128, 143, 159, 176, 196, 218, 242, 269, 299, 332, 369, 410, 455, 506, 562, 624, 694, 771, 857, 952, 1058, 972],420,328,5096840,4678948⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid295 : medium295.Valid := by decide +kernel

def medium362 : MedBin := ⟨362,435,[40, 45, 50, 55, 61, 68, 76, 84, 93, 104, 115, 128, 142, 158, 176, 195, 217, 241, 268, 297, 330, 367, 408, 453, 504, 560, 622, 691, 768, 853, 948, 1053, 1170, 1300, 915],420,327,4144219,3846717⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid362 : medium362.Valid := by decide +kernel

def medium436 : MedBin := ⟨436,528,[48, 54, 60, 66, 74, 82, 91, 101, 112, 125, 139, 154, 171, 190, 211, 235, 261, 290, 322, 358, 398, 442, 491, 546, 606, 674, 748, 832, 924, 1027, 1141, 1268, 1408, 1565, 1243],419,326,3444713,3193330⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid436 : medium436.Valid := by decide +kernel

def medium529 : MedBin := ⟨529,623,[59, 65, 72, 80, 89, 99, 110, 122, 136, 151, 168, 187, 207, 230, 256, 284, 316, 351, 390, 433, 481, 535, 594, 660, 734, 815, 906, 1006, 1118, 1242, 1380, 1534, 1704, 1894, 996],415,322,2845760,2683404⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid529 : medium529.Valid := by decide +kernel

def medium624 : MedBin := ⟨624,747,[69, 77, 85, 95, 105, 117, 130, 145, 161, 179, 198, 220, 245, 272, 302, 336, 373, 415, 461, 512, 569, 632, 702, 780, 867, 963, 1070, 1189, 1321, 1468, 1631, 1812, 2014, 2238, 1524],419,325,2409059,2231253⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid624 : medium624.Valid := by decide +kernel

def medium748 : MedBin := ⟨748,883,[83, 92, 102, 114, 126, 140, 156, 173, 193, 214, 238, 264, 294, 326, 362, 403, 447, 497, 552, 614, 682, 758, 842, 935, 1039, 1155, 1283, 1426, 1584, 1760, 1956, 2173, 2414, 2683, 1425],417,323,2010051,1873524⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid748 : medium748.Valid := by decide +kernel

def medium884 : MedBin := ⟨884,1064,[98, 109, 121, 135, 150, 166, 185, 205, 228, 253, 281, 313, 347, 386, 429, 477, 530, 588, 654, 726, 807, 897, 996, 1107, 1230, 1367, 1519, 1687, 1875, 2083, 2315, 2572, 2858, 3175, 2292],420,325,1698370,1559853⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid884 : medium884.Valid := by decide +kernel

def medium1065 : MedBin := ⟨1065,1277,[118, 131, 146, 162, 180, 200, 222, 247, 274, 305, 339, 376, 418, 465, 516, 574, 637, 708, 787, 874, 971, 1079, 1199, 1332, 1480, 1645, 1828, 2031, 2256, 2507, 2786, 3095, 3439, 3821, 2648],419,324,1411234,1306041⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid1065 : medium1065.Valid := by decide +kernel

def medium1278 : MedBin := ⟨1278,1534,[142, 158, 175, 195, 216, 240, 267, 297, 330, 366, 407, 452, 502, 558, 620, 689, 766, 851, 945, 1050, 1167, 1297, 1441, 1601, 1779, 1976, 2196, 2440, 2711, 3012, 3347, 3719, 4132, 4591, 3172],419,324,1174813,1086034⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid1278 : medium1278.Valid := by decide +kernel

def medium1535 : MedBin := ⟨1535,1833,[170, 189, 210, 234, 260, 289, 321, 356, 396, 440, 489, 543, 603, 670, 745, 828, 920, 1022, 1135, 1262, 1402, 1558, 1731, 1923, 2137, 2374, 2638, 2931, 3257, 3619, 4021, 4467, 4964, 5515, 3499],418,323,978187,904413⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid1535 : medium1535.Valid := by decide +kernel

def medium1834 : MedBin := ⟨1834,2193,[204, 226, 251, 279, 310, 345, 383, 426, 473, 526, 584, 649, 721, 801, 890, 989, 1099, 1221, 1357, 1507, 1675, 1861, 2068, 2298, 2553, 2837, 3152, 3502, 3891, 4323, 4804, 5338, 5931, 6590, 4275],418,323,818733,756985⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid1834 : medium1834.Valid := by decide +kernel

def medium2194 : MedBin := ⟨2194,2617,[244, 271, 301, 334, 371, 413, 459, 510, 566, 629, 699, 777, 863, 959, 1065, 1184, 1315, 1461, 1624, 1804, 2005, 2227, 2475, 2750, 3055, 3395, 3772, 4191, 4657, 5174, 5749, 6388, 7098, 7886, 4876],419,324,684089,632927⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid2194 : medium2194.Valid := by decide +kernel

def medium2618 : MedBin := ⟨2618,3134,[291, 323, 359, 399, 443, 492, 547, 608, 675, 750, 834, 926, 1029, 1144, 1271, 1412, 1569, 1743, 1937, 2152, 2391, 2657, 2952, 3280, 3645, 4050, 4500, 5000, 5555, 6172, 6858, 7620, 8467, 9408, 6208],419,324,573527,530116⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid2618 : medium2618.Valid := by decide +kernel

def medium3135 : MedBin := ⟨3135,3750,[348, 387, 430, 478, 531, 590, 655, 728, 809, 899, 999, 1110, 1233, 1370, 1522, 1691, 1879, 2088, 2320, 2578, 2864, 3183, 3536, 3929, 4366, 4851, 5390, 5989, 6654, 7393, 8215, 9128, 10142, 11269, 7308],419,324,478813,442980⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid3135 : medium3135.Valid := by decide +kernel

def medium3751 : MedBin := ⟨3751,4482,[417, 463, 514, 572, 635, 706, 784, 871, 968, 1076, 1195, 1328, 1475, 1639, 1821, 2024, 2249, 2499, 2776, 3085, 3427, 3808, 4231, 4701, 5224, 5804, 6449, 7166, 7962, 8847, 9830, 10922, 12135, 13484, 8583],419,324,400161,370214⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid3751 : medium3751.Valid := by decide +kernel

def medium4483 : MedBin := ⟨4483,5364,[498, 553, 615, 683, 759, 843, 937, 1041, 1157, 1285, 1428, 1587, 1763, 1959, 2177, 2419, 2687, 2986, 3318, 3686, 4096, 4551, 5057, 5619, 6243, 6937, 7707, 8564, 9515, 10572, 11747, 13052, 14503, 16114, 10504],419,324,334863,309511⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid4483 : medium4483.Valid := by decide +kernel

def medium5365 : MedBin := ⟨5365,6406,[596, 662, 736, 818, 908, 1009, 1121, 1246, 1384, 1538, 1709, 1899, 2110, 2344, 2605, 2894, 3216, 3573, 3970, 4411, 4901, 5446, 6051, 6723, 7470, 8300, 9223, 10247, 11386, 12651, 14057, 15619, 17354, 19282, 12165],419,324,279830,258883⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid5365 : medium5365.Valid := by decide +kernel

def medium6407 : MedBin := ⟨6407,7658,[712, 791, 879, 976, 1085, 1205, 1339, 1488, 1653, 1837, 2041, 2268, 2520, 2800, 3111, 3457, 3841, 4268, 4742, 5269, 5854, 6505, 7227, 8030, 8923, 9914, 11016, 12240, 13600, 15111, 16790, 18655, 20728, 23031, 14740],418,323,234297,216596⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid6407 : medium6407.Valid := by decide +kernel

def medium7659 : MedBin := ⟨7659,9181,[851, 945, 1050, 1167, 1297, 1441, 1601, 1779, 1977, 2196, 2440, 2711, 3013, 3347, 3719, 4132, 4592, 5102, 5669, 6299, 6998, 7776, 8640, 9600, 10667, 11852, 13169, 14632, 16258, 18064, 20071, 22301, 24779, 27533, 18462],419,323,195994,180934⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid7659 : medium7659.Valid := by decide +kernel

def medium9182 : MedBin := ⟨9182,11011,[1020, 1133, 1259, 1399, 1555, 1727, 1919, 2133, 2370, 2633, 2925, 3250, 3612, 4013, 4459, 4954, 5505, 6116, 6796, 7551, 8390, 9322, 10358, 11509, 12788, 14209, 15787, 17541, 19490, 21656, 24062, 26736, 29706, 33007, 22277],419,323,163487,150923⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid9182 : medium9182.Valid := by decide +kernel

def medium11012 : MedBin := ⟨11012,13197,[1223, 1359, 1510, 1678, 1865, 2072, 2302, 2558, 2842, 3158, 3509, 3899, 4332, 4813, 5348, 5942, 6602, 7336, 8151, 9057, 10063, 11181, 12423, 13804, 15338, 17042, 18935, 21039, 23377, 25974, 28860, 32067, 35630, 39589, 26411],419,323,136309,125834⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid11012 : medium11012.Valid := by decide +kernel

def medium13198 : MedBin := ⟨13198,15818,[1466, 1629, 1810, 2011, 2235, 2483, 2759, 3066, 3406, 3785, 4205, 4672, 5192, 5768, 6409, 7121, 7913, 8792, 9769, 10854, 12060, 13400, 14889, 16543, 18382, 20424, 22693, 25215, 28016, 31129, 34588, 38431, 42701, 47446, 31713],419,323,113736,104996⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid13198 : medium13198.Valid := by decide +kernel

def medium15819 : MedBin := ⟨15819,18963,[1758, 1953, 2170, 2411, 2679, 2977, 3307, 3675, 4083, 4537, 5041, 5601, 6223, 6915, 7683, 8537, 9485, 10539, 11710, 13011, 14457, 16063, 17848, 19831, 22035, 24483, 27203, 30226, 33584, 37316, 41462, 46069, 51188, 56875, 38059],419,323,94881,87590⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid15819 : medium15819.Valid := by decide +kernel

def medium18964 : MedBin := ⟨18964,19999,[2107, 2341, 2601, 2890, 3211, 3568, 3965, 4405, 4895, 5438, 6043, 6714, 7460, 8289, 9210, 10233, 11370, 12634, 14037, 15597, 17330, 19256, 21395, 23772, 26414, 29349, 32610, 36233, 40259, 44732, 49702, 55225, 61361, 26355],396,303,87946,79245⟩
set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem mvalid18964 : medium18964.Valid := by decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 10000000 in
theorem finite_medium (S : Finset ℕ) (lower : 21 ≤ S.card) (upper : S.card < 20000)
    (prime : ∀ p∈S,p.Prime) (hmin : ∀ p∈S,S.card+3≤p) : FiniteConclusion S := by
  by_cases b21 : S.card ≤ 29
  · exact MedBin.sound medium21 mvalid21 S (by change 21 ≤ S.card; omega) b21 prime hmin
  by_cases b30 : S.card ≤ 41
  · exact MedBin.sound medium30 mvalid30 S (by change 30 ≤ S.card; omega) b30 prime hmin
  by_cases b42 : S.card ≤ 59
  · exact MedBin.sound medium42 mvalid42 S (by change 42 ≤ S.card; omega) b42 prime hmin
  by_cases b60 : S.card ≤ 78
  · exact MedBin.sound medium60 mvalid60 S (by change 60 ≤ S.card; omega) b60 prime hmin
  by_cases b79 : S.card ≤ 101
  · exact MedBin.sound medium79 mvalid79 S (by change 79 ≤ S.card; omega) b79 prime hmin
  by_cases b102 : S.card ≤ 131
  · exact MedBin.sound medium102 mvalid102 S (by change 102 ≤ S.card; omega) b102 prime hmin
  by_cases b132 : S.card ≤ 152
  · exact MedBin.sound medium132 mvalid132 S (by change 132 ≤ S.card; omega) b132 prime hmin
  by_cases b153 : S.card ≤ 173
  · exact MedBin.sound medium153 mvalid153 S (by change 153 ≤ S.card; omega) b153 prime hmin
  by_cases b174 : S.card ≤ 207
  · exact MedBin.sound medium174 mvalid174 S (by change 174 ≤ S.card; omega) b174 prime hmin
  by_cases b208 : S.card ≤ 242
  · exact MedBin.sound medium208 mvalid208 S (by change 208 ≤ S.card; omega) b208 prime hmin
  by_cases b243 : S.card ≤ 294
  · exact MedBin.sound medium243 mvalid243 S (by change 243 ≤ S.card; omega) b243 prime hmin
  by_cases b295 : S.card ≤ 361
  · exact MedBin.sound medium295 mvalid295 S (by change 295 ≤ S.card; omega) b295 prime hmin
  by_cases b362 : S.card ≤ 435
  · exact MedBin.sound medium362 mvalid362 S (by change 362 ≤ S.card; omega) b362 prime hmin
  by_cases b436 : S.card ≤ 528
  · exact MedBin.sound medium436 mvalid436 S (by change 436 ≤ S.card; omega) b436 prime hmin
  by_cases b529 : S.card ≤ 623
  · exact MedBin.sound medium529 mvalid529 S (by change 529 ≤ S.card; omega) b529 prime hmin
  by_cases b624 : S.card ≤ 747
  · exact MedBin.sound medium624 mvalid624 S (by change 624 ≤ S.card; omega) b624 prime hmin
  by_cases b748 : S.card ≤ 883
  · exact MedBin.sound medium748 mvalid748 S (by change 748 ≤ S.card; omega) b748 prime hmin
  by_cases b884 : S.card ≤ 1064
  · exact MedBin.sound medium884 mvalid884 S (by change 884 ≤ S.card; omega) b884 prime hmin
  by_cases b1065 : S.card ≤ 1277
  · exact MedBin.sound medium1065 mvalid1065 S (by change 1065 ≤ S.card; omega) b1065 prime hmin
  by_cases b1278 : S.card ≤ 1534
  · exact MedBin.sound medium1278 mvalid1278 S (by change 1278 ≤ S.card; omega) b1278 prime hmin
  by_cases b1535 : S.card ≤ 1833
  · exact MedBin.sound medium1535 mvalid1535 S (by change 1535 ≤ S.card; omega) b1535 prime hmin
  by_cases b1834 : S.card ≤ 2193
  · exact MedBin.sound medium1834 mvalid1834 S (by change 1834 ≤ S.card; omega) b1834 prime hmin
  by_cases b2194 : S.card ≤ 2617
  · exact MedBin.sound medium2194 mvalid2194 S (by change 2194 ≤ S.card; omega) b2194 prime hmin
  by_cases b2618 : S.card ≤ 3134
  · exact MedBin.sound medium2618 mvalid2618 S (by change 2618 ≤ S.card; omega) b2618 prime hmin
  by_cases b3135 : S.card ≤ 3750
  · exact MedBin.sound medium3135 mvalid3135 S (by change 3135 ≤ S.card; omega) b3135 prime hmin
  by_cases b3751 : S.card ≤ 4482
  · exact MedBin.sound medium3751 mvalid3751 S (by change 3751 ≤ S.card; omega) b3751 prime hmin
  by_cases b4483 : S.card ≤ 5364
  · exact MedBin.sound medium4483 mvalid4483 S (by change 4483 ≤ S.card; omega) b4483 prime hmin
  by_cases b5365 : S.card ≤ 6406
  · exact MedBin.sound medium5365 mvalid5365 S (by change 5365 ≤ S.card; omega) b5365 prime hmin
  by_cases b6407 : S.card ≤ 7658
  · exact MedBin.sound medium6407 mvalid6407 S (by change 6407 ≤ S.card; omega) b6407 prime hmin
  by_cases b7659 : S.card ≤ 9181
  · exact MedBin.sound medium7659 mvalid7659 S (by change 7659 ≤ S.card; omega) b7659 prime hmin
  by_cases b9182 : S.card ≤ 11011
  · exact MedBin.sound medium9182 mvalid9182 S (by change 9182 ≤ S.card; omega) b9182 prime hmin
  by_cases b11012 : S.card ≤ 13197
  · exact MedBin.sound medium11012 mvalid11012 S (by change 11012 ≤ S.card; omega) b11012 prime hmin
  by_cases b13198 : S.card ≤ 15818
  · exact MedBin.sound medium13198 mvalid13198 S (by change 13198 ≤ S.card; omega) b13198 prime hmin
  by_cases b15819 : S.card ≤ 18963
  · exact MedBin.sound medium15819 mvalid15819 S (by change 15819 ≤ S.card; omega) b15819 prime hmin
  exact MedBin.sound medium18964 mvalid18964 S (by change 18964 ≤ S.card; omega) (by change S.card ≤ 19999; omega) prime hmin

end DenseNoThree


namespace DenseNoThree

/- The exact finite prime-set inequality required by the dense binary bound. -/
theorem finite_all (S : Finset ℕ) (lower : 3 ≤ S.card) (upper : S.card < 20000)
    (prime : ∀ p ∈ S, p.Prime) (hmin : ∀ p ∈ S, S.card+3 ≤ p) : FiniteConclusion S := by
  by_cases small : S.card ≤ 20
  · exact finite_small S lower small prime hmin
  · exact finite_medium S (by omega) upper prime hmin

end DenseNoThree



/-!
For a residue weight `a` between 0 and 256, count the integer levels `j` for
which `j*p ≤ k*a`. Levels up to the threshold `b` and the fractional
remainder cost at most `b + 1` after summing over `k` primes. At a higher
level, the eligible primes in each class modulo 2310 lie in the interval
from `k` to `k*a/j` and are spaced by at least 2310. The resulting
finite sum over residues and levels is bounded using integer arithmetic.
-/

namespace DenseNoThree
namespace Wheel
open Finset

private abbrev W : ℕ := 2310

private def fiber (S : Finset ℕ) (k h j a : ℕ) :=
  S.filter (fun p => p % W = h ∧ j*p ≤ k*a)

/- A residue contributes at most one point per full period past the lower endpoint. -/
private theorem fiber_card {S : Finset ℕ} {k h j a : ℕ} (hkS : ∀ p ∈ S, k ≤ p)
    (hj : 0 < j) :
    ((fiber S k h j a).card : ℚ) ≤ 1 + (k : ℚ) * (a - j : ℕ) / (W*j : ℕ) := by
  have hc : (fiber S k h j a).card ≤ k*(a-j)/(W*j) + 1 := by
    rw [← Finset.card_range (k*(a-j)/(W*j) + 1)]
    apply Finset.card_le_card_of_injOn (fun p => (p-k)/W)
    · intro p hp
      obtain ⟨hpS, _, hpa⟩ := mem_filter.mp hp
      have hpk := hkS p hpS
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < W*j)).2
      have hd := Nat.div_mul_le_self (p-k) W
      have hjkp := Nat.mul_sub_left_distrib j p k
      have hja' := Nat.mul_sub_left_distrib k a j
      have hh : j*(p-k) ≤ k*(a-j) := by
        rw [hjkp, hja', Nat.mul_comm j k]; omega
      nlinarith [Nat.mul_le_mul_right j hd]
    · intro p hp q hq heq
      obtain ⟨hpS, hpr, _⟩ := mem_filter.mp hp
      obtain ⟨hqS, hqr, _⟩ := mem_filter.mp hq
      have hpk := hkS p hpS
      have hqk := hkS q hqS
      dsimp [W] at heq hpr hqr
      omega
  have hb : ((k * (a-j) / (W*j) : ℕ) : ℚ) ≤ (k : ℚ) * (a-j : ℕ) / (W*j : ℕ) := by
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < W*j by positivity))).2
    exact_mod_cast Nat.div_mul_le_self (k*(a-j)) (W*j)
  calc
    ((fiber S k h j a).card : ℚ) ≤ ((k*(a-j)/(W*j) : ℕ) : ℚ) + 1 := by exact_mod_cast hc
    _ ≤ _ := by linarith only [hb]

private theorem layer_one (k p a b : ℕ) (hp : 0 < p) (hkp : k ≤ p)
    (ha : a ≤ 256) :
    (k : ℚ) * a / p ≤ b + 1 +
      (((Icc (b+1) 256).filter (fun j => j*p ≤ k*a)).card : ℕ) := by
  let q := k*a/p
  have hq : q ≤ 256 := by
    exact (Nat.div_le_of_le_mul (by nlinarith)).trans ha
  have hf : (Icc (b+1) 256).filter (fun j => j*p ≤ k*a) = Icc (b+1) q := by
    ext j
    simp only [mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le hp]
    dsimp [q] at *
    omega
  rw [hf, Nat.card_Icc]
  have hlt := Nat.lt_mul_div_succ (k*a) hp
  apply (div_le_iff₀ (by exact_mod_cast hp)).2
  push_cast
  have hqsum : q + 1 ≤ b + 1 + (q+1-(b+1)) := by omega
  exact_mod_cast (hlt.le.trans (by simpa [q, Nat.mul_comm] using Nat.mul_le_mul_right p hqsum))

private def price (a j : ℕ) : ℚ :=
  if j ≤ a then 1/20000 + (a-j : ℕ) / (W*j : ℕ) else 0

private theorem fiber_price {S : Finset ℕ} {k h j a : ℕ} (hk : 20000 ≤ k)
    (hkS : ∀ p ∈ S, k ≤ p) (hj : 0 < j) :
    ((fiber S k h j a).card : ℚ) ≤ k * price a j := by
  by_cases hja : j ≤ a
  · have hc := fiber_card (S := S) (h := h) (a := a) hkS hj
    have hk' : (20000 : ℚ) ≤ k := by exact_mod_cast hk
    rw [price, if_pos hja]
    rw [mul_add]
    rw [mul_div_assoc] at hc
    linarith only [hc, hk']
  · have hempty : fiber S k h j a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpS, _, hip⟩ := mem_filter.mp hp
      have := Nat.mul_le_mul_left j (hkS p hpS)
      have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hja) (show 0 < k by omega)
      nlinarith
    simp [hempty, price, hja]

private theorem fiber_count (S : Finset ℕ) (k b : ℕ) (a : ℕ → ℕ) :
    ∑ p ∈ S, (((Icc (b+1) 256).filter (fun j => j*p ≤ k*a (p%W))).card : ℚ) =
      ∑ h ∈ range W, ∑ j ∈ Icc (b+1) 256, ((fiber S k h j (a h)).card : ℚ) := by
  classical
  have H (h j : ℕ) : ((fiber S k h j (a h)).card : ℚ) =
      ∑ p ∈ S, if p%W = h then (if j*p ≤ k*a h then (1:ℚ) else 0) else 0 := by
    rw [fiber, card_eq_sum_ones]
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    split_ifs <;> simp_all
  simp_rw [H, sum_comm (s := Icc (b + 1) 256) (t := S)]
  rw [sum_comm (s := range W) (t := S)]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single (p%W)]
  · simp
  · intro h _ hh
    simp [Ne.symm hh]
  · simp [Nat.mod_lt _ (by decide : 0 < W)]

private def budget (b : ℕ) (a : ℕ → ℕ) : ℚ :=
  b + 1 + ∑ h ∈ range W, ∑ j ∈ Icc (b+1) 256, price (a h) j

private theorem weighted_bound (S : Finset ℕ) {k : ℕ} (hk : 20000 ≤ k) (hcard : S.card = k)
    (hkS : ∀ p ∈ S, k ≤ p) (b : ℕ) (a : ℕ → ℕ) (ha : ∀ h < W, a h ≤ 256) :
    ∑ p ∈ S, (a (p%W) : ℚ) / p ≤ budget b a := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  apply (mul_le_mul_iff_right₀ hk').mp
  rw [mul_sum, budget, mul_add]
  simp only [mul_sum]
  have hmain := Finset.sum_le_sum (s := S) (fun p hp =>
    layer_one k p (a (p%W)) b (by have := hkS p hp; omega) (hkS p hp)
      (ha _ (Nat.mod_lt _ (by decide))))
  rw [sum_add_distrib, sum_const, hcard, nsmul_eq_mul, fiber_count] at hmain
  have hf := Finset.sum_le_sum (s := range W) (fun h _ =>
    Finset.sum_le_sum (s := Icc (b+1) 256) (fun j hj =>
      fiber_price (h := h) (j := j) (a := a h) hk hkS (by have := (mem_Icc.mp hj).1; omega)))
  simp only [mul_div_assoc] at hmain
  apply le_trans hmain
  exact add_le_add (le_refl ((k:ℚ)*((b:ℚ)+1))) hf

private def repWeight (h : ℕ) : ℕ := if h.Coprime W then 128 else 0

private def passes (h u : ℕ) : Prop :=
  (2^u*h-1)%3 = 1 ∧ ((2^u*h-1)%W).Coprime W

private instance (h u : ℕ) : Decidable (passes h u) := by unfold passes; infer_instance

private def linearWeight (h : ℕ) : ℕ := if h.Coprime W then
  1 + ∑ u ∈ Icc 1 8, if passes h u then 2^(8-u) else 0 else 0

private theorem unit_of_prime {p : ℕ} (hp : p.Prime) (hlarge : W < p) :
    (p%W).Coprime W := by
  change Nat.gcd (p%W) W = 1
  rw [← Nat.gcd_rec]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => (not_lt_of_ge (Nat.le_of_dvd (by decide) h)) hlarge)).symm

private theorem linearWeight_le (h : ℕ) : linearWeight h ≤ 256 := by
  unfold linearWeight
  split_ifs
  · have hh := Finset.sum_le_sum (s := Icc 1 8) (fun (u : ℕ) _ =>
      (show (if passes h u then (2:ℕ)^(8-u) else 0) ≤ 2^(8-u) by split_ifs <;> simp))
    have hu : (∑ u ∈ Icc 1 8, 2^(8-u)) = 255 := by decide
    omega
  · decide

private theorem passes_of_prime {p u : ℕ} (hpk : 20000 ≤ p) (hp : p.Prime)
    (hq : (2^u*p-1).Prime) (hq3 : (2^u*p-1)%3 = 1) : passes (p%W) u := by
  have hunit := unit_of_prime hp (by dsimp [W]; omega)
  have hres : 0 < p%W := by
    by_contra! ha
    have he : p%W = 0 := by omega
    rw [he] at hunit
    norm_num [W] at hunit
  have hpow : 0 < 2^u := pow_pos (by decide) _
  have hl : W < 2^u*p-1 := by
    have hp0 := Nat.mul_le_mul_right p (show 1 ≤ 2^u by omega)
    dsimp [W]; omega
  have hm : 2^u*(p%W)-1 ≡ 2^u*p-1 [MOD W] := by
    apply Nat.ModEq.sub_right (by nlinarith) (by nlinarith)
    exact (Nat.mod_modEq p W).mul_left (2^u)
  exact ⟨Eq.trans (hm.of_dvd (by decide : 3 ∣ W)) hq3, by
    rw [show (2^u*(p%W)-1)%W = (2^u*p-1)%W from hm]
    exact unit_of_prime hq hl⟩

private theorem linearWeight_point {p : ℕ} (hp : p.Prime) (hpk : 20000 ≤ p) :
    risingWeight p ≤ (20000/19999 : ℚ) * (linearWeight (p%W) : ℚ) / (128*p) := by
  have hunit := unit_of_prime hp (by dsimp [W]; omega)
  have hp' : (20000 : ℚ) ≤ p := by exact_mod_cast hpk
  have H (u : ℕ) (hu : u ∈ Icc 1 8) :
      (if (2^u*p-1).Prime ∧ (2^u*p-1)%3 = 1 then 2/(2^u*(p:ℚ)-2) else 0) ≤
        ((20000/19999 : ℚ)/(128*p)) * (if passes (p%W) u then (2:ℚ)^(8-u) else 0) := by
    by_cases hh : (2^u*p-1).Prime ∧ (2^u*p-1)%3 = 1
    · rw [if_pos hh, if_pos (passes_of_prime hpk hp hh.1 hh.2)]
      obtain ⟨h1,h2⟩ := mem_Icc.mp hu
      interval_cases u <;> norm_num <;> apply (div_le_iff₀ (by linarith)).2 <;>
        field_simp <;> nlinarith
    · rw [if_neg hh]
      split_ifs <;> positivity
  have ht : 2/(256*(p:ℚ)-1) ≤ (20000/19999 : ℚ)/(128*p) := by
    have hd : 0 < 256*(p:ℚ)-1 := by linarith
    have hd' : 0 < 128*(p:ℚ) := by linarith
    apply (div_le_div_iff₀ hd hd').2
    linarith
  have hs := Finset.sum_le_sum H
  rw [← mul_sum] at hs
  simp only [risingWeight, linearWeight, if_pos hunit, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]
  convert add_le_add hs ht using 1 <;> first | rfl | ring

private def row (b a : ℕ) : ℕ :=
  ∑ j ∈ Icc (b+1) a, (6 + (100000*(a-j))/(W*j))

private theorem price_upper (a j : ℕ) (hj : 0 < j) (hja : j ≤ a) :
    100000 * price a j ≤ ((6 + 100000*(a-j)/(W*j) : ℕ) : ℚ) := by
  rw [price, if_pos hja, mul_add]
  push_cast
  rw [← mul_div_assoc]
  have H := Nat.lt_mul_div_succ (100000*(a-j)) (show 0 < W*j by positivity)
  have Hq : (100000:ℚ)*(a-j : ℕ) ≤
      (↑(100000*(a-j)/(W*j) : ℕ)+1:ℚ)*(W*j : ℕ) := by
    exact_mod_cast (by simpa [Nat.mul_comm] using H.le)
  have Hd : (0:ℚ) < (W*j : ℕ) := by exact_mod_cast (show 0 < W*j by positivity)
  have Hf := (div_le_iff₀ Hd).mpr Hq
  rw [mul_div_assoc] at Hf
  push_cast [W] at Hf
  linarith only [Hf]

private theorem budget_nat (b : ℕ) (a : ℕ → ℕ) (ha : ∀ h < W, a h ≤ 256) :
    100000 * budget b a ≤ 100000 * ((b:ℚ)+1) + ↑(∑ h ∈ range W, row b (a h)) := by
  rw [budget, mul_add, mul_sum, Nat.cast_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro h hh
  have he : (∑ j ∈ Icc (b+1) 256, price (a h) j) = ∑ j ∈ Icc (b+1) (a h), price (a h) j := by
    symm
    apply sum_subset
    · intro j hj
      exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans (ha h (mem_range.mp hh))⟩
    · intro j hj hn
      have hja : ¬j ≤ a h := fun hle => hn (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hle⟩)
      simp [price, hja]
  rw [he, mul_sum, row, Nat.cast_sum]
  exact sum_le_sum fun j hj => price_upper (a h) j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem rep_count : (∑ h ∈ range W, row 23 (repWeight h)) = 2613120 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem linear_count : (∑ h ∈ range W, row 13 (linearWeight h)) = 1943465 := by decide +kernel

/- Uniform reciprocal prime mass above the cardinality threshold. -/
theorem reciprocal_bound (S : Finset ℕ) (hk : 20000 ≤ S.card)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) : (∑ p ∈ S, 1/(p:ℚ)) ≤ 2/5 := by
  have ha (h : ℕ) (_ : h < W) : repWeight h ≤ 256 := by unfold repWeight; split_ifs <;> decide
  have h := weighted_bound S hk rfl (fun p hp => by have := (hs p hp).2; omega) 23 repWeight ha
  have hb := budget_nat 23 repWeight ha
  rw [rep_count] at hb
  have he : (∑ p ∈ S, (repWeight (p%W):ℚ) / p) = 128 * ∑ p ∈ S, 1/(p:ℚ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have hunit := unit_of_prime (hs p hp).1 (by have := (hs p hp).2; dsimp [W]; omega)
    simp only [repWeight, if_pos hunit, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
  rw [he] at h
  norm_num at hb
  linarith only [h, hb]

/- Uniform prime progression mass above the cardinality threshold. -/
theorem rising_bound (S : Finset ℕ) (hk : 20000 ≤ S.card)
    (hs : ∀ p ∈ S, p.Prime ∧ S.card+3 ≤ p) : (∑ p ∈ S, risingWeight p) ≤ 53/200 := by
  have ha (h : ℕ) (_ : h < W) := linearWeight_le h
  have h := weighted_bound S hk rfl (fun p hp => by have := (hs p hp).2; omega) 13 linearWeight ha
  have hb := budget_nat 13 linearWeight ha
  rw [linear_count] at hb
  have htt := sum_le_sum (s := S) (fun p hp => linearWeight_point (hs p hp).1 (by have := (hs p hp).2; omega))
  have he : (∑ p ∈ S, (20000/19999:ℚ) * (linearWeight (p%W):ℚ)/(128*p)) =
      (20000/(19999*128):ℚ) * ∑ p ∈ S, (linearWeight (p%W):ℚ)/p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    ring
  rw [he] at htt
  norm_num at hb
  linarith only [h, hb, htt]

end Wheel
end DenseNoThree


/-! Combine the simple-prime paths with the reciprocal and Euler-product estimates. -/

namespace DenseNoThree

theorem dense_le_nine_of_charge {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hnum : FiniteConclusion S) : padicValNat 2 n ≤ 9 := by
  by_contra! ha
  obtain ⟨L,hl,hp⟩ := path_bound_dense hn h3 hS ha
  obtain ⟨m,r,a,hm,hmin,hr,_,hx,hslope,hR,hC⟩ := hnum
  exact charge_contradiction hm (fun p h => ⟨((hS p).mp h).1,hmin p h⟩) hl hp hr hx hslope hR hC

theorem dense_large {S : Finset ℕ} (hk : 20000 ≤ S.card)
    (hs : ∀ p∈S, p.Prime ∧ S.card + 3 ≤ p) : FiniteConclusion S := by
  have hmin (p : ℕ) (h : p∈S) : 20000 ≤ p := by have := (hs p h).2; omega
  have hR := Wheel.reciprocal_bound S hk hs
  exact ⟨20000,2/5,31/100,by norm_num,hmin,by norm_num,by norm_num,
    by norm_num [cmin],large_slope,hR,large_charge hmin hR (Wheel.rising_bound S hk hs)⟩

private def twoPrimeBin : SmallBin :=
  ⟨2,2,5,8,29,3429/10000,5179/10000,1/7,324/3125⟩

set_option maxRecDepth 12000 in
private theorem twoPrimeBin_valid : twoPrimeBin.Valid := by decide +kernel

theorem dense_two_adic_of_finite
    (small : ∀ S : Finset ℕ, 3 ≤ S.card → S.card < 20000 →
      (∀ p∈S,p.Prime) → (∀ p∈S,S.card + 3 ≤ p) → FiniteConclusion S)
    {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hk : 2 ≤ S.card) (hmin : ∀ p∈S, S.card + 3 ≤ p) : padicValNat 2 n ≤ 9 := by
  apply dense_le_nine_of_charge hn h3 hS
  have hprime (p) (hp : p∈S) := ((hS p).mp hp).1
  by_cases h₂ : S.card = 2
  · exact SmallBin.sound twoPrimeBin twoPrimeBin_valid S hk (by change S.card ≤ 2; omega) hprime hmin
  by_cases h : S.card < 20000
  · exact small S (by omega) h hprime hmin
  · exact dense_large (by omega) (fun p hp => ⟨hprime p hp,hmin p hp⟩)

end DenseNoThree

theorem DenseNoThree.dense_two_adic {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hk : 2 ≤ S.card) (hmin : ∀ p ∈ S, S.card + 3 ≤ p) : padicValNat 2 n ≤ 9 :=
  DenseNoThree.dense_two_adic_of_finite DenseNoThree.finite_all hn h3 hS hk hmin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R1.H2 := by
  refine ⟨9,?_⟩
  intro n hn h3 S hS hk hmin _
  exact DenseNoThree.dense_two_adic hn h3 hS (by omega) hmin
