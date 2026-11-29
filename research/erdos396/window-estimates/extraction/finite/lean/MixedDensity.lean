import MixedAffine

/-! Natural density and uniform interval versions for finitely many independently
translated affine divisors, affine binomial indices, weights, and fixed primes. -/
namespace Erdos396.MixedAffine
open Finset Filter
open scoped Topology

private theorem limit_of_bounds (f : ℕ→ℕ) (h : ∀ K : ℕ, ∃ N, ∀ H≥N, K*f H≤H) :
    Tendsto (fun H : ℕ => (f H:ℝ)/H) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := h (K+1)
  refine ⟨max N 1,?_⟩
  intro H hH
  have hpos : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hkpos : 0<(K:ℝ)+1 := by positivity
  have hh : ((K:ℝ)+1)*(f H:ℝ)≤H := by exact_mod_cast hN H (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hK
  apply (div_le_div_iff₀ hpos hkpos).mpr
  simpa [mul_comm] using hh

/-- The usual natural density, for one shared parameter n and two independent
positive-slope affine forms. Fixed natural intercepts may be zero. -/
theorem density_zero {p B D : ℕ} (hp : p.Prime) (hB : 0<B) (hD : 0<D) (e A C : ℕ) :
    Tendsto (fun H : ℕ => ((failures p e A B C D H).card:ℝ)/H) atTop (𝓝 0) := by
  apply limit_of_bounds
  intro K
  exact ⟨threshold p e B K,fun H hH => uniform_bound hp hB e K H hH A C D hD⟩

def familyFailures {ι : Type*} (S : Finset ι) (p e A B C D : ι→ℕ) (H : ℕ) :=
  S.biUnion fun z => failures (p z) (e z) (A z) (B z) (C z) (D z) H

/-- The threshold for a fixed finite family is independent of all translations
and all positive binomial slopes. It also works on every translated interval,
by absorbing its starting point into the two intercepts. -/
theorem family_uniform {ι : Type*} (S : Finset ι) (p e B : ι→ℕ)
    (hp : ∀ z∈S, (p z).Prime) (hB : ∀ z∈S, 0<B z) (K H : ℕ)
    (hH : (∑ z ∈ S, threshold (p z) (e z) (B z) (K*S.card))≤H)
    (A C D : ι→ℕ) (hD : ∀ z∈S, 0<D z) :
    K*(familyFailures S p e A B C D H).card ≤ H := by
  classical
  by_cases hs : S.Nonempty
  · let f (z : ι) := failures (p z) (e z) (A z) (B z) (C z) (D z) H
    have hi (z : ι) (hz : z∈S) : K*S.card*(f z).card≤H :=
      uniform_bound (hp z hz) (hB z hz) (e z) (K*S.card) H
        ((single_le_sum (f:=fun z => threshold (p z) (e z) (B z) (K*S.card))
          (fun _ _ => Nat.zero_le _) hz).trans hH) (A z) (C z) (D z) (hD z hz)
    apply Nat.le_of_mul_le_mul_left (c:=S.card) _ (card_pos.mpr hs)
    calc
      _ = (K*S.card)*(S.biUnion f).card := by change S.card*(K*(S.biUnion f).card)=_; ring
      _ ≤ (K*S.card)*∑ z ∈ S,(f z).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ z ∈ S,K*S.card*(f z).card := mul_sum ..
      _ ≤ ∑ _ ∈ S,H := sum_le_sum hi
      _ = _ := by simp
  · simp [not_nonempty_iff_eq_empty.mp hs,familyFailures]

/-- Even the two intercepts and the positive binomial slopes may vary
independently with H. Only the finitely many divisor slopes, weights, and primes
must be fixed. In particular this implies upper Banach density zero. -/
theorem family_density_zero {ι : Type*} (S : Finset ι) (p e B : ι→ℕ)
    (hp : ∀ z∈S, (p z).Prime) (hB : ∀ z∈S, 0<B z)
    (A C D : ℕ→ι→ℕ) (hD : ∀ H z, z∈S → 0<D H z) :
    Tendsto (fun H : ℕ => ((familyFailures S p e (A H) B (C H) (D H) H).card:ℝ)/H)
      atTop (𝓝 0) := by
  apply limit_of_bounds
  intro K
  exact ⟨_,fun H hn => family_uniform S p e B hp hB K H hn (A H) (C H) (D H) (hD H)⟩

/-- On any sequence of intervals growing in length, the proportion of points
where every specified weighted local divisibility test passes tends to one. -/
theorem family_density_one {ι : Type*} (S : Finset ι) (p e B : ι→ℕ)
    (hp : ∀ z∈S, (p z).Prime) (hB : ∀ z∈S, 0<B z)
    (A C D : ℕ→ι→ℕ) (hD : ∀ H z, z∈S → 0<D H z) :
    Tendsto (fun H : ℕ => (((range H).filter (fun n => ∀ z∈S,
        e z*(A H z+B z*n).factorization (p z) ≤ (C H z+D H z*n).centralBinom.factorization (p z))).card:ℝ)/H)
      atTop (𝓝 1) := by
  classical
  have zero := family_density_zero S p e B hp hB A C D hD
  have conv := (tendsto_const_nhds (x:= (1:ℝ))).sub zero
  rw [sub_zero] at conv
  apply conv.congr'
  filter_upwards [eventually_ge_atTop 1] with H hH
  let bad := familyFailures S p e (A H) B (C H) (D H) H
  have hb : bad ⊆ range H := by
    intro n hn; obtain ⟨z,_,hzn⟩ := mem_biUnion.mp hn; exact (mem_filter.mp hzn).1
  have he : (range H).filter (fun n => ∀ z∈S, e z*(A H z+B z*n).factorization (p z) ≤
      (C H z+D H z*n).centralBinom.factorization (p z)) = range H \ bad := by
    ext n; simp [bad,familyFailures,failures]; tauto
  rw [he,card_sdiff_of_subset hb,card_range]
  have hcard : bad.card≤H := by simpa using card_le_card hb
  rw [Nat.cast_sub hcard]
  change 1-(bad.card:ℝ)/H=((H:ℝ)-bad.card)/H
  field_simp [show (H:ℝ)≠0 by exact_mod_cast (show H≠0 by omega)]

end Erdos396.MixedAffine
#print axioms Erdos396.MixedAffine.density_zero
#print axioms Erdos396.MixedAffine.family_uniform
#print axioms Erdos396.MixedAffine.family_density_zero

#print axioms Erdos396.MixedAffine.family_density_one
