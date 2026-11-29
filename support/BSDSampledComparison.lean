import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

/-! Exact dyadic quotient growth assuming finite weak descent only.
The weakBSD.R1 reduction proves the eventual rank formula under finite
generation. Board note 484478 combines that formula with order-two subgroup
growth. Here the only finiteness input is finiteness of the quotient modulo 2. -/

namespace BSDWeakDescentGrowth

variable (A : Type*) [AddCommGroup A]

def multiples (n : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α := A) (2 ^ n)).range

/-- The inverse image of 2ⁿ⁺¹A under multiplication by 2ⁿ. Reducing this
subgroup modulo 2A gives the kernel of the map from A/2A to the nth layer. -/
def liftKernel (n : ℕ) : AddSubgroup A :=
  (multiples A (n + 1)).comap (nsmulAddMonoidHom (2 ^ n))

theorem liftKernel_eq (n : ℕ) :
    liftKernel A n = (nsmulAddMonoidHom (α := A) (2 ^ n)).ker ⊔ multiples A 1 := by
  ext x
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy⟩
    change 2 ^ (n + 1) • y = 2 ^ n • x at hy
    refine ⟨x - 2 • y, ?_, 2 • y, ⟨y, by simp [nsmulAddMonoidHom]⟩, sub_add_cancel _ _⟩
    change 2 ^ n • (x - 2 • y) = 0
    rw [nsmul_sub, ← mul_smul, ← pow_succ, hy, sub_self]
  · rintro ⟨z, hz, _, ⟨y, rfl⟩, rfl⟩
    refine ⟨y, ?_⟩
    change 2 ^ (n + 1) • y = 2 ^ n • (z + 2 ^ 1 • y)
    rw [nsmul_add, (show 2 ^ n • z = 0 from hz), zero_add, pow_one, ← mul_smul, pow_succ]

private theorem liftKernel_mono : Monotone (liftKernel A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [liftKernel_eq, liftKernel_eq]
  apply sup_le_sup_right
  intro x hx
  change 2 ^ (n + 1) • x = 0
  rw [pow_succ', mul_smul, (show 2 ^ n • x = 0 from hx), smul_zero]

private theorem two_le_kernel (n : ℕ) : multiples A 1 ≤ liftKernel A n := by
  rw [liftKernel_eq]
  exact le_sup_right

/-- Multiplication by 2ⁿ from A/2A into A/2ⁿ⁺¹A. -/
def gradedMap (n : ℕ) : (A ⧸ multiples A 1) →+ (A ⧸ multiples A (n + 1)) :=
  QuotientAddGroup.map _ _ (nsmulAddMonoidHom (2 ^ n)) (two_le_kernel A n)

theorem gradedMap_range (n : ℕ) :
    (gradedMap A n).range = (multiples A n).map (QuotientAddGroup.mk' (multiples A (n + 1))) := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (multiples A 1) v
    exact ⟨2 ^ n • y, ⟨y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨QuotientAddGroup.mk' _ y, rfl⟩

/-- The kernel on A/2A consists of the residues of 2ⁿ-torsion elements. -/
theorem gradedMap_ker (n : ℕ) :
    (gradedMap A n).ker =
      (nsmulAddMonoidHom (α := A) (2 ^ n)).ker.map (QuotientAddGroup.mk' (multiples A 1)) := by
  let q := QuotientAddGroup.mk' (multiples A 1)
  have he : (gradedMap A n).ker.comap q = liftKernel A n := by
    ext x
    change (↑(2 ^ n • x) : A ⧸ multiples A (n + 1)) = 0 ↔ _
    exact QuotientAddGroup.eq_zero_iff _
  have hq : q.range = ⊤ := AddMonoidHom.range_eq_top.mpr (QuotientAddGroup.mk'_surjective _)
  calc
    _ = ((gradedMap A n).ker.comap q).map q := by rw [AddSubgroup.map_comap_eq, hq, top_inf_eq]
    _ = _ := by rw [he, liftKernel_eq, AddSubgroup.map_sup]; simp [q]

noncomputable def D (n : ℕ) : ℕ := Nat.card (A ⧸ multiples A n)

/-- The factor is exactly the index of 2ⁿ⁺¹A in 2ⁿA. -/
theorem card_succ (n : ℕ) : D A (n + 1) = D A n * (liftKernel A n).index := by
  have hle : multiples A (n + 1) ≤ multiples A n := by
    rintro _ ⟨y, rfl⟩
    exact ⟨2 • y, by change 2 ^ n • 2 • y = 2 ^ (n + 1) • y; rw [pow_succ, mul_smul]⟩
  change (multiples A (n + 1)).index = (multiples A n).index * (liftKernel A n).index
  rw [liftKernel, AddSubgroup.index_comap, mul_comm]
  exact (AddSubgroup.relIndex_mul_index hle).symm

private lemma card_mod_two_pow (h : Finite (A ⧸ multiples A 1)) :
    ∃ e : ℕ, (multiples A 1).index = 2 ^ e := by
  change ∃ e : ℕ, Nat.card (Multiplicative (A ⧸ multiples A 1)) = 2 ^ e
  apply IsPGroup.exists_card_eq
  rw [isPGroup_iff_pow_pow_eq_one]
  intro x
  refine ⟨1, ?_⟩
  change 2 ^ 1 • x.toAdd = 0
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk'_surjective (multiples A 1) x.toAdd
  rw [← hy, ← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨y, rfl⟩

/-- The exponent of the elementary abelian group 2ⁿA / 2ⁿ⁺¹A in its
cardinality formula. -/
noncomputable def slope (n : ℕ) : ℕ := Nat.log 2 (liftKernel A n).index

theorem index_eq_pow_slope (h : Finite (A ⧸ multiples A 1)) (n : ℕ) :
    (liftKernel A n).index = 2 ^ slope A n := by
  obtain ⟨e, he⟩ := card_mod_two_pow A h
  have hd := AddSubgroup.index_dvd_of_le (two_le_kernel A n)
  rw [he, Nat.dvd_prime_pow Nat.prime_two] at hd
  obtain ⟨r, _, hr⟩ := hd
  simp [slope, hr, Nat.log_pow]

theorem slope_antitone (h : Finite (A ⧸ multiples A 1)) : Antitone (slope A) := by
  intro m n hmn
  apply Nat.log_mono_right
  apply Nat.le_of_dvd
  · rw [index_eq_pow_slope A h m]
    positivity
  · exact AddSubgroup.index_dvd_of_le (liftKernel_mono A hmn)

theorem exact_factor (h : Finite (A ⧸ multiples A 1)) (n : ℕ) :
    D A (n + 1) = D A n * 2 ^ slope A n := by
  rw [card_succ, index_eq_pow_slope A h]

private lemma D_zero : D A 0 = 1 := by
  have ht : multiples A 0 = ⊤ := by
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    exact ⟨x, by change 2 ^ 0 • x = x; simp⟩
  change (multiples A 0).index = 1
  rw [ht, AddSubgroup.index_top]

/-- An exact integral growth law for every layer. -/
theorem D_eq_pow_sum (h : Finite (A ⧸ multiples A 1)) (n : ℕ) :
    D A n = 2 ^ (∑ j ∈ Finset.range n, slope A j) := by
  induction n with
  | zero => simp [D_zero]
  | succ n ih => rw [exact_factor A h, ih, Finset.sum_range_succ, pow_add]

/-- A single finite quotient suffices for eventual affine growth of the
base-two logarithm of all quotient cardinals. -/
theorem eventually_affine_exponent (h : Finite (A ⧸ multiples A 1)) :
    ∃ N a c : ℕ, (∀ n ≥ N, slope A n = a) ∧
      ∀ n ≥ N, D A n = 2 ^ (a * n + c) := by
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty (slope A))
  have tail (n : ℕ) (hn : N ≤ n) : slope A n = slope A N := by
    apply le_antisymm (slope_antitone A h hn)
    rw [hN]
    exact Nat.sInf_le ⟨n, rfl⟩
  let e := ∑ j ∈ Finset.range N, slope A j
  have hle : slope A N * N ≤ e := by
    calc
      _ = ∑ _j ∈ Finset.range N, slope A N := by simp [mul_comm]
      _ ≤ e := Finset.sum_le_sum fun j hj ↦ slope_antitone A h (Finset.mem_range.mp hj).le
  refine ⟨N, slope A N, e - slope A N * N, tail, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [D_eq_pow_sum A h]
    change 2 ^ e = 2 ^ (slope A N * N + (e - slope A N * N))
    rw [Nat.add_sub_of_le hle]
  | succ n hn ih =>
    rw [exact_factor A h, ih, tail n hn, ← pow_add, Nat.mul_succ]
    congr 1
    omega

end BSDWeakDescentGrowth

/- Exact growth of the 2-power torsion layers of an additive abelian group.
The single-small-layer finiteness criterion was independently reported on the
weakBSD.R1.H2 board in note 485977. Here the descending image subgroups supply
all growth factors and identify the eventual growth rate. -/

namespace BSDDyadicGrowth

variable (A : Type*) [AddCommGroup A]

def layer (n : ℕ) : AddSubgroup A := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker

def topMap (n : ℕ) : layer A (n + 1) →+ A :=
  (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (layer A (n + 1)).subtype

/-- The order-two elements divisible by 2ⁿ. -/
def imageLayer (n : ℕ) : AddSubgroup A := (topMap A n).range

theorem mem_imageLayer_iff (n : ℕ) (x : A) :
    x ∈ imageLayer A n ↔ 2 • x = 0 ∧ ∃ y : A, 2 ^ n • y = x := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, y.val, rfl⟩
    change 2 • 2 ^ n • y.val = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  · rintro ⟨hx, y, rfl⟩
    refine ⟨⟨y, ?_⟩, rfl⟩
    change 2 ^ (n + 1) • y = 0
    rwa [pow_succ', mul_smul]

theorem imageLayer_antitone : Antitone (imageLayer A) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨hx, y, hy⟩ := (mem_imageLayer_iff A (n + 1) x).mp hx
  exact (mem_imageLayer_iff A n x).mpr ⟨hx, 2 • y, by rwa [← mul_smul, ← pow_succ]⟩

private lemma image_finite (h : Finite (layer A 1)) (n : ℕ) : Finite (imageLayer A n) := by
  have hle : imageLayer A n ≤ layer A 1 := fun x hx ↦ by
    change 2 ^ 1 • x = 0
    simpa only [pow_one] using ((mem_imageLayer_iff A n x).mp hx).1
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective hle)

/-- The kernel is the preceding layer and the range is the exact growth factor. -/
theorem card_succ (n : ℕ) :
    Nat.card (layer A (n + 1)) = Nat.card (layer A n) * Nat.card (imageLayer A n) := by
  let f := topMap A n
  let e : f.ker ≃ layer A n := {
    toFun x := ⟨x.val.val, x.property⟩
    invFun x := ⟨⟨x.val, by
      change 2 ^ (n + 1) • x.val = 0
      rw [pow_succ', mul_smul, (show 2 ^ n • x.val = 0 from x.property), smul_zero]⟩, x.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← f.ker.card_mul_index, Nat.card_congr e, AddSubgroup.index_ker]
  rfl

theorem image_card_pow_two (h : Finite (layer A 1)) (n : ℕ) :
    ∃ r : ℕ, Nat.card (imageLayer A n) = 2 ^ r := by
  have := image_finite A h n
  change ∃ r : ℕ, Nat.card (Multiplicative (imageLayer A n)) = 2 ^ r
  apply IsPGroup.exists_card_eq
  rw [isPGroup_iff_pow_pow_eq_one]
  intro x
  refine ⟨1, ?_⟩
  change 2 ^ 1 • x.toAdd = 0
  apply Subtype.ext
  change 2 ^ 1 • x.toAdd.val = 0
  simpa only [pow_one] using ((mem_imageLayer_iff A n x.toAdd.val).mp x.toAdd.property).1

/-- The images themselves stabilize. The index where the minimum is first
attained suffices; a single equality of adjacent images would not suffice. -/
theorem eventually_constant_image (h : Finite (layer A 1)) :
    ∃ N : ℕ, ∀ n ≥ N, imageLayer A n = imageLayer A N := by
  let q (n : ℕ) := Nat.card (imageLayer A n)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty q)
  refine ⟨N, fun n hn ↦ ?_⟩
  have := image_finite A h N
  apply AddSubgroup.eq_of_le_of_card_ge (imageLayer_antitone A hn)
  change q N ≤ q n
  rw [hN]
  exact Nat.sInf_le ⟨n, rfl⟩

/-- The canonical subgroup of order-two elements divisible by all powers of two. -/
def persistent : AddSubgroup A := ⨅ n, imageLayer A n

theorem mem_persistent_iff (x : A) : x ∈ persistent A ↔
    2 • x = 0 ∧ ∀ n : ℕ, ∃ y : A, 2 ^ n • y = x := by
  change x ∈ ⨅ n, imageLayer A n ↔ _
  simp only [AddSubgroup.mem_iInf, mem_imageLayer_iff]
  exact ⟨fun h ↦ ⟨(h 0).1, fun n ↦ (h n).2⟩, fun h n ↦ ⟨h.1, h.2 n⟩⟩

theorem eventually_persistent (h : Finite (layer A 1)) :
    ∃ N : ℕ, ∀ n ≥ N, imageLayer A n = persistent A := by
  obtain ⟨N, hN⟩ := eventually_constant_image A h
  refine ⟨N, fun n hn ↦ le_antisymm (le_iInf fun m ↦ ?_) (iInf_le _ _)⟩
  rcases le_total m n with hmn | hnm
  · exact imageLayer_antitone A hmn
  · rw [hN n hn, hN m (hn.trans hnm)]

/-- Every large-layer cardinal has an exact geometric formula. Its common
ratio is the cardinal of the canonical subgroup of infinitely divisible
order-two elements, hence a power of two. -/
theorem eventually_geometric (h : Finite (layer A 1)) :
    ∃ N r : ℕ, Nat.card (persistent A) = 2 ^ r ∧
      ∀ j : ℕ, Nat.card (layer A (N + j)) = Nat.card (layer A N) * (2 ^ r) ^ j := by
  obtain ⟨N, hN⟩ := eventually_persistent A h
  obtain ⟨r, hr⟩ := image_card_pow_two A h N
  rw [hN N le_rfl] at hr
  refine ⟨N, r, hr, ?_⟩
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, card_succ, hN _ (Nat.le_add_right N j), hr, ih, pow_succ, mul_assoc]

private lemma card_layer_zero : Nat.card (layer A 0) = 1 := by
  have : Subsingleton (layer A 0) := ⟨fun x y ↦ by
    apply Subtype.ext
    have hx : x.val = 0 := by simpa using (show 2 ^ 0 • x.val = 0 from x.property)
    have hy : y.val = 0 := by simpa using (show 2 ^ 0 • y.val = 0 from y.property)
    exact hx.trans hy.symm⟩
  exact Nat.card_unique

private lemma card_layer_pow_two (h : Finite (layer A 1)) (n : ℕ) :
    ∃ e : ℕ, Nat.card (layer A n) = 2 ^ e := by
  induction n with
  | zero => exact ⟨0, card_layer_zero A⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨r, hr⟩ := image_card_pow_two A h n
    exact ⟨e + r, by rw [card_succ, he, hr, pow_add]⟩

/-- The eventual ratio already gives a lower bound at every finite layer. -/
theorem persistent_power_le (h : Finite (layer A 1)) (n : ℕ) :
    Nat.card (persistent A) ^ n ≤ Nat.card (layer A n) := by
  induction n with
  | zero => simp [card_layer_zero]
  | succ n ih =>
    have := image_finite A h n
    have hle : persistent A ≤ imageLayer A n := iInf_le _ _
    rw [pow_succ, card_succ]
    exact Nat.mul_le_mul ih (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hle))

/-- The base-two logarithm of the layer size is eventually affine, with a
nonnegative integer offset and slope determined by the persistent image. -/
theorem eventually_affine_exponent (h : Finite (layer A 1)) :
    ∃ N r c : ℕ, Nat.card (persistent A) = 2 ^ r ∧
      ∀ n ≥ N, Nat.card (layer A n) = 2 ^ (r * n + c) := by
  obtain ⟨N, r, hr, hg⟩ := eventually_geometric A h
  obtain ⟨e, he⟩ := card_layer_pow_two A h N
  have hle := persistent_power_le A h N
  rw [hr, ← pow_mul, he] at hle
  have hex : r * N ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  refine ⟨N, r, e - r * N, hr, fun n hn ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hg, he, ← pow_mul, ← pow_add, Nat.mul_add]
  congr 1
  omega

end BSDDyadicGrowth

/- A first-level descent bound, exact growth of finite abelian quotients,
and a coarse comparison on a sequence of real arguments near the center.
The analytic input only compares two adjacent samples to within a fixed
factor. It never specifies a derivative, a rank or a vanishing order.

The rational descent product is due to @carterleffen's parent reduction.
@ilpoli's note 484478 identifies its algebraic slope under finite generation.
The algebraic step here only assumes finiteness of the first two layers.
The sampling criterion is an independent use of local meromorphic factorization. -/

namespace BSDSampledComparison

open Filter Set
open scoped Topology

/-- Finite first descent groups suffice for eventual exact power-of-two growth,
even if A is infinitely generated and B has an infinite divisible subgroup. -/
def H1 : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B],
    Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range) →
    Finite {x : B // (2 : ℕ) • x = 0} →
    let T (n : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∃ a N : ℕ, ∀ n ≥ N, T n ≠ 0 ∧ T (n+1) = 2 ^ a * T n

/-- Only the index of the doubles of rational points and the number of
order-dividing-two classes in Sha are needed as arithmetic finiteness inputs. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- At arbitrarily small pairs of dyadic distances from the center, the product
of the arithmetic and analytic growth factors falls between 3/4 and 3/2. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let T (n : ℕ) :=
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    let z (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      ∃ᶠ n in atTop, ((T (n+1) : ℝ) / (T n : ℝ)) * (‖L (z (n+1))‖ / ‖L (z n)‖) ∈
        Icc (3/4 : ℝ) (3/2)

private theorem sample_tendsto : Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝[≠] (1 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun n : ℕ ↦ (2 : ℂ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    change Tendsto (fun n : ℕ ↦ 1 + (2 : ℂ)⁻¹ ^ n) atTop (𝓝 1)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add h
  · exact Eventually.of_forall fun n ↦ by simp

/-- For a germ of order m, the ratio of the norms of successive dyadic
samples tends to 2^(-m), including when the germ has a pole. -/
theorem tendsto_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) {m : ℤ}
    (hm : meromorphicOrderAt f 1 = m) :
    Tendsto (fun n ↦ ‖f (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖)
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ m)) := by
  let sample (n : ℕ) : ℂ := 1 + (2 : ℂ)⁻¹ ^ n
  obtain ⟨g, hg, hne, he⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hm
  have ht := sample_tendsto
  have ht' := ht.comp (tendsto_add_atTop_nat 1)
  have hg₀ : Tendsto (fun n ↦ ‖g (sample n)‖) atTop (𝓝 ‖g 1‖) :=
    (hg.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).norm
  have hg₁ : Tendsto (fun n ↦ ‖g (sample (n+1))‖) atTop (𝓝 ‖g 1‖) :=
    hg₀.comp (tendsto_add_atTop_nat 1)
  have hr := (hg₁.div hg₀ (norm_ne_zero_iff.mpr hne)).const_mul ((2 : ℝ)⁻¹ ^ m)
  rw [div_self (norm_ne_zero_iff.mpr hne), mul_one] at hr
  apply hr.congr'
  filter_upwards [ht.eventually he, ht'.eventually he] with n hn hn₁
  change f (sample n) = (sample n - 1) ^ m • g (sample n) at hn
  change f (sample (n + 1)) = (sample (n+1) - 1) ^ m • g (sample (n+1)) at hn₁
  change (2 : ℝ)⁻¹ ^ m * (‖g (sample (n+1))‖ / ‖g (sample n)‖) =
    ‖f (sample (n+1))‖ / ‖f (sample n)‖
  rw [hn₁, hn]
  have hdist (i : ℕ) : ‖sample i - 1‖ = (2 : ℝ)⁻¹ ^ i := by
    simp [sample]
  simp only [smul_eq_mul, norm_mul, norm_zpow, hdist, pow_succ, mul_zpow]
  have hnon : ((2 : ℝ)⁻¹ ^ n) ^ m ≠ 0 := by positivity
  rw [mul_assoc, mul_div_mul_left _ _ hnon]
  ring

/-- It suffices for the normalized ratio to belong to this interval at
arbitrarily large indices. No assumed value for the leading coefficient
or derivative at the central point enters the criterion. -/
theorem order_of_coarse_ratio {f : ℂ → ℂ} (hf : MeromorphicAt f 1) (a : ℕ)
    (h : ∃ᶠ n in atTop, (2 : ℝ) ^ a * (‖f (1 + (2 : ℂ)⁻¹ ^ (n+1))‖ / ‖f (1 + (2 : ℂ)⁻¹ ^ n)‖) ∈
      Icc (3/4 : ℝ) (3/2)) : meromorphicOrderAt f 1 = a := by
  have hfinite : meromorphicOrderAt f 1 ≠ ⊤ := by
    intro hz
    obtain ⟨n, hzero, hn⟩ :=
      (h.and_eventually (sample_tendsto.eventually (meromorphicOrderAt_eq_top_iff.mp hz))).exists
    rw [hn] at hzero
    norm_num at hzero
  let m := (meromorphicOrderAt f 1).untop₀
  have hm : meromorphicOrderAt f 1 = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hfinite).symm
  have hlim := (tendsto_ratio hf hm).const_mul ((2 : ℝ)^a)
  have hband := isClosed_Icc.mem_of_frequently_of_tendsto h hlim
  have hpow : (2 : ℝ) ^ ((a : ℤ) - m) ∈ Icc (3/4 : ℝ) (3/2) := by
    simpa [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv] using hband
  have hd : (a : ℤ) - m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have hu := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (a : ℤ) - m ≤ -1 by omega)
      norm_num at hu
      linarith [hpow.1]
    · have hl := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 : ℤ) ≤ a - m by omega)
      norm_num at hl
      linarith [hpow.2]
  have he : m = (a : ℤ) := by omega
  simpa [he] using hm


theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro hg ha hc E hE
  let T (n : ℕ) :=
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  obtain ⟨hA, hB⟩ := ha E
  obtain ⟨a, N, hgrowth⟩ := hg E.Point E.tateShafarevich hA hB
  change ∀ n ≥ N, T n ≠ 0 ∧ T (n+1) = 2 ^ a * T n at hgrowth
  obtain ⟨L, hL, hcmp⟩ := hc E
  refine ⟨L, a, hL, order_of_coarse_ratio (hL.1 1) a ?_, N, hgrowth⟩
  apply (hcmp.and_eventually (eventually_ge_atTop N)).mono
  rintro n ⟨hn, hN⟩
  obtain ⟨hpos, heq⟩ := hgrowth n hN
  change ((T (n+1) : ℝ) / (T n : ℝ)) * _ ∈ _ at hn
  have hw : (T (n+1) : ℝ) / (T n : ℝ) = (2 : ℝ) ^ a := by
    rw [heq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hpos)
  rwa [hw] at hn


/-- The exact eventual growth of both factors follows from the two finite first layers. -/
theorem weak_descent_growth : H1 := by
  intro A B hAgroup hBgroup hAqu hBtors
  obtain ⟨M, a, c, _, hM⟩ := BSDWeakDescentGrowth.eventually_affine_exponent A
    (show Finite (A ⧸ BSDWeakDescentGrowth.multiples A 1) by simpa [BSDWeakDescentGrowth.multiples] using hAqu)
  obtain ⟨N, b, d, _, hN⟩ := BSDDyadicGrowth.eventually_affine_exponent B
    (show Finite (BSDDyadicGrowth.layer B 1) by
      change Finite {x : B // 2 ^ 1 • x = 0}; simpa using hBtors)
  let T (n : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
    Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
  have eqn (n : ℕ) (hn : max M N ≤ n) : T n = 2 ^ ((a+b)*n+(c+d)) := by
    change BSDWeakDescentGrowth.D A n * Nat.card (BSDDyadicGrowth.layer B n) = _
    rw [hM n ((le_max_left _ _).trans hn), hN n ((le_max_right _ _).trans hn), ← pow_add]
    congr 1
    ring
  refine ⟨a+b, max M N, fun n hn ↦ ?_⟩
  change T n ≠ 0 ∧ T (n+1) = 2^(a+b)*T n
  rw [eqn n hn, eqn (n+1) (hn.trans (Nat.le_succ n)), ← pow_add]
  constructor
  · positivity
  · congr 1
    ring

/-- Finite first descent plus a fixed-error adjacent-sample comparison imply the
registered rational analytic comparison, with the exponent determined uniquely. -/
theorem exact_comparison (hfin : H2) (hsample : H3) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 :=
  main weak_descent_growth hfin hsample

end BSDSampledComparison
