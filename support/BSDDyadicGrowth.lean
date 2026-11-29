import Mathlib

/-! Exact growth of the 2-power torsion layers of an additive abelian group.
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
