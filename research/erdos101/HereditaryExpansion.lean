import DyadicSamples

/-! A denominator-free hereditary power saving at every fixed positive dyadic density.
The discrete choice of list length preserves a saving of order δ²/log(2/δ). -/
namespace HereditaryExpansion
open Finset PopularDyadic DyadicSamples EuclideanGeometry
open scoped Classical
noncomputable section

private theorem absorb (s d q w m r j : ℕ) (hq : 0<q) (hw : 0<w)
    (hs : 2*s ≤ w^j)
    (h : (s:ℝ)^m*(1/q)^j ≤ (d:ℝ)^r + (s:ℝ)^(m+1)*(1/(q*w))^j) :
    s^m ≤ 2*d^r*q^j := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hscale : (s:ℝ)^m ≤ (d:ℝ)^r*q^j + (s:ℝ)^(m+1)/(w:ℝ)^j := calc
    _ = ((s:ℝ)^m*(1/q)^j)*(q:ℝ)^j := by rw [mul_assoc,←mul_pow]; simp [hq'.ne']
    _ ≤ ((d:ℝ)^r+(s:ℝ)^(m+1)*(1/(q*w))^j)*(q:ℝ)^j := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [div_pow,one_pow,mul_pow]; field_simp
  have hs' : 2*(s:ℝ) ≤ (w:ℝ)^j := by exact_mod_cast hs
  have hsmall : (s:ℝ)^(m+1)/(w:ℝ)^j ≤ (s:ℝ)^m/2 := by
    apply (div_le_iff₀ (pow_pos hw' j)).mpr
    have hi := mul_le_mul_of_nonneg_left hs' (pow_nonneg (Nat.cast_nonneg s) m)
    rw [pow_succ]
    linarith
  have out : (s:ℝ)^m ≤ 2*(d:ℝ)^r*(q:ℝ)^j := by linarith
  exact_mod_cast out

/-- An elementary choice of k and cancellation of the denominator of the exponent. -/
private theorem choose_length (s d b r : ℕ) (hs : 0<s)
    (h : ∀ k : ℕ, 2*s ≤ (2^(b+1))^(k*(r+1)) →
      s^(r+1) ≤ 2*d^r*(2^b)^(k*(r+1))) :
    s^(r*(b+1)+1) ≤ 2^(b+1)*(2*(2^(b+1))^(r+1))^b*d^(r*(b+1)) := by
  let B := (2^(b+1))^(r+1)
  have hB : 1<B := one_lt_pow₀ (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega)) (by omega)
  let k := Nat.log B (2*s)+1
  let j := k*(r+1)
  have he : (2^(b+1))^j = B^k := by dsimp only [B,j]; rw [Nat.mul_comm k (r+1),pow_mul]
  have hl : 2*s ≤ (2^(b+1))^j := by rw [he]; exact (Nat.lt_pow_succ_log_self hB _).le
  have hu : (2^(b+1))^j ≤ 2*s*B := by
    rw [he,show k=Nat.log B (2*s)+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (by positivity))
  have hcut := h k hl
  have hex : ((2^b)^j)^(b+1) = ((2^(b+1))^j)^b := by
    simp only [←pow_mul]
    apply congrArg (fun u : ℕ => 2^u)
    ring
  apply le_of_mul_le_mul_right (a := s^b) _ (pow_pos hs _)
  calc
    _ = (s^(r+1))^(b+1) := by rw [←pow_add,←pow_mul]; congr 1; ring
    _ ≤ (2*d^r*(2^b)^j)^(b+1) := Nat.pow_le_pow_left hcut _
    _ = 2^(b+1)*(d^r)^(b+1)*((2^(b+1))^j)^b := by rw [mul_pow,mul_pow,hex]
    _ ≤ 2^(b+1)*(d^r)^(b+1)*(2*s*B)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    _ = _ := by simp only [mul_pow,←pow_mul,B]; ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Explicit, uniform in every subset S at density 2⁻ᵇ. Whenever r+1≥3·4ᵇ, the
ratio between the two cardinality exponents is 1+1/(r(b+1)), for positive r. -/
theorem hereditary_power (A B S : Finset V) (n b r : ℕ) (hn : 0<n)
    (hA : A.card ≤ n) (hB : B.card ≤ n)
    (cap : ∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4)
    (hm : 3*(2^b)^2 ≤ r+1)
    (hpop : ∀ v ∈ S, n ≤ 2^b*(row A B v).card) :
    S.card^(r*(b+1)+1) ≤ 2^(b+1)*(2*(2^(b+1))^(r+1))^b*
      (doubledDifferences S).card^(r*(b+1)) := by
  by_cases hS : S.card = 0
  · simp [hS]
  apply choose_length S.card (doubledDifferences S).card b r (Nat.pos_of_ne_zero hS)
  intro k hcut
  let q : ℕ := 2^b
  let w : ℕ := 2^(b+1)
  let m := r+1
  let j := k*m
  have hq : 0<q := by dsimp [q]; positivity
  have hw : 0<w := by dsimp [w]; positivity
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hm' : (0:ℝ) < m := by dsimp [m]; positivity
  have pop (v : V) (hv : v∈S) : (1/(q:ℝ))*n ≤ (row A B v).card := by
    have hh : (n:ℝ) ≤ (q:ℝ)*(row A B v).card := by exact_mod_cast hpop v hv
    rw [one_div,inv_mul_eq_div]
    exact (div_le_iff₀ hq').mpr (by simpa only [mul_comm] using hh)
  have hgeom := hereditary_finite A B S n r k hn hA hB cap (1/q) (by positivity) pop
  apply absorb _ _ q w m r j hq hw hcut
  apply hgeom.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply (div_le_div_iff₀ (by positivity) (mul_pos hq' hw')).mpr
  have hwm : (w:ℝ)=2*q := by dsimp [w,q]; simp [pow_succ,mul_comm]
  have he : 3*(q:ℝ)^2 ≤ m := by exact_mod_cast hm
  change (3:ℝ)*((q:ℝ)*w) ≤ 1*(2*(m:ℝ))
  rw [hwm]
  nlinarith

/-- Every fixed positive real density admits a uniform positive rational power saving.
This integer form includes S empty or singleton, with no large-n threshold. -/
theorem all_densities (δ : ℝ) (hδ : 0 < δ) :
    ∃ e C : ℕ, 0 < e ∧ ∀ (A B S : Finset V) (n : ℕ), 0 < n → A.card ≤ n → B.card ≤ n →
      (∀ x y : V, (B.filter fun z => z ∈ line[ℝ,x,y]).card ≤ 4) →
      (∀ v ∈ S, δ*n ≤ (row A B v).card) →
      S.card^(e+1) ≤ C*(doubledDifferences S).card^e := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/δ)
  let q : ℕ := 2^b
  let r := 3*q^2
  have hq : 0 < q := by dsimp [q]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hbq : (b:ℝ) ≤ q := by exact_mod_cast (Nat.lt_two_pow_self : b < 2^b).le
  have hdq : 1 ≤ (q:ℝ)*δ := (div_le_iff₀ hδ).mp (hb.le.trans hbq)
  refine ⟨r*(b+1),2^(b+1)*(2*(2^(b+1))^(r+1))^b,by positivity,?_⟩
  intro A B S n hn hA hB hcap hpop
  apply hereditary_power A B S n b r hn hA hB hcap (by change r≤r+1; omega)
  intro v hv
  have h : (n:ℝ) ≤ (q:ℝ)*(row A B v).card := calc
    _ = 1*(n:ℝ) := by simp
    _ ≤ ((q:ℝ)*δ)*n := mul_le_mul_of_nonneg_right hdq (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpop v hv) (Nat.cast_nonneg _)
  exact_mod_cast h

/-- The cap exactly as stated in Erdős 101. The elementary conversion from the cap
to a bound on line traces follows @barislabs's note #189753. -/
theorem erdos101_all_densities (δ : ℝ) (hδ : 0 < δ) :
    ∃ e C : ℕ, 0 < e ∧ ∀ (A B S : Finset ℝ²) (n : ℕ), 0 < n → A.card ≤ n → B.card ≤ n →
      EuclideanGeometry.NonCollinearFor 5 (B : Set ℝ²) →
      (∀ v ∈ S, δ*n ≤ (row A B v).card) →
      S.card^(e+1) ≤ C*(doubledDifferences S).card^e := by
  obtain ⟨e,C,he,h⟩ := all_densities (V:=ℝ²) δ hδ
  refine ⟨e,C,he,?_⟩
  intro A B S n hn hA hB hcap hpop
  apply h A B S n hn hA hB _ hpop
  intro a b
  by_contra! hlarge
  obtain ⟨U,hs,hfive⟩ := exists_subset_card_eq (show 5 ≤ (B.filter fun x => x∈line[ℝ,a,b]).card by omega)
  apply hcap (U : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..))) U.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨t,ht.symm⟩

/-- info: 'HereditaryExpansion.hereditary_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hereditary_power

/-- info: 'HereditaryExpansion.all_densities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_densities

/-- info: 'HereditaryExpansion.erdos101_all_densities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos101_all_densities

end
end HereditaryExpansion
