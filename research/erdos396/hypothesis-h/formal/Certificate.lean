import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

/-!
A polynomial certificate for aligned descending binomial windows.
The sparse power pencil follows the construction in Lemma 2.2 of A. Balog
and T. D. Wooley, On strings of consecutive integers with no large prime factors
(https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf).

Each site splits into cyclotomic factors. A different auxiliary prime for each
factor guarantees a nonzero monic-quotient residue. A square root of minus one
and a Chinese remainder argument place this residue in the upper half after
normalization. Taylor lifting supplies the required fixed-prime carries.
Monic polynomial division controls the error uniformly for the remaining
normalized factors, including when their values are composite. The parent
reduction separately assumes Schinzel’s Hypothesis H to obtain prime values.
-/

section ExponentSupplySource
open Finset
namespace Erdos396.CyclotomicSupply

/-- Finite sets of distinct primes above a prescribed threshold have arbitrarily
large reciprocal mass. -/
theorem large_prime_reciprocals (A : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ A < p) ∧ B < ∑ p ∈ S, (1:ℝ)/p := by
  classical
  let f : ℕ → ℝ := Set.indicator {n : ℕ | n.Prime} (fun n => (1:ℝ)/n)
  have hf : ∀ n, 0 ≤ f n := fun n => by
    simp only [f,Set.indicator_apply]
    split <;> positivity
  have abundant : ∃ U : Finset ℕ,
      B + ∑ n ∈ range (A+1), f n < ∑ n ∈ U, f n := by
    by_contra! h
    exact not_summable_one_div_on_primes (summable_of_sum_le hf h)
  obtain ⟨U,hU⟩ := abundant
  let V := U \ range (A+1)
  let S := V.filter Nat.Prime
  refine ⟨S, ?_, ?_⟩
  · intro p hp
    obtain ⟨hv, hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, by have := (mem_sdiff.mp hv).2; simpa using this⟩
  · have hcover : U ⊆ (range (A+1)) ∪ V := by
      intro p hp
      by_cases h : p ∈ range (A+1)
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
    have hsum := sum_le_sum_of_subset_of_nonneg hcover (fun i _ _ => hf i)
    have hd : Disjoint (range (A+1)) V := disjoint_left.mpr fun p hp hv => (mem_sdiff.mp hv).2 hp
    rw [sum_union hd] at hsum
    have eq : ∑ n ∈ S, (1:ℝ)/n = ∑ n ∈ V, f n := by
      simp [S,f,sum_filter,Set.indicator_apply]
    rw [eq]
    linarith

/-- Euler's product dominates one plus the sum of the prime reciprocals. -/
theorem reciprocal_totient_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 + ∑ p ∈ S, (1:ℝ)/p ≤
      ((∏ p ∈ S, p : ℕ) : ℝ) / (Nat.totient (∏ p ∈ S, p) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hprime := hS p (mem_insert_self _ _)
    have hq : ∀ q ∈ S, q.Prime := fun q h => hS q (mem_insert_of_mem h)
    have hcop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q h =>
      (Nat.coprime_primes hprime (hq q h)).mpr (fun he => hp (he ▸ h))
    have hpos : 0 < ∏ q ∈ S, q := Finset.prod_pos (fun q h => (hq q h).pos)
    have hφ : (0:ℝ) < (Nat.totient (∏ q ∈ S, q) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hpos
    have hp' : (1:ℝ)<p := by exact_mod_cast hprime.one_lt
    have hp'' : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by
      rw [Nat.cast_sub hprime.one_lt.le]; norm_num
    have hsum : 0 ≤ ∑ q ∈ S, (1:ℝ)/q := sum_nonneg fun _ _ => by positivity
    have hh := ih hq
    rw [sum_insert hp,prod_insert hp,Nat.totient_mul hcop,Nat.totient_prime hprime,
        Nat.cast_mul,Nat.cast_mul,hp'']
    have hratio : 1 ≤ (↑(∏ q ∈ S, q : ℕ) : ℝ)/(Nat.totient (∏ q ∈ S, q) : ℝ) := by linarith
    have hrec : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) := by gcongr; linarith
    have hlin : 1/(p:ℝ) ≤ (↑(∏ q ∈ S, q : ℕ) : ℝ)/(Nat.totient (∏ q ∈ S, q) : ℝ) / ((p:ℝ)-1) := by
      exact hrec.trans (div_le_div_of_nonneg_right hratio (by linarith))
    calc
      _ ≤ (↑(∏ q ∈ S, q : ℕ) : ℝ)/(Nat.totient (∏ q ∈ S, q) : ℝ) +
            (↑(∏ q ∈ S, q : ℕ) : ℝ)/(Nat.totient (∏ q ∈ S, q) : ℝ) / ((p:ℝ)-1) := by linarith
      _ = _ := by field_simp [ne_of_gt hφ, ne_of_gt (sub_pos.mpr hp')]; ring

theorem prime_set_product_squarefree {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hprime := h p (mem_insert_self _ _)
    have hq : ∀ q ∈ S, q.Prime := fun q hx => h q (mem_insert_of_mem hx)
    rw [prod_insert hp,Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right (fun q hx =>
      (Nat.coprime_primes hprime (hq q hx)).mpr (fun he => hp (he ▸ hx))), ?_, ih hq⟩
    exact hprime.squarefree

/-- One fresh exponent with any required lower bound on its degree ratio. -/
theorem fresh_exponent (m b : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, Odd n ∧ Squarefree n ∧ m.Coprime n ∧ b*n.totient < n := by
  classical
  obtain ⟨S,hS,hlarge⟩ := large_prime_reciprocals (max m 2) (b:ℝ)
  let n := ∏ p ∈ S, p
  have primes := fun p hp => (hS p hp).1
  have positive : 0 < n := prod_pos (fun p hp => (primes p hp).pos)
  have hcop : m.Coprime n := Nat.Coprime.prod_right fun p hp =>
    ((primes p hp).coprime_iff_not_dvd.mpr (fun h =>
      (not_lt_of_ge (Nat.le_of_dvd hm h)) (lt_of_le_of_lt (le_max_left _ _) (hS p hp).2))).symm
  have hodd : (2:ℕ).Coprime n := Nat.Coprime.prod_right fun p hp =>
    (Nat.coprime_primes Nat.prime_two (primes p hp)).mpr
      (ne_of_lt (lt_of_le_of_lt (le_max_right _ _) (hS p hp).2))
  have hbound := reciprocal_totient_bound S primes
  change 1 + ∑ p ∈ S, (1:ℝ)/p ≤ (n:ℝ)/(n.totient:ℝ) at hbound
  have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr positive
  have hlt : (b:ℝ) < (n:ℝ)/(n.totient:ℝ) := by linarith
  exact ⟨n,hodd.odd_of_left,prime_set_product_squarefree primes,hcop, by exact_mod_cast (lt_div_iff₀ hφ).mp hlt⟩

/-- Simultaneous independent power exponents at arbitrary width. -/
theorem exponent_family (L b : ℕ) :
    ∃ g : Fin L → ℕ, (∀ i, Odd (g i) ∧ Squarefree (g i) ∧ b*(g i).totient < g i) ∧
      Pairwise (fun i j => (g i).Coprime (g j)) := by
  induction L with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨g, hg, hcop⟩ := ih
    let D := ∏ i, g i
    have hD : 0 < D := prod_pos (fun i _ => (hg i).2.1.ne_zero.bot_lt)
    obtain ⟨a, ha, hsq, hda, hφ⟩ := fresh_exponent D b hD
    have each (i : Fin L) : (g i).Coprime a :=
      Nat.Coprime.of_dvd_left (Finset.dvd_prod_of_mem g (mem_univ i)) hda
    refine ⟨Fin.cons a g,Fin.cases ⟨ha,hsq,hφ⟩ (fun i => by simpa using hg i),?_⟩
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · next j => exact fun _ => (each j).symm
    · next i => exact fun _ => each i
    · next i j => exact fun hij => hcop (fun h => hij (congrArg Fin.succ h))


end Erdos396.CyclotomicSupply
end ExponentSupplySource

section SimultaneousPowersSource
open Finset
namespace Erdos396.CyclotomicSupply

/-- Each CRT exponent is one on its own site and zero on every other site.
Its diagonal quotient stays coprime to the product of the other exponents. -/
theorem exponent_coefficients {L : ℕ} (g : Fin L → ℕ)
    (hpos : ∀ i, 0<g i) (hcop : Pairwise (fun i j => (g i).Coprime (g j))) :
    ∃ e : Fin L → ℕ, (∀ i, 0<e i) ∧
      (∀ i j, e j ≡ (if j=i then 1 else 0) [MOD g i]) ∧
      (∀ i, (∏ j ∈ univ.erase i, g j).Coprime ((e i-1)/g i)) := by
  classical
  let m (i : Fin L) := ∏ j ∈ univ.erase i, g j
  have hm (i : Fin L) : 0 < m i := Finset.prod_pos fun j _ => hpos j
  have hgm (i : Fin L) : (g i).Coprime (m i) := Nat.Coprime.prod_right fun j h =>
    hcop (Finset.ne_of_mem_erase h).symm
  let z (i : Fin L) := Nat.chineseRemainder (hgm i) 1 0
  let e (i : Fin L) := (z i).val + g i*m i
  have he (i : Fin L) : 0<e i := Nat.add_pos_right _ (Nat.mul_pos (hpos _) (hm _))
  have own (i : Fin L) : e i ≡ 1 [MOD g i] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans (z i).property.1
  have other (i : Fin L) : m i ∣ e i := Nat.modEq_zero_iff_dvd.mp
    ((Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)).trans (z i).property.2)
  refine ⟨e,he,?_,?_⟩
  · intro i j
    by_cases eq : j=i
    · subst j; simpa using own i
    · simp only [if_neg eq]
      apply Nat.modEq_zero_iff_dvd.mpr
      exact (dvd_prod_of_mem g (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩)).trans (other j)
  · intro i
    apply Nat.Coprime.of_dvd_left (other i)
    apply Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd ((own i).symm.dvd'))
    exact (Nat.coprime_self_sub_right (show 1≤e i from he i)).mpr (Nat.coprime_one_right _)

/-- One common leading coefficient represents all the shifted sites as
prescribed powers, including the residues of every scaling constant. -/
theorem simultaneous_powers {L : ℕ} (g e a : Fin L → ℕ) (M : ℕ)
    (he : ∀ i, 0<e i) (ha : ∀ i, 0<a i)
    (hres : ∀ i j, e j ≡ (if j=i then 1 else 0) [MOD g i])
    (hunit : ∀ i, a i ≡ 1 [MOD M]) :
    ∃ A : ℕ, ∃ B : Fin L → ℕ, 0<A ∧ A≡1 [MOD M] ∧
      ∀ i, 0<B i ∧ B i≡1 [MOD M] ∧ A=a i*(B i)^(g i) ∧
        B i=∏ j, (a j)^((e j-(if j=i then 1 else 0))/g i) := by
  classical
  let v (i j : Fin L) := (e j - (if j=i then 1 else 0))/g i
  let A := ∏ j, (a j)^(e j)
  let B (i : Fin L) := ∏ j, (a j)^(v i j)
  have congr_prod (f : Fin L → ℕ) : (∏ j, (a j)^(f j)) ≡ 1 [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h (i : Fin L) : (a i : ZMod M) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hunit i)
    simp [Nat.cast_prod, Nat.cast_pow, h]
  refine ⟨A,B,prod_pos (fun j _ => pow_pos (ha j) _),congr_prod e,?_⟩
  intro i
  refine ⟨prod_pos (fun j _ => pow_pos (ha j) _),congr_prod (v i),?_,rfl⟩
  have hexp (j : Fin L) : (if j=i then 1 else 0)+v i j*g i = e j := by
    have hdiv := (hres i j).symm.dvd'
    dsimp [v]
    rw [Nat.div_mul_cancel hdiv]
    split <;> have := he j <;> omega
  change (∏ j, a j ^ e j) = a i * (∏ j, a j ^ v i j)^g i
  rw [← prod_pow]
  calc
    (∏ j, a j ^ e j) =
        ∏ j, (a j^(if j=i then 1 else 0)) * (a j^v i j)^g i := by
      apply prod_congr rfl
      intro j _
      rw [← pow_mul, ← pow_add, hexp]
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp

end Erdos396.CyclotomicSupply
end SimultaneousPowersSource

section PrivateSitesSource
open Finset
namespace Erdos396.CyclotomicSupply

/-- Distinct primes, one for each member of a finite indexing type,
large and equal to 1 in a prescribed modulus. -/
theorem labelled_primes (ι : Type*) [Fintype ι] (A q : ℕ) (hq : q ≠ 0) :
    ∃ p : ι → ℕ, Function.Injective p ∧ ∀ i, A < p i ∧ (p i).Prime ∧ p i ≡ 1 [MOD q] := by
  classical
  let S : Set ℕ := {p | A < p ∧ p.Prime ∧ p ≡ 1 [MOD q]}
  have hS : S.Infinite := Set.infinite_of_forall_exists_gt fun n => by
    obtain ⟨p,hp,hr,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (max n A) hq
      (Nat.coprime_one_left q)
    exact ⟨p,⟨lt_of_le_of_lt (le_max_right _ _) hp,hr,hc⟩,lt_of_le_of_lt (le_max_left _ _) hp⟩
  let f := hS.natEmbedding S
  let ids := Fintype.equivFin ι
  exact ⟨fun i => (f (ids i).val).val,
    Subtype.val_injective.comp (f.injective.comp (Fin.val_injective.comp ids.injective)),
    fun i => (f (ids i).val).property⟩

private theorem initial_residues {L M d : ℕ} (b : ℕ) (hM : 0<M) (hd : 0<d)
    (hMd : M.Coprime d) (p : Fin L → ℕ) (inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hbig : ∀ i, M*d < p i) :
    ∃ c : ℕ, 0<c ∧ c≡1 [MOD M] ∧ c≡M*b [MOD d] ∧
      ∀ i, c + M*(i.val+1) ≡ p i [MOD p i^2] := by
  classical
  let S := ∏ i, p i^2
  let res (i : Fin L) := ((p i : ZMod (p i^2))-M*(i.val+1)).val
  have hnot (i : Fin L) : p i^2 ≠ 0 := pow_ne_zero _ (hp i).ne_zero
  have hs : 0<S := prod_pos fun i _ => pow_pos (hp i).pos _
  have pair : Set.Pairwise (univ : Finset (Fin L)) (fun i j => (p i^2).Coprime (p j^2)) := by
    intro i _ j _ hij
    exact ((Nat.coprime_primes (hp i) (hp j)).mpr (inj.ne hij)).pow_left _ |>.pow_right _
  let rows := Nat.chineseRemainderOfFinset res (fun i => p i^2) univ (fun i _ => hnot i) pair
  have hcop : (M*d).Coprime S := Nat.Coprime.prod_right fun i _ =>
    (((hp i).coprime_iff_not_dvd.mpr fun h =>
      (not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos hM hd) h)) (hbig i)).symm).pow_right _
  let base := Nat.chineseRemainder hMd 1 (M*b)
  let z := Nat.chineseRemainder hcop base.val rows.val
  let c := z.val + (M*d)*S
  have hbase : c ≡ base.val [MOD M*d] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans z.property.1
  have hrows : c ≡ rows.val [MOD S] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)).trans z.property.2
  refine ⟨c, Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hM hd) hs),
    (hbase.of_dvd (dvd_mul_right _ _)).trans base.property.1,
    (hbase.of_dvd (dvd_mul_left _ _)).trans base.property.2, ?_⟩
  intro i
  let : NeZero (p i ^2) := ⟨hnot i⟩
  have hx := (hrows.of_dvd (dvd_prod_of_mem (fun j => p j^2) (mem_univ i))).trans
    (rows.property i (mem_univ i))
  have eq : (c : ZMod (p i^2)) = (p i)-M*(i.val+1) := by
    simpa [res] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [eq]
  ring

/-- The private prime occurs exactly once at the designated site and at no other site. -/
theorem private_sites (L M d b : ℕ) (hM : 0<M) (hd : 0<d) (hMd : M.Coprime d) :
    ∃ c : ℕ, ∃ p : Fin L → ℕ, 0<c ∧ c≡1 [MOD M] ∧ c≡M*b [MOD d] ∧
      ∀ i, (p i).Prime ∧ ∀ j, (c+M*(j.val+1)).factorization (p i) =
        (if j=i then 1 else 0) := by
  classical
  obtain ⟨p,inj,hp⟩ := labelled_primes (Fin L) (max (M*d) (L+1)) 1 one_ne_zero
  have hpr (i) := (hp i).2.1
  have hlarge (i) := lt_of_le_of_lt (le_max_left _ _) (hp i).1
  have hlength (i) := lt_of_le_of_lt (le_max_right _ _) (hp i).1
  obtain ⟨c,hc,hm,hd',hsite⟩ := initial_residues b hM hd hMd p inj hpr hlarge
  refine ⟨c,p,hc,hm,hd',fun i => ⟨hpr i,?_⟩⟩
  have h1 (j : Fin L) : 0<c+M*(j.val+1) := Nat.add_pos_left hc _
  have hdiv : p i ∣ c+M*(i.val+1) := Nat.modEq_zero_iff_dvd.mp
    (((hsite i).of_dvd (dvd_pow_self _ (by decide : 2≠0))).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  intro j
  by_cases h : j=i
  · subst j
    simp only [eq_self,ite_true]
    have hnot : ¬p i^2 ∣ c+M*(i.val+1) := by
      intro H
      have hp2 : p i^2 ∣ p i := Nat.modEq_zero_iff_dvd.mp
        ((hsite i).symm.trans (Nat.modEq_zero_iff_dvd.mpr H))
      have := Nat.le_of_dvd (hpr i).pos hp2
      have := (hpr i).one_lt
      nlinarith
    have hlow := (hpr i).factorization_pos_of_dvd (h1 i).ne' hdiv
    have hhigh := mt ((hpr i).pow_dvd_iff_le_factorization (h1 i).ne').mpr hnot
    omega
  · simp only [if_neg h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hother
    let : Fact (p i).Prime := ⟨hpr i⟩
    have hz (j : Fin L) (hj : p i ∣ c+M*(j.val+1)) :
        (c : ZMod (p i)) + M*(j.val+1) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hj
    have hmpos : M ≤ M*d := Nat.le_mul_of_pos_right M hd
    have hmz : (M : ZMod (p i)) ≠ 0 := fun he =>
      (not_lt_of_ge (Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff _ _).mp he)))
        (hmpos.trans_lt (hlarge i))
    have heq : (j.val : ZMod (p i)) = (i.val : ZMod (p i)) :=
      add_right_cancel (mul_left_cancel₀ hmz (add_left_cancel ((hz j hother).trans (hz i hdiv).symm)))
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
    have hjlt : j.val < p i := by have := hlength i; omega
    have hilt : i.val < p i := by have := hlength i; omega
    exact h (Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hjlt,Nat.mod_eq_of_lt hilt] using hmod))

end Erdos396.CyclotomicSupply
end PrivateSitesSource

section AbelianRadicalSource
open Polynomial ComplexConjugate
open scoped Polynomial IsMulCommutative

namespace Erdos396.Schinzel

/-- An abelian extension cannot acquire the odd real radical of a rational. This norm-square
form retains the root-of-unity twist and works for any positive exponent. -/
theorem rational_norm_square (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsAbelianGalois ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    (x : K) (B h p : ℕ) (hh : h ≠ 0) (hp : p ≠ 0)
    (hx : ((B : K) * x ^ p) ^ h = 1) : ∃ q : ℚ, q ^ p * (B : ℚ) ^ 2 = 1 := by
  let τ := (Complex.conjAe.restrictScalars ℚ).restrictNormal K
  have hτ (z : K) : algebraMap K ℂ (τ z) = conj (algebraMap K ℂ z) :=
    (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes K z
  have hnorm (z : K) (hz : ((B : K) * z ^ p) ^ h = 1) :
      (B : ℝ) * ‖algebraMap K ℂ z‖ ^ p = 1 := by
    have hz' := congrArg (algebraMap K ℂ) hz
    simp only [map_pow, map_mul, map_natCast, map_one] at hz'
    simpa using Complex.norm_eq_one_of_pow_eq_one hz' hh
  have norm_invariant (σ : K ≃ₐ[ℚ] K) : ‖algebraMap K ℂ (σ x)‖ = ‖algebraMap K ℂ x‖ := by
    have hs := hnorm (σ x) (by simpa using congrArg σ hx)
    have ho := hnorm x hx
    have hB : (B : ℝ) ≠ 0 := by intro he; simp [he] at ho
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hp).mp
      (mul_left_cancel₀ hB (hs.trans ho.symm))
  let y := x * τ x
  have hvalue (z : K) : algebraMap K ℂ (z * τ z) = (‖algebraMap K ℂ z‖ : ℂ) ^ 2 := by
    rw [map_mul, hτ, Complex.mul_conj']
  have hfixed (σ : K ≃ₐ[ℚ] K) : σ y = y := by
    have hc : σ (τ x) = τ (σ x) := DFunLike.congr_fun (mul_comm σ τ) x
    apply (algebraMap K ℂ).injective
    rw [show σ y = σ x * τ (σ x) by simp [y, hc], hvalue, norm_invariant, hvalue]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr hfixed
  refine ⟨q, (algebraMap ℚ ℂ).injective ?_⟩
  have hqy : algebraMap ℚ ℂ q = (‖algebraMap K ℂ x‖ : ℂ) ^ 2 := by
    rw [IsScalarTower.algebraMap_apply ℚ K ℂ, hq]
    exact hvalue x
  have hr := congrArg (fun z : ℝ ↦ (z : ℂ)) (hnorm x hx)
  push_cast at hr
  rw [map_mul, map_pow, hqy, map_pow, map_natCast, map_one]
  calc
    _ = ((B : ℂ) * (‖algebraMap K ℂ x‖ : ℂ) ^ p) ^ 2 := by ring
    _ = 1 := by rw [hr, one_pow]


end Erdos396.Schinzel
end AbelianRadicalSource

section CyclotomicCompositionSource
open Polynomial IntermediateField
open scoped Polynomial IntermediateField

namespace Erdos396.Schinzel

theorem no_twisted_prime_power (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsAbelianGalois ℚ K] {h B m ρ p : ℕ} (hh : 0 < h) (hB : 0 < B)
    (hm : Odd m) (hρ : ρ.Prime) (hc : m.Coprime (padicValNat ρ B))
    (hp : p.Prime) (hpm : p ∣ m) (x : K) :
    ((B : K) * x ^ p) ^ h ≠ 1 := by
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  intro he
  obtain ⟨q, hq⟩ := rational_norm_square K x B h p hh.ne' hp.ne_zero he
  have hq0 : q ≠ 0 := by rintro rfl; simp [hp.ne_zero] at hq
  have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  let : Fact ρ.Prime := ⟨hρ⟩
  have hv := congrArg (padicValRat ρ) hq
  rw [padicValRat.mul (pow_ne_zero _ hq0) (pow_ne_zero _ hB0), padicValRat.pow,
    padicValRat.pow, padicValRat.of_nat, padicValRat.one] at hv
  have hd : (p : ℤ) ∣ 2 * (padicValNat ρ B : ℤ) := by
    refine ⟨-padicValRat ρ q, ?_⟩
    norm_num only [Nat.cast_ofNat] at hv
    rw [mul_neg]
    linarith
  have hd' : p ∣ 2 * padicValNat ρ B := by exact_mod_cast hd
  rcases hp.dvd_mul.mp hd' with hd2 | hdv
  · have h2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hd2 |>.resolve_left hp.ne_one
    exact hm.not_two_dvd_nat (h2 ▸ hpm)
  · exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left hpm hc)) hdv

theorem cyclotomic_comp_C_mul_X_pow_irreducible {h B m ρ : ℕ}
    (hh : 0 < h) (hB : 0 < B) (hm : Odd m) (hρ : ρ.Prime)
    (hc : m.Coprime (padicValNat ρ B)) :
    Irreducible ((cyclotomic h ℚ).comp (C (B : ℚ) * X ^ m)) := by
  classical
  let : NeZero h := ⟨hh.ne'⟩
  let : Invertible (B : ℚ) := invertibleOfNonzero (by exact_mod_cast hB.ne')
  let f := (cyclotomic h ℚ).comp (C (B : ℚ) * X)
  have hf : Irreducible f := by
    have hi := (MulEquiv.irreducible_iff (algEquivCMulXAddC (B : ℚ) 0)).2
      (cyclotomic.irreducible_rat hh)
    simpa [f, comp_eq_aeval, algEquivCMulXAddC_apply] using hi
  have hn : Irreducible ((normalize f).comp (X ^ m)) := by
    apply irreducible_comp (monic_normalize hf.ne_zero) (monic_X_pow m)
      ((normalize_associated f).irreducible_iff.mpr hf)
    intro E _ _ z hz
    let : CharZero E := Algebra.charZero_of_charZero ℚ E
    have hroot : aeval z f = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero
      (normalize_associated f).dvd (hz ▸ minpoly.aeval ℚ z)
    have hprim : IsPrimitiveRoot ((B : E) * z) h := by
      let : NeZero (h : E) := ⟨by exact_mod_cast hh.ne'⟩
      apply isRoot_cyclotomic_iff.mp
      rw [IsRoot.def, ← map_cyclotomic h (algebraMap ℚ E), eval_map_algebraMap]
      simpa [f, aeval_comp] using hroot
    let K := ℚ⟮z⟯
    let : Algebra ℚ K := K.algebra'
    have hK : K = ℚ⟮(B : E) * z⟯ := by
      apply le_antisymm
      · apply adjoin_le_iff.mpr
        rw [Set.singleton_subset_iff]
        have ht := mem_adjoin_simple_self ℚ ((B : E) * z)
        have hb : (B : E) ≠ 0 := by exact_mod_cast hB.ne'
        simpa [hb] using (ℚ⟮(B : E) * z⟯).div_mem ht ((ℚ⟮(B : E) * z⟯).natCast_mem B)
      · apply adjoin_le_iff.mpr
        rw [Set.singleton_subset_iff]
        exact K.mul_mem (K.natCast_mem B) (mem_adjoin_simple_self ℚ z)
    let : IsCyclotomicExtension {h} ℚ K :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin h ℚ E K hprim).mpr hK
    let : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton h ℚ K
    let : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {h} ℚ K
    simp only [Polynomial.map_pow, map_X]
    apply X_pow_sub_C_irreducible_of_odd hm
    intro p hp hpm x hx
    apply no_twisted_prime_power K hh hB hm hρ hc hp hpm x
    rw [hx]
    apply K.subtype.injective
    simp only [map_pow, map_mul, map_natCast, map_one]
    change ((B : E) * z) ^ h = 1
    exact hprim.pow_eq_one
  have hraw : Irreducible (f.comp (X ^ m)) := by
    exact ((normalize_associated f).map (compRingHom (X ^ m))).irreducible hn
  simpa [f, comp_assoc] using hraw


end Erdos396.Schinzel
end CyclotomicCompositionSource

section IntegerFactorsSource
open Polynomial
open scoped Polynomial

namespace Erdos396.Schinzel

/-- The unnormalized integer polynomial has unit constant term. -/
theorem cyclotomic_scaled_comp_primitive {h B m : ℕ} (hh : 0 < h) (hm : m ≠ 0) :
    ((cyclotomic h ℤ).comp (C (B : ℤ) * X ^ m)).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro d hd
  have he := (C_dvd_iff_dvd_coeff _ _).mp hd 0
  rw [coeff_zero_eq_eval_zero, eval_comp] at he
  simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow hm, mul_zero,
    ← coeff_zero_eq_eval_zero] at he
  rcases eq_or_ne h 1 with rfl | hh'
  · simpa [cyclotomic_one, isUnit_iff_dvd_one] using he
  · rw [cyclotomic_coeff_zero ℤ (by omega)] at he
    exact isUnit_iff_dvd_one.mpr he

theorem cyclotomic_comp_int_irreducible {h B m ρ : ℕ}
    (hh : 0 < h) (hB : 0 < B) (hm : Odd m) (hρ : ρ.Prime)
    (hc : m.Coprime (B.factorization ρ)) :
    Irreducible ((cyclotomic h ℤ).comp (C (B : ℤ) * X ^ m)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (cyclotomic_scaled_comp_primitive hh (by rintro rfl; simp at hm))).mpr
  rw [Nat.factorization_def _ hρ] at hc
  rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X,
    map_cyclotomic]
  simpa using cyclotomic_comp_C_mul_X_pow_irreducible hh hB hm hρ hc

/-- Dividing an invertible affine substitution of an irreducible rational polynomial by a
nonzero constant preserves irreducibility. Primitivity then transfers it to the integers. -/
theorem irreducible_int_of_normalized_affine (F G : ℤ[X]) (c d b : ℤ) (hd : d ≠ 0) (hb : b ≠ 0)
    (hF : Irreducible (F.map (Int.castRingHom ℚ))) (hG : G.IsPrimitive)
    (he : C b * G = F.comp (C d * X + C c)) : Irreducible G := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hG).mpr
  let : Invertible (d : ℚ) := invertibleOfNonzero (by exact_mod_cast hd)
  have hf' := (MulEquiv.irreducible_iff (algEquivCMulXAddC (d : ℚ) (c : ℚ))).mpr hF
  have hi : Irreducible ((F.comp (C d * X + C c)).map (Int.castRingHom ℚ)) := by
    rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_C, map_X, comp_eq_aeval]
    change Irreducible ((aeval (C (d : ℚ) * X + C (c : ℚ))) (F.map (Int.castRingHom ℚ)))
    exact hf'
  rw [← he, Polynomial.map_mul, map_C] at hi
  have hu : IsUnit (C ((Int.castRingHom ℚ) b)) := isUnit_C.mpr <| isUnit_iff_ne_zero.mpr
    (by exact_mod_cast hb : (b : ℚ) ≠ 0)
  exact (associated_unit_mul_left _ _ hu).irreducible hi


end Erdos396.Schinzel
end IntegerFactorsSource

section GoodRootSource
/- Nonvanishing at one lift of a root of X^γ+1 in a prescribed finite field. -/
namespace Erdos396.GoodRoot
open Polynomial

theorem power_factor {K : Type*} [CommMonoid K] {x : K} {a b : ℕ}
    (h : IsPrimitiveRoot x (a*b)) (hb : 0 < b) : IsPrimitiveRoot (x^b) a := by
  have hp := h.pow_of_dvd hb.ne' (dvd_mul_left b a)
  rwa [Nat.mul_div_cancel _ hb] at hp

theorem primitive_mod {l n : ℕ} [hl : Fact l.Prime] (_hn : 0 < n) (hd : n ∣ l-1) :
    ∃ z : ZMod l, IsPrimitiveRoot z n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  obtain ⟨c,hc⟩ := hd
  have hlpos := hl.out.two_le
  have hcpos : 0 < c := by
    by_contra! h
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.mul_zero] at hc
    omega
  have hgen : IsPrimitiveRoot (g:ZMod l) (n*c) := by
    apply IsPrimitiveRoot.coe_units_iff.mpr
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rwa [Nat.card_eq_fintype_card,ZMod.card_units,hc] at hg
  exact ⟨(g:ZMod l)^c,power_factor hgen hcpos⟩

/-- Applies to every nonzero A of degree below γ. Neither γ nor m needs
to be odd once the primitive root of order 2γm is available. -/
theorem nonvanishing {l γ m : ℕ} [Fact l.Prime]
    (hγ : 0 < γ) (hm : 0 < m) (hd : 2*(γ*m) ∣ l-1)
    (A : (ZMod l)[X]) (hA : A≠0) (hdeg : A.natDegree < γ) :
    ∃ τ : ZMod l, τ^(γ*m) = -1 ∧ A.eval (τ^m) ≠ 0 := by
  obtain ⟨ζ,hζ⟩ := primitive_mod (by positivity) hd
  have hhalf : ζ^(γ*m) = -1 := (power_factor hζ (Nat.mul_pos hγ hm)).eq_neg_one_of_two_right
  have hpow : IsPrimitiveRoot (ζ^m) (2*γ) :=
    power_factor (by rwa [Nat.mul_assoc] : IsPrimitiveRoot ζ ((2*γ)*m)) hm
  let x (i : Fin γ) := (ζ^m)^(2*i.val+1)
  have inj : Function.Injective x := by
    intro i j hij
    have hii := i.isLt
    have hjj := j.isLt
    have h := hpow.pow_inj (by omega : 2*i.val+1 < 2*γ) (by omega : 2*j.val+1 < 2*γ) hij
    exact Fin.ext (by omega)
  have good : ∃ i : Fin γ, A.eval (x i)≠0 := by
    by_contra! h
    exact hA (eq_zero_of_natDegree_lt_card_of_eval_eq_zero A inj h (by simpa using hdeg))
  obtain ⟨i,hi⟩ := good
  refine ⟨ζ^(2*i.val+1),?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,hhalf]
    simp [pow_add,pow_mul]
  · simpa only [x,← pow_mul,Nat.mul_comm m (2*i.val+1)] using hi

/-- In particular, take A=H·Q with Q the genuine monic quotient by H².
Degree equality 2 deg H = γ is allowed. -/
theorem quotient_nonvanishing {l γ m : ℕ} [Fact l.Prime]
    (hγ : 0 < γ) (hm : 0 < m) (hd : 2*(γ*m) ∣ l-1)
    (H : (ZMod l)[X]) (hH : H.Monic) (hdH : 0 < H.natDegree) (hsize : 2*H.natDegree≤γ) :
    ∃ τ : ZMod l, τ^(γ*m) = -1 ∧ H.eval (τ^m)≠0 ∧
      (((X^γ+1) /ₘ H^2) : (ZMod l)[X]).eval (τ^m)≠0 := by
  let f : (ZMod l)[X] := X^γ+1
  let Q := f /ₘ H^2
  have hfd : f.natDegree=γ := by simpa only [f,map_one] using (natDegree_X_pow_add_C (n:=γ) (r:=(1:ZMod l)))
  have hf : f≠0 := by intro hz; have := hfd; rw [hz,natDegree_zero] at this; omega
  have hH₂ := hH.pow 2
  have hnQ : Q≠0 := by
    intro hz
    have he := (divByMonic_eq_zero_iff hH₂).mp hz
    rw [degree_eq_natDegree hf,degree_eq_natDegree hH₂.ne_zero,hfd,natDegree_pow] at he
    norm_cast at he
    omega
  have hQd : Q.natDegree=γ-2*H.natDegree := by
    rw [show Q=f /ₘ H^2 by rfl,natDegree_divByMonic _ hH₂,hfd,natDegree_pow]
  obtain ⟨τ,ht,hh⟩ := nonvanishing hγ hm hd (H*Q) (mul_ne_zero hH.ne_zero hnQ)
    (by rw [natDegree_mul hH.ne_zero hnQ,hQd]; omega)
  refine ⟨τ,ht,?_⟩
  change H.eval (τ^m) ≠ 0 ∧ Q.eval (τ^m) ≠ 0
  rw [eval_mul] at hh
  exact mul_ne_zero_iff.mp hh

end Erdos396.GoodRoot
end GoodRootSource

section CyclotomicResiduesSource
/- Integer cyclotomic quotients and distinct roles of the local residues.
One residue avoids the cyclotomic and its quotient, another is a simple
root of the cyclotomic composition. -/
namespace Erdos396.GoodRoot
open Polynomial

noncomputable def integerQuotient (γ h : ℕ) : ℤ[X] :=
  (X^γ+1) /ₘ (cyclotomic (2*h) ℤ)^2

/-- The quotient is taken over the integers, before reduction. -/
theorem good_cyclotomic {l γ m h : ℕ} [Fact l.Prime] (hγ : 0 < γ) (hm : 0 < m)
    (hh : 0 < h) (hd : 2*(γ*m) ∣ l-1) (hsize : 2*(2*h).totient≤γ) :
    ∃ τ : ZMod l, τ^(γ*m) = -1 ∧
      (cyclotomic (2*h) ℤ).eval₂ (Int.castRingHom _) (τ^m) ≠ 0 ∧
      (integerQuotient γ h).eval₂ (Int.castRingHom _) (τ^m) ≠ 0 := by
  have hi : 0 < (2*h).totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨τ,hτ,hH,hQ⟩ := quotient_nonvanishing hγ hm hd
    (cyclotomic (2*h) (ZMod l)) (cyclotomic.monic _ _)
    (by simpa only [natDegree_cyclotomic] using hi) (by simpa only [natDegree_cyclotomic] using hsize)
  refine ⟨τ,hτ,?_,?_⟩
  · simpa only [eval₂_eq_eval_map,map_cyclotomic] using hH
  · rw [eval₂_eq_eval_map,integerQuotient,map_divByMonic _ ((cyclotomic.monic _ ℤ).pow 2)]
    simpa only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,map_cyclotomic] using hQ

/-- At every eligible prime the integer composition also has a simple root.
The local B=1 condition is exactly the reduction of the scaling constant. -/
theorem simple_cyclotomic {l γ m h : ℕ} [hl : Fact l.Prime] (hm : 0 < m) (hh : 0 < h)
    (hdiv : h ∣ γ) (hd : 2*(γ*m) ∣ l-1) (B : ℤ) (hB : (B:ZMod l)=1) :
    let F := (cyclotomic (2*h) ℤ).comp (C B * X^m)
    ∃ y : ZMod l, F.eval₂ (Int.castRingHom _) y = 0 ∧
      F.derivative.eval₂ (Int.castRingHom _) y ≠ 0 := by
  have hd' : (2*h)*m ∣ l-1 := dvd_trans (by
    obtain ⟨c,hc⟩ := hdiv
    refine ⟨c,?_⟩
    rw [hc]; ring) hd
  have sz := Nat.le_of_dvd (by have := hl.out.two_le; omega : 0 < l-1) hd'
  have hs : 2*h≤(2*h)*m := Nat.le_mul_of_pos_right _ hm
  have ms : m≤(2*h)*m := Nat.le_mul_of_pos_left _ (by omega)
  have hcast (a : ℕ) (ha : 0 < a) (ha' : a < l) : (a:ZMod l)≠0 :=
    fun hz => Nat.not_dvd_of_pos_of_lt ha ha' ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have : NeZero ((2*h:ℕ):ZMod l) := ⟨hcast _ (by omega) (by omega)⟩
  obtain ⟨y,hy⟩ := primitive_mod (Nat.mul_pos (by omega) hm) hd'
  have hroot : (cyclotomic (2*h) (ZMod l)).eval (y^m)=0 :=
    (power_factor hy hm).isRoot_cyclotomic (by omega)
  have hder : (cyclotomic (2*h) (ZMod l)).derivative.eval (y^m)≠0 :=
    (separable_cyclotomic (2*h) (ZMod l)).eval₂_derivative_ne_zero (RingHom.id _) hroot
  have hy0 : y≠0 := hy.ne_zero (by positivity)
  refine ⟨y,?_,?_⟩
  · simp only [eval₂_eq_eval_map,map_comp,map_cyclotomic,Polynomial.map_mul,map_C,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,hB,C_1,one_mul,eval_comp,eval_pow,eval_X,hroot]
  · rw [eval₂_eq_eval_map,← derivative_map,map_comp,map_cyclotomic]
    simp only [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,Int.coe_castRingHom,hB,C_1,
      one_mul,derivative_comp,derivative_X_pow,eval_mul,eval_comp,eval_pow,eval_X,eval_C]
    exact mul_ne_zero (mul_ne_zero (hcast _ hm (by omega)) (pow_ne_zero _ hy0)) hder

end Erdos396.GoodRoot
end CyclotomicResiduesSource

section IntegerRootSource
namespace Erdos396.GoodRoot
open Polynomial

/-- The integer-root interface required by the normalized multiplier CRT. -/
theorem simple_cyclotomic_integer {l γ m h : ℕ} [Fact l.Prime] (hm : 0 < m) (hh : 0 < h)
    (hdiv : h ∣ γ) (hd : 2*(γ*m) ∣ l-1) (B : ℤ) (hB : (B:ZMod l)=1) :
    let F := (cyclotomic (2*h) ℤ).comp (C B * X^m)
    ∃ a : ℤ, 0 ≤ a ∧ a < (l:ℤ) ∧ (l:ℤ) ∣ F.eval a ∧ ¬(l:ℤ) ∣ F.derivative.eval a := by
  let F := (cyclotomic (2*h) ℤ).comp (C B * X^m)
  obtain ⟨y,hr,hder⟩ := simple_cyclotomic hm hh hdiv hd B hB
  have he (G : ℤ[X]) : (Int.castRingHom (ZMod l)) (G.eval (y.val:ℤ)) = G.eval₂ (Int.castRingHom _) y := by
    rw [← ZMod.natCast_zmod_val y,eval₂_at_natCast]
    simp only [Int.coe_castRingHom,ZMod.natCast_zmod_val]
  refine ⟨y.val,Int.natCast_nonneg _,by exact_mod_cast y.val_lt,?_,?_⟩
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((he F).trans hr)
  · intro hdvd
    exact hder ((he F.derivative).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd))

end Erdos396.GoodRoot
end IntegerRootSource

section IndexedPencilSource
namespace Erdos396.CyclotomicSupply
open Finset Polynomial

abbrev Row {L : ℕ} (g : Fin L → ℕ) := (i : Fin L) × { h : ℕ // h ∈ (g i).divisors }

noncomputable def otherProduct {L : ℕ} (g : Fin L → ℕ) (i : Fin L) : ℕ :=
  ∏ j ∈ univ.erase i, g j

theorem full_degree {L : ℕ} (g : Fin L → ℕ) (i : Fin L) :
    g i * otherProduct g i = ∏ j, g j :=
  mul_prod_erase univ g (mem_univ i)

theorem other_odd {L : ℕ} {g : Fin L → ℕ} (hg : ∀ i, Odd (g i)) (i : Fin L) :
    Odd (otherProduct g i) :=
  Nat.coprime_two_left.mp (Nat.Coprime.prod_right fun j _ => (hg j).coprime_two_left)

theorem divisor_size {g h : ℕ} (hodd : Odd g) (hpos : 0<g) (hsize : 2*g.totient < g)
    (hdvd : h∣g) : 2*(2*h).totient ≤ g := by
  rw [Nat.totient_two_mul_of_odd (hodd.of_dvd_nat hdvd)]
  exact (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.totient_pos.mpr hpos)
    (Nat.totient_dvd_of_dvd hdvd))).trans hsize.le

theorem private_power_valuation {L : ℕ} (g e a ρ : Fin L → ℕ) (ha : ∀ i, 0 < a i)
    (hρ : ∀ i j, (a j).factorization (ρ i) = if j=i then 1 else 0) (i : Fin L) :
    (∏ j, a j ^ ((e j - (if j=i then 1 else 0))/g i)).factorization (ρ i) =
      (e i-1)/g i := by
  classical
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (ha j).ne'),sum_eq_single i]
  · simp [Nat.factorization_pow,Finsupp.smul_apply,hρ]
  · intro j _ h
    simp [Nat.factorization_pow,Finsupp.smul_apply,hρ,h]
  · simp

noncomputable def rowPoly {L : ℕ} (g B : Fin L → ℕ) (r : Row g) : ℤ[X] :=
  (cyclotomic (2*r.2.val) ℤ).comp (C (B r.1 : ℤ) * X^(otherProduct g r.1))

theorem row_properties {L : ℕ} (g B ρ : Fin L → ℕ)
    (hg : ∀ i, Odd (g i)) (hgp : ∀ i, 0<g i) (hB : ∀ i, 0<B i)
    (hρ : ∀ i, (ρ i).Prime) (hc : ∀ i, (otherProduct g i).Coprime ((B i).factorization (ρ i)))
    (r : Row g) : 0<(rowPoly g B r).natDegree ∧ 0<(rowPoly g B r).leadingCoeff ∧
      Irreducible ((rowPoly g B r).map (Int.castRingHom ℚ)) ∧ (rowPoly g B r).eval 0=1 := by
  have h : 0<r.2.val := Nat.pos_of_mem_divisors r.2.property
  have hm : 0<otherProduct g r.1 := Finset.prod_pos fun j _ => hgp j
  have hb : 0<(B r.1:ℤ) := by exact_mod_cast hB r.1
  have deg : (C (B r.1:ℤ)*X^(otherProduct g r.1)).natDegree=otherProduct g r.1 :=
    natDegree_C_mul_X_pow _ _ hb.ne'
  unfold rowPoly
  refine ⟨?_,?_,?_,?_⟩
  · rw [natDegree_comp,deg,natDegree_cyclotomic]
    exact Nat.mul_pos (Nat.totient_pos.mpr (by omega)) hm
  · rw [leadingCoeff_comp (by rw [deg]; exact hm.ne'), (cyclotomic.monic _ ℤ).leadingCoeff,
      one_mul,leadingCoeff_C_mul_X_pow]
    positivity
  · rw [Polynomial.map_comp,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_cyclotomic]
    exact Erdos396.Schinzel.cyclotomic_comp_C_mul_X_pow_irreducible (by omega)
      (hB r.1) (other_odd hg r.1) (hρ r.1) (by simpa [Nat.factorization_def _ (hρ r.1)] using hc r.1)
  · simp only [eval_comp,eval_mul,eval_C,eval_pow,eval_X,zero_pow hm.ne',mul_zero,
      ← coeff_zero_eq_eval_zero]
    exact cyclotomic_coeff_zero ℤ (by omega)

/-- Choosing the private valuations gives irreducible rows at every divisor of every exponent. -/
theorem pencil_coefficients {L M d : ℕ} (g : Fin L → ℕ) (b : ℕ) (hM : 0<M)
    (hd : 0<d) (hMd : M.Coprime d) (hg : ∀ i, Odd (g i))
    (hp : ∀ i, 0<g i) (hcop : Pairwise (fun i j => (g i).Coprime (g j))) :
    ∃ c C₀ : ℕ, ∃ B : Fin L → ℕ, 0<c ∧ c≡1 [MOD M] ∧ c≡M*b [MOD d] ∧
      0<C₀ ∧ C₀≡1 [MOD M] ∧
      (∀ i, 0<B i ∧ B i≡1 [MOD M] ∧ C₀=(c+M*(i.val+1))*(B i)^(g i)) ∧
      (∀ r, 0<(rowPoly g B r).natDegree ∧ 0<(rowPoly g B r).leadingCoeff ∧
       Irreducible ((rowPoly g B r).map (Int.castRingHom ℚ)) ∧ (rowPoly g B r).eval 0=1) := by
  obtain ⟨c,ρ,hc,hm,hd',hρ⟩ := private_sites L M d b hM hd hMd
  let a (i : Fin L) := c+M*(i.val+1)
  have ha i : 0<a i := Nat.add_pos_left hc _
  have hmod i : a i ≡ 1 [MOD M] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans hm
  obtain ⟨e,he,her,hmc⟩ := exponent_coefficients g hp hcop
  obtain ⟨C₀,B,hC,hCM,hB⟩ := simultaneous_powers g e a M he ha her hmod
  have cert (i : Fin L) : (otherProduct g i).Coprime ((B i).factorization (ρ i)) := by
    rw [(hB i).2.2.2,private_power_valuation g e a ρ ha (fun i => (hρ i).2)]
    exact hmc i
  exact ⟨c,C₀,B,hc,hm,hd',hC,hCM,fun i => ⟨(hB i).1,(hB i).2.1,(hB i).2.2.1⟩,
    row_properties g B ρ hg hp (fun i => (hB i).1) (fun i => (hρ i).1) cert⟩

end Erdos396.CyclotomicSupply
end IndexedPencilSource

section ModulusSupplySource
namespace Erdos396.CyclotomicSupply
open Finset Polynomial

/-- The auxiliary modulus and one compatible parameter, before choosing any scale B_i. -/
structure RootModulus {L : ℕ} (g : Fin L → ℕ) (d : ℕ) where
  M : ℕ
  τ : ℕ
  l : Row g → ℕ
  squarefree : Squarefree M
  coprime : M.Coprime d
  all_four : ∀ p∈M.primeFactors, p%4=1
  all_degree : ∀ p∈M.primeFactors, 2*(∏ i,g i) ∣ p-1
  tau_power : M ∣ τ^(∏ i,g i)+1
  label : ∀ r, l r ∈ M.primeFactors
  good : ∀ r, (cyclotomic (2*r.2.val) ℤ).eval₂ (Int.castRingHom (ZMod (l r)))
      ((τ:ZMod (l r))^(otherProduct g r.1)) ≠ 0 ∧
    (GoodRoot.integerQuotient (g r.1) r.2.val).eval₂ (Int.castRingHom (ZMod (l r)))
      ((τ:ZMod (l r))^(otherProduct g r.1)) ≠ 0

theorem root_modulus {L d : ℕ} (g : Fin L → ℕ) (hd : 0<d)
    (hg : ∀ i, Odd (g i)) (hpos : ∀ i, 0<g i) (hsize : ∀ i, 2*(g i).totient < g i) :
    Nonempty (RootModulus g d) := by
  classical
  let D := ∏ i,g i
  have hD : 0<D := prod_pos fun i _ => hpos i
  obtain ⟨l,inj,hl⟩ := labelled_primes (Row g) d (4*D) (by positivity)
  let S := univ.image l
  let M := S.prod id
  have hp (p) (hp : p∈S) : p.Prime := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact (hl r).2.1
  have hlS (r) : l r∈S := mem_image_of_mem l (mem_univ r)
  have hMpf : M.primeFactors=S := Nat.primeFactors_prod hp
  have hMd : M.Coprime d := Nat.Coprime.prod_left fun p hp => by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact (hl r).2.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (hl r).1)
  have hlD (r) : 4*D ∣ l r-1 := (hl r).2.2.symm.dvd'
  have hl2 (r) : 2*D ∣ l r-1 := (show 2*D ∣ 4*D from ⟨2,by ring⟩).trans (hlD r)
  have hfour (p) (hp : p ∈ M.primeFactors) : p%4=1 := by
    rw [hMpf] at hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact (hl r).2.2.of_dvd (dvd_mul_right 4 D)
  have hallD (p) (hp : p∈M.primeFactors) : 2*D∣p-1 := by
    rw [hMpf] at hp
    obtain ⟨r,_,rfl⟩ := mem_image.mp hp
    exact hl2 r
  have points (r : Row g) : ∃ z : ZMod (l r), z^D = -1 ∧
      (cyclotomic (2*r.2.val) ℤ).eval₂ (Int.castRingHom _) (z^(otherProduct g r.1)) ≠ 0 ∧
      (GoodRoot.integerQuotient (g r.1) r.2.val).eval₂
        (Int.castRingHom _) (z^(otherProduct g r.1)) ≠ 0 := by
    let : Fact (l r).Prime := ⟨(hl r).2.1⟩
    have hm : 0<otherProduct g r.1 := prod_pos fun j _ => hpos j
    have hfull : g r.1 * otherProduct g r.1=D := full_degree g r.1
    rw [←hfull]
    exact GoodRoot.good_cyclotomic (hpos _) hm (Nat.pos_of_mem_divisors r.2.property)
      (by rw [hfull]; exact hl2 r) (divisor_size (hg _) (hpos _) (hsize _)
      (Nat.mem_divisors.mp r.2.property).1)
  choose z hz using points
  have pair : Set.Pairwise (univ : Finset (Row g)) (fun i j => (l i).Coprime (l j)) :=
    fun i _ j _ h => (Nat.coprime_primes (hl i).2.1 (hl j).2.1).mpr (inj.ne h)
  let crt := Nat.chineseRemainderOfFinset (fun r => (z r).val) l univ
    (fun r _ => (hl r).2.1.ne_zero) pair
  let τ := crt.val
  have he (r : Row g) : (τ : ZMod (l r))=z r := by
    let : NeZero (l r) := ⟨(hl r).2.1.ne_zero⟩
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (crt.property r (mem_univ r))).trans
      (ZMod.natCast_zmod_val (z r))
  refine ⟨⟨M, τ, l, prime_set_product_squarefree hp, hMd, hfour, hallD, ?_,
    fun r => hMpf ▸ hlS r, fun r => by rw [he r]; exact (hz r).2⟩⟩
  apply Finset.prod_primes_dvd (s:=S) _ (fun p hp' => (hp p hp').prime)
  intro p hp'
  obtain ⟨r,_,rfl⟩ := mem_image.mp hp'
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,he]
  change z r ^ D + 1 = 0
  rw [(hz r).1,neg_add_cancel]

theorem RootModulus.local_data {L d : ℕ} {g : Fin L → ℕ} (R : RootModulus g d)
    (hpos : ∀ i, 0<g i) (B : Fin L → ℕ) (hB : ∀ i, B i ≡ 1 [MOD R.M]) :
    (∀ r : Row g, ∀ p∈R.M.primeFactors,
      ∃ a : ℤ, (p:ℤ)∣(rowPoly g B r).eval a ∧ ¬(p:ℤ)∣(rowPoly g B r).derivative.eval a) ∧
    (∀ r : Row g, ¬(R.l r : ℤ)∣(rowPoly g B r).eval (R.τ:ℤ) ∧
      ¬(R.l r:ℤ)∣(GoodRoot.integerQuotient (g r.1) r.2.val).eval
        ((B r.1:ℤ)*(R.τ:ℤ)^otherProduct g r.1)) := by
  have hb (i) (p) (hp : p∈R.M.primeFactors) : (B i : ZMod p)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((hB i).of_dvd (Nat.mem_primeFactors.mp hp).2.1)
  constructor
  · intro r p hp
    let : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    obtain ⟨a,_,_,hr,hs⟩ := GoodRoot.simple_cyclotomic_integer
      (show 0<otherProduct g r.1 from prod_pos (fun j _ => hpos j))
      (Nat.pos_of_mem_divisors r.2.property) (Nat.mem_divisors.mp r.2.property).1
      (by rw [full_degree]; exact R.all_degree p hp) (B r.1:ℤ) (by exact_mod_cast hb r.1 p hp)
    exact ⟨a,hr,hs⟩
  · intro r
    have conv (P : ℤ[X]) :
        ¬(R.l r:ℤ)∣P.eval ((B r.1:ℤ)*(R.τ:ℤ)^otherProduct g r.1) ↔
        P.eval₂ (Int.castRingHom (ZMod (R.l r))) ((R.τ:ZMod (R.l r))^(otherProduct g r.1))≠0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have z := Polynomial.eval₂_at_apply (p:=P) (Int.castRingHom (ZMod (R.l r)))
        ((B r.1:ℤ)*(R.τ:ℤ)^otherProduct g r.1)
      simpa [hb r.1 _ (R.label r)] using congrArg (fun v : ZMod (R.l r) => v≠0) z.symm
    simp only [rowPoly,eval_comp,eval_mul,eval_C,eval_pow,eval_X]
    exact ⟨(conv _).mpr (R.good r).1,(conv _).mpr (R.good r).2⟩

end Erdos396.CyclotomicSupply
end ModulusSupplySource

section PencilAlignmentSource
namespace Erdos396.CyclotomicSupply
open Finset

theorem RootModulus.one_lt {L d : ℕ} {g : Fin L → ℕ} (R : RootModulus g d)
    (hL : 0<L) (hg : ∀ i, 0<g i) : 1<R.M := by
  let i : Fin L := ⟨0,hL⟩
  let row : Row g := ⟨i,⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(hg i).ne'⟩⟩⟩
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp (R.label row)
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd)

theorem initial_alignment {L d M c : ℕ} (hd : 0<d)
    (hc : c ≡ M*((d-1)*(L+1)) [MOD d]) :
    d ∣ c+M*(L+1) := by
  have h : M*((d-1)*(L+1))+M*(L+1) = d*(M*(L+1)) := by
    have hd' : d-1+1=d := Nat.sub_add_cancel hd
    calc
      _ = (d-1+1)*(M*(L+1)) := by ring
      _ = _ := by rw [hd']
  exact ((hc.add_right (M*(L+1))).dvd_iff dvd_rfl).mpr (by rw [h]; exact dvd_mul_right _ _)

theorem initial_integral {D M c C τ : ℕ} (hC : C≡1 [MOD M]) (hc : c≡1 [MOD M])
    (hτ : M∣τ^D+1) : M∣C*τ^D+c := by
  exact ((hC.mul_right (τ^D) |>.add hc).dvd_iff dvd_rfl).mpr (by simpa using hτ)

end Erdos396.CyclotomicSupply
end PencilAlignmentSource

section NormalizedCRTSource
/- Prescribing the quotient of an integer polynomial by a squarefree modulus,
while excluding an arbitrary coprime collection of auxiliary prime divisors. -/
namespace Erdos396.NormalizedCRT
open Polynomial Finset Filter Topology

theorem eval_modEq (F : ℤ[X]) {a b m : ℤ} (h : a ≡ b [ZMOD m]) :
    F.eval a ≡ F.eval b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp h).trans (Polynomial.sub_dvd_eval_sub b a F))

/-- Newton's single step, valid over a composite modulus if the derivative is a unit there. -/
theorem simple_lift (F : ℤ[X]) {a m v : ℤ} (h : m∣v-F.eval a)
    (hunit : IsCoprime (F.derivative.eval a) m) :
    ∃ x : ℤ, x ≡ a [ZMOD m] ∧ F.eval x ≡ v [ZMOD m^2] := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨u,w,hw⟩ := hunit
  obtain ⟨r,hr⟩ := F.binomExpansion a (m*(u*k))
  refine ⟨a+m*(u*k),Int.modEq_iff_dvd.mpr ⟨-(u*k),by ring⟩,Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨w*k-r*(u*k)^2,?_⟩
  rw [hr]
  linear_combination hk - m*k*hw

private theorem nat_representative (x : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ, (a:ℤ) ≡ x [ZMOD (m:ℤ)] := by
  refine ⟨(x%(m:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))]
  exact Int.emod_emod _ _

/-- One residue modulo M² realizes the prescribed target at every prime square
over M. No splitting field or distribution of rational primes is used. -/
theorem normalized_class (F : ℤ[X]) {M : ℕ} (hsq : Squarefree M)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) : ∃ r : ℕ, F.eval (r:ℤ) ≡ (M:ℤ)*u [ZMOD (M:ℤ)^2] := by
  classical
  have localRoot (p : ℕ) (hp : p∈M.primeFactors) : ∃ a : ℕ,
      F.eval (a:ℤ) ≡ (M:ℤ)*u [ZMOD ((p^2:ℕ):ℤ)] := by
    obtain ⟨s,hfs,hdf⟩ := hroot p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hcast : (p:ℤ)∣(M:ℤ) := by exact_mod_cast hd
    have hunit : IsCoprime (F.derivative.eval s) (p:ℤ) := by
      apply IsCoprime.symm
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using hprime.coprime_iff_not_dvd.mpr (by simpa [Int.natCast_dvd] using hdf)
    obtain ⟨x,_,hx⟩ := simple_lift F (dvd_sub (dvd_mul_of_dvd_left hcast u) hfs) hunit
    obtain ⟨a,ha⟩ := nat_representative x (p^2) (pow_pos hprime.pos _)
    exact ⟨a,(eval_modEq F ha).trans (by exact_mod_cast hx)⟩
  choose a ha using localRoot
  let residue (p : ℕ) := if hp : p∈M.primeFactors then a p hp else 0
  have hpair {p q : ℕ} (hp : p∈M.primeFactors) (hq : q∈M.primeFactors) (hne : p≠q) :
      (p^2).Coprime (q^2) := by
    exact (((Nat.mem_primeFactors.mp hp).1.coprime_iff_not_dvd.mpr
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mp h))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset residue (fun p : ℕ => p^2) M.primeFactors
    (fun _ hp => pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero) (fun _ hp _ hq hne => hpair hp hq hne)
  refine ⟨crt.val,Int.modEq_iff_dvd.mpr ?_⟩
  have hs : ∏ p ∈ M.primeFactors, (p:ℤ)^2 = (M:ℤ)^2 := by
    rw [Finset.prod_pow]
    exact congrArg (fun x : ℤ => x^2) (by simpa only [Nat.cast_prod] using congrArg (fun x : ℕ => (x:ℤ)) (Nat.prod_primeFactors_of_squarefree hsq))
  rw [← hs]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    simpa only [Nat.cast_pow] using (hpair hp hq hne).isCoprime
  · intro p hp
    have hr := crt.property p hp
    have hc := (eval_modEq F (Int.natCast_modEq_iff.mpr hr)).trans
      (show F.eval (residue p:ℤ) ≡ (M:ℤ)*u [ZMOD ((p^2:ℕ):ℤ)] by rw [show residue p=a p hp by simp only [residue,dif_pos hp]]; exact ha p hp)
    exact_mod_cast Int.modEq_iff_dvd.mp hc

end Erdos396.NormalizedCRT
end NormalizedCRTSource

section QuotientSupplySource
/- An entire progression of normalized polynomial values in a chosen unit
class, coprime to a prescribed excluded integer. Positive leading coefficient
gives arbitrarily large positive quotients and arbitrarily large parameters. -/
namespace Erdos396.NormalizedCRT
open Polynomial Finset Filter Topology

private theorem coprime_of_congr_one {x m : ℤ} (h : x ≡ 1 [ZMOD m]) :
    IsCoprime x m := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨1,k,by nlinarith only [hk]⟩

/-- In fact the normalized factor is a unit modulo both M and E along a
whole progression. Its exact divisibility by M is expressed by F(T) = M b. -/
theorem quotient_progression (F : ℤ[X]) (hzero : F.eval 0=1) {M E : ℕ}
    (hsq : Squarefree M) (hME : M.Coprime E)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) :
    ∃ r : ℕ, ∀ j : ℕ, let T := r+M^2*E*j
      E∣T ∧ ∃ b : ℤ, F.eval (T:ℤ)=(M:ℤ)*b ∧ b ≡ u [ZMOD (M:ℤ)] ∧
        IsCoprime b (M:ℤ) ∧ IsCoprime b (E:ℤ) := by
  obtain ⟨a,ha⟩ := normalized_class F hsq hroot u
  let crt := Nat.chineseRemainder (hME.pow_left 2) a 0
  refine ⟨crt.val,?_⟩
  intro j
  let T := crt.val+M^2*E*j
  have hM : T ≡ a [MOD M^2] := by
    dsimp [T]
    rw [mul_assoc,Nat.add_modulus_mul_modEq_iff]
    exact crt.property.1
  have hE : T ≡ 0 [MOD E] := by
    dsimp [T]
    rw [show M^2*E*j=E*(M^2*j) by ring,Nat.add_modulus_mul_modEq_iff]
    exact crt.property.2
  refine ⟨Nat.modEq_zero_iff_dvd.mp hE,?_⟩
  have hE' : (T:ℤ) ≡ 0 [ZMOD (E:ℤ)] := by exact_mod_cast Int.natCast_modEq_iff.mpr hE
  have hcop := coprime_of_congr_one (hzero ▸ eval_modEq F hE')
  have hM' : (T:ℤ) ≡ (a:ℤ) [ZMOD (M:ℤ)^2] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr hM
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((eval_modEq F hM').trans ha)
  let b := u-M*k
  have hF : F.eval (T:ℤ) = (M:ℤ)*b := by dsimp [b]; nlinarith only [hk]
  refine ⟨b,hF,Int.modEq_iff_dvd.mpr ⟨k,by dsimp [b]; ring⟩,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := hu
    exact ⟨x,y+x*k,by dsimp [b]; nlinarith only [hxy]⟩
  · exact hcop.of_isCoprime_of_dvd_left ⟨M,by rw [hF,mul_comm]⟩

/-- Every prime of M occurs to exactly the first power in the polynomial
value. This also applies to signed polynomial values. -/
theorem exact_order {M : ℕ} {v b : ℤ} (hsq : Squarefree M) (hv : v=(M:ℤ)*b)
    (hb : IsCoprime b (M:ℤ)) (hb0 : b≠0) {p : ℕ} (hp : p∈M.primeFactors) :
    v.natAbs.factorization p=1 := by
  obtain ⟨hprime,hdiv,hM⟩ := Nat.mem_primeFactors.mp hp
  have hco : b.natAbs.Coprime M := by simpa [Int.isCoprime_iff_nat_coprime] using hb
  have hnot : ¬p∣b.natAbs := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt h hdiv) hco
  have hsq' := hsq.natFactorization_le_one p
  have hpos := hprime.factorization_pos_of_dvd hM hdiv
  rw [hv,Int.natAbs_mul,Int.natAbs_natCast,Nat.factorization_mul hM (Int.natAbs_ne_zero.mpr hb0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnot]
  omega

private theorem polynomial_growth (F : ℤ[X]) (hdeg : 0 < F.degree) (hlc : 0 < F.leadingCoeff)
    (N : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (N:ℤ) < F.eval (n:ℤ) := by
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hdeg' : 0 < (F.map g).degree := by rwa [degree_map_eq_of_injective hg]
  have hlc' : 0 ≤ (F.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hg]; change 0 ≤ (F.leadingCoeff:ℝ); exact_mod_cast hlc.le
  have hnat : Tendsto (fun n : ℕ => g (n:ℤ)) atTop atTop := by
    simpa [g] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrowth := ((F.map g).tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc').comp hnat
  have h := hgrowth.eventually (eventually_gt_atTop (N:ℝ))
  rw [eventually_atTop] at h
  obtain ⟨n₀,h⟩ := h
  refine ⟨n₀,fun n hn => ?_⟩
  have h' := h n hn
  change (N:ℝ) < (F.map g).eval (g (n:ℤ)) at h'
  rw [eval_map_apply] at h'
  change (N:ℝ) < ((F.eval (n:ℤ) : ℤ) : ℝ) at h'
  exact_mod_cast h'

/-- Both the parameter and the positive normalized quotient can exceed
independently prescribed bounds. E can encode the excluded primes by a product. -/
theorem positive_quotient (F : ℤ[X]) (hzero : F.eval 0=1) (hlc : 0 < F.leadingCoeff)
    {M E : ℕ} (hM : 1<M) (hsq : Squarefree M) (hME : M.Coprime E)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) (A B : ℕ) :
    ∃ T b : ℕ, A<T ∧ B<b ∧ E∣T ∧ F.eval (T:ℤ)=(M:ℤ)*b ∧
      (b:ℤ) ≡ u [ZMOD (M:ℤ)] ∧ b.Coprime M ∧ b.Coprime E ∧
      ∀ p ∈ M.primeFactors, (F.eval (T:ℤ)).natAbs.factorization p=1 := by
  have hdeg : 0 < F.degree := by
    by_contra! hc
    have hconst := Polynomial.eq_C_of_degree_le_zero hc
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : M≠1)
    obtain ⟨a,_,hder⟩ := hroot p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
    rw [hconst,derivative_C,eval_zero] at hder
    exact hder (dvd_zero _)
  obtain ⟨r,hr⟩ := quotient_progression F hzero hsq hME hroot u hu
  obtain ⟨N,hgrow⟩ := polynomial_growth F hdeg hlc (M*B)
  have hE : 0 < E := by
    by_contra! h
    have h0 : E=0 := by omega
    simp [h0] at hME
    omega
  let j := max (A+1) N
  let T := r+M^2*E*j
  have hj : j≤T := by
    have hw : 1≤M^2*E := Nat.mul_pos (pow_pos (by omega) _) hE
    have h := Nat.mul_le_mul_right j hw
    dsimp [T]; omega
  obtain ⟨hd,b,hval,hbu,hbM,hbE⟩ := hr j
  have hf := hgrow T ((le_max_right _ _).trans hj)
  have hbe : (B:ℤ)<b := by
    rw [show F.eval (T:ℤ)=(M:ℤ)*b from hval] at hf
    push_cast at hf
    exact (mul_lt_mul_iff_right₀ (by exact_mod_cast (show 0<M by omega) : (0:ℤ)<M)).mp hf
  have hb0 : 0 ≤ b := by omega
  refine ⟨T,b.toNat,by have := (le_max_left (A+1) N).trans hj; omega,by omega,hd,?_,?_,?_,?_,?_⟩
  · rw [Int.toNat_of_nonneg hb0]; exact hval
  · simpa [Int.toNat_of_nonneg hb0] using hbu
  · apply Nat.isCoprime_iff_coprime.mp; simpa [Int.toNat_of_nonneg hb0] using hbM
  · apply Nat.isCoprime_iff_coprime.mp; simpa [Int.toNat_of_nonneg hb0] using hbE
  · exact fun _ hp => exact_order hsq hval hbM (by omega) hp

end Erdos396.NormalizedCRT
end QuotientSupplySource

section ExclusiveRootsSource
/- Resultant exclusion for every prime dividing the normalized factor. -/
namespace Erdos396.NormalizedCRT
open Polynomial

/-- A prime dividing b, and hence F(T), cannot divide G(T) whenever
the fixed excluded integer contains |Res(F,G)|. -/
theorem exclusive_root {F G : ℤ[X]} {T b E p : ℕ}
    (hdeg : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0)
    (hf : (b:ℤ) ∣ F.eval (T:ℤ)) (hc : b.Coprime E)
    (hres : (F.resultant G F.natDegree G.natDegree).natAbs ∣ E)
    (hp : p.Prime) (hpb : p∣b) :
    (p:ℤ) ∣ F.eval (T:ℤ) ∧ ¬(p:ℤ) ∣ G.eval (T:ℤ) := by
  have hpf : (p:ℤ)∣F.eval (T:ℤ) := (show (p:ℤ)∣(b:ℤ) by exact_mod_cast hpb).trans hf
  refine ⟨hpf,?_⟩
  intro hpg
  obtain ⟨u,v,_,_,heq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl hdeg
  have he := congrArg (Polynomial.eval (T:ℤ)) heq
  simp only [eval_add,eval_mul,eval_C] at he
  have divides : (p:ℤ) ∣ F.resultant G F.natDegree G.natDegree := he ▸
    dvd_add (dvd_mul_of_dvd_left hpf _) (dvd_mul_of_dvd_left hpg _)
  have hE := (Int.natCast_dvd.mp divides).trans hres
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpb hE) hc

/-- The exact cyclotomic-style application with several competing
polynomials. Coprimality with one prescribed E protects all roots. -/
theorem simple_exclusive_roots {F : ℤ[X]} {others : Finset ℤ[X]} {T b E : ℕ}
    (hdeg : F.natDegree ≠ 0) (hf : (b:ℤ) ∣ F.eval (T:ℤ)) (hc : b.Coprime E)
    (hder : (F.resultant F.derivative F.natDegree F.derivative.natDegree).natAbs ∣ E)
    (hother : ∀ G ∈ others, (F.resultant G F.natDegree G.natDegree).natAbs ∣ E) :
    ∀ p : ℕ, p.Prime → p∣b → (p:ℤ)∣F.eval (T:ℤ) ∧ ¬(p:ℤ)∣F.derivative.eval (T:ℤ) ∧
      ∀ G ∈ others, ¬(p:ℤ)∣G.eval (T:ℤ) := by
  intro p hp hpb
  have h := exclusive_root (Or.inl hdeg) hf hc hder hp hpb
  exact ⟨h.1,h.2,fun G hG => (exclusive_root (Or.inl hdeg) hf hc (hother G hG) hp hpb).2⟩

/-- For exclusion of prime factors of the quotient, E and M may overlap:
the primes shared by E and M are already excluded by the prescribed unit u. -/
theorem positive_quotient_avoiding (F : ℤ[X]) (hzero : F.eval 0=1) (hlc : 0 < F.leadingCoeff)
    {M E : ℕ} (hM : 1<M) (hsq : Squarefree M) (hE : E≠0)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) (A B : ℕ) :
    ∃ T b : ℕ, A<T ∧ B<b ∧ F.eval (T:ℤ)=(M:ℤ)*b ∧
      (b:ℤ) ≡ u [ZMOD (M:ℤ)] ∧ b.Coprime M ∧ b.Coprime E ∧
      ∀ p ∈ M.primeFactors, (F.eval (T:ℤ)).natAbs.factorization p=1 := by
  classical
  let S := E.primeFactors.filter fun p => ¬p∣M
  let C := S.prod id
  have hmc : M.Coprime C := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp hp
    exact ((Nat.mem_primeFactors.mp he).1.coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨T,b,ht,hb,_,hf,hbu,hbM,hbC,hp⟩ := positive_quotient F hzero hlc hM hsq hmc hroot u hu A B
  refine ⟨T,b,ht,hb,hf,hbu,hbM,Nat.coprime_of_dvd ?_,hp⟩
  intro p hprime hpb hpe
  by_cases hpm : p∣M
  · exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hpb hpm) hbM
  · have hm : p∈S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hpe,hE⟩,hpm⟩
    have hpc : p∣C := Finset.dvd_prod_of_mem id hm
    exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hpb hpc) hbC


end Erdos396.NormalizedCRT
end ExclusiveRootsSource

section ExclusiveMultipliersSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.NormalizedCRT

/-- Independent finite choices can avoid the primes in all previously chosen cofactors. -/
private theorem choose_coprime_family {ι : Type*} (s : Finset ι) (P : ι → ℕ → ℕ → Prop)
    (supply : ∀ i ∈ s, ∀ E : ℕ, E ≠ 0 →
      ∃ t b : ℕ, 0 < b ∧ P i t b ∧ b.Coprime E) {D : ℕ} (hD : D ≠ 0) :
    ∃ T b : ι → ℕ, (∀ i ∈ s, 0 < b i ∧ P i (T i) (b i) ∧ (b i).Coprime D) ∧
      (s : Set ι).Pairwise (fun i j ↦ (b i).Coprime (b j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, fun _ ↦ 1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T, b, hs, hpair⟩ := ih (fun j hj ↦ supply j (mem_insert_of_mem hj))
    have hpos : ∏ j ∈ s, b j ≠ 0 := prod_ne_zero_iff.mpr (fun j hj ↦ (hs j hj).1.ne')
    obtain ⟨t, v, hv, hP, hc⟩ := supply i (mem_insert_self i s) (D * ∏ j ∈ s, b j)
      (mul_ne_zero hD hpos)
    have hco := Nat.coprime_mul_iff_right.mp hc
    have hj (j : ι) (hj : j ∈ s) : j ≠ i := fun he ↦ hi (he ▸ hj)
    refine ⟨Function.update T i t, Function.update b i v, ?_, ?_⟩
    · intro j hmem
      rcases mem_insert.mp hmem with rfl | h
      · simpa using And.intro hv (And.intro hP hco.1)
      · simpa [Function.update_of_ne (hj j h)] using hs j h
    · intro j hj' k hk' hne
      rcases mem_insert.mp hj' with rfl | hjs
      · have hks := mem_of_mem_insert_of_ne hk' hne.symm
        simpa [Function.update_of_ne (hj k hks)] using (Nat.coprime_prod_right_iff.mp hco.2 k hks)
      rcases mem_insert.mp hk' with rfl | hks
      · simpa [Function.update_of_ne (hj j hjs)] using (Nat.coprime_prod_right_iff.mp hco.2 j hjs).symm
      · simpa [Function.update_of_ne (hj k hks), Function.update_of_ne (hj j hjs)]
          using hpair hjs hks hne

structure MultiplierFamily {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (u : ι → ℤ)
    (M D : ℕ) (T b : ι → ℕ) : Prop where
  gt_one : ∀ i ∈ s, 1 < b i
  eval_eq : ∀ i ∈ s, (F i).eval (T i : ℤ) = (M : ℤ) * b i
  residue : ∀ i ∈ s, (b i : ℤ) ≡ u i [ZMOD (M : ℤ)]
  coprime_base : ∀ i ∈ s, (b i).Coprime M
  coprime_avoid : ∀ i ∈ s, (b i).Coprime D
  pairwise : (s : Set ι).Pairwise (fun i j ↦ (b i).Coprime (b j))
  exclusive : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p : ℕ, p.Prime → p ∣ b i →
    ¬ (p : ℤ) ∣ (F j).eval (T i : ℤ)

/-- Positive prescribed cofactor residues for all rows, together with their exclusive root
parameters. The excluded integer D may have prime divisors in common with M. -/
theorem allocate_exclusive_multipliers {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (u : ι → ℤ)
    {M D : ℕ} (hM : 1 < M) (hsq : Squarefree M) (hD : D ≠ 0)
    (hzero : ∀ i ∈ s, (F i).eval 0 = 1) (hlc : ∀ i ∈ s, 0 < (F i).leadingCoeff)
    (hdeg : ∀ i ∈ s, (F i).natDegree ≠ 0)
    (hres : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (F i).resultant (F j) (F i).natDegree (F j).natDegree ≠ 0)
    (hroot : ∀ i ∈ s, ∀ p ∈ M.primeFactors, ∃ a : ℤ,
      (p : ℤ) ∣ (F i).eval a ∧ ¬ (p : ℤ) ∣ (F i).derivative.eval a)
    (hu : ∀ i ∈ s, IsCoprime (u i) (M : ℤ)) :
    ∃ T b : ι → ℕ, MultiplierFamily s F u M D T b := by
  classical
  let R (i j : ι) := ((F i).resultant (F j) (F i).natDegree (F j).natDegree).natAbs
  let E := D * ∏ i ∈ s, ∏ j ∈ s.erase i, R i j
  have hE : E ≠ 0 := mul_ne_zero hD <| prod_ne_zero_iff.mpr fun i hi ↦
    prod_ne_zero_iff.mpr fun j hj ↦ Int.natAbs_ne_zero.mpr
      (hres i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
  let P (i : ι) (t b : ℕ) := 1 < b ∧ (F i).eval (t : ℤ) = (M : ℤ) * b ∧
    (b : ℤ) ≡ u i [ZMOD (M : ℤ)] ∧ b.Coprime M
  have hsupply (i : ι) (hi : i ∈ s) (d : ℕ) (hd : d ≠ 0) :
      ∃ t b : ℕ, 0 < b ∧ P i t b ∧ b.Coprime d := by
    obtain ⟨t,b,_,hb,hv,hr,hbM,hbd,_⟩ := positive_quotient_avoiding (F i)
      (hzero i hi) (hlc i hi) hM hsq hd (hroot i hi) (u i) (hu i hi) 0 1
    exact ⟨t,b,by omega,⟨hb,hv,hr,hbM⟩,hbd⟩
  obtain ⟨T,b,hs,hpair⟩ := choose_coprime_family s P hsupply hE
  refine ⟨T,b,⟨fun i hi ↦ (hs i hi).2.1.1, fun i hi ↦ (hs i hi).2.1.2.1,
    fun i hi ↦ (hs i hi).2.1.2.2.1, fun i hi ↦ (hs i hi).2.1.2.2.2,
    fun i hi ↦ Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) (hs i hi).2.2,
    hpair, ?_⟩⟩
  intro i hi j hj hne p hp hpb
  have hdiv : R i j ∣ E := dvd_trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm,hj⟩))
    <| dvd_trans (dvd_prod_of_mem (fun i ↦ ∏ j ∈ s.erase i, R i j) hi) (dvd_mul_left _ _)
  have hf : (b i : ℤ) ∣ (F i).eval (T i : ℤ) := ⟨M, by rw [(hs i hi).2.1.2.1, mul_comm]⟩
  exact (exclusive_root (Or.inl (hdeg i hi)) hf (hs i hi).2.2 hdiv hp hpb).2


end Erdos396.NormalizedCRT
end ExclusiveMultipliersSource

section TaylorLiftSource
/- A bounded one-step Taylor lift for an integer polynomial along an existing
arithmetic progression; no hypothesis that the derivative is a p-adic unit. -/
namespace Erdos396.TaylorLift
open Polynomial

theorem derivative_unit {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : d≠0) :
    ∃ g : ℤ, d=(p:ℤ)^(d.natAbs.factorization p)*g ∧ IsCoprime g (p:ℤ) := by
  let v := d.natAbs.factorization p
  have habs := Int.natAbs_ne_zero.mpr hd
  have hpow : (p^v:ℕ) ∣ d.natAbs := (hp.pow_dvd_iff_le_factorization habs).mpr le_rfl
  obtain ⟨g,hg⟩ := Int.natCast_dvd.mpr hpow
  push_cast at hg
  have hnot : ¬(p:ℤ)∣g := by
    rintro ⟨c,hc⟩
    have hbad : ((p^(v+1):ℕ):ℤ)∣d := ⟨c,by rw [hg,hc]; push_cast; ring⟩
    have := (hp.pow_dvd_iff_le_factorization habs).mp (Int.natCast_dvd.mp hbad)
    omega
  refine ⟨g,hg,?_⟩
  apply IsCoprime.symm
  rw [Int.isCoprime_iff_nat_coprime]
  simpa using hp.coprime_iff_not_dvd.mpr (by simpa [Int.natCast_dvd] using hnot)

/-- For any target lift y of the current output modulo p^(K+v), one bounded
choice of the parameter digit r works along its entire p^m progression.
The effective derivative d = V F'(a) already includes the initial step. -/
theorem target_class (F : ℤ[X]) {p K m v : ℕ} (hp : p.Prime)
    (a V g y : ℤ) (hd : V*F.derivative.eval a=(p:ℤ)^v*g) (hunit : IsCoprime g (p:ℤ))
    (hK : v+m≤K) (hy : y ≡ F.eval a [ZMOD (p:ℤ)^(K+v)]) :
    ∃ r : ℕ, r<p^m ∧ ∀ z : ℤ, z ≡ (r:ℤ) [ZMOD (p:ℤ)^m] →
      F.eval (a+V*(p:ℤ)^K*z) ≡ y [ZMOD (p:ℤ)^(K+v+m)] := by
  obtain ⟨h,hh⟩ := Int.modEq_iff_dvd.mp hy.symm
  obtain ⟨u,w,huw⟩ : IsCoprime g ((p:ℤ)^m) := hunit.pow_right
  let x := u*h
  have hP : (0:ℤ)<(p:ℤ)^m := pow_pos (by exact_mod_cast hp.pos) m
  let r := (x%(p:ℤ)^m).toNat
  have hr : (r:ℤ)=x%(p:ℤ)^m := Int.toNat_of_nonneg (Int.emod_nonneg _ hP.ne')
  refine ⟨r,?_,?_⟩
  · have he := hr.trans_lt (Int.emod_lt_of_pos x hP)
    exact_mod_cast he
  intro z hz
  have hzx : z ≡ x [ZMOD (p:ℤ)^m] :=
    hz.trans (by rw [hr]; exact Int.emod_emod _ _)
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp hzx
  obtain ⟨R,hR⟩ := F.binomExpansion a (V*(p:ℤ)^K*z)
  obtain ⟨c,hc⟩ : (p:ℤ)^(K+v+m) ∣ ((p:ℤ)^K)^2 := by
    rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
  apply Int.modEq_iff_dvd.mpr
  refine ⟨w*h+g*b-R*V^2*z^2*c,?_⟩
  rw [hR]
  have hlinear : y-F.eval a-(F.derivative.eval a)*(V*(p:ℤ)^K*z) =
        (p:ℤ)^(K+v+m)*(w*h+g*b) := by
    rw [pow_add _ K v] at hh
    rw [pow_add _ (K+v) m,pow_add _ K v]
    dsimp [x] at hb
    linear_combination hh - (p:ℤ)^K*z*hd + (p:ℤ)^K*(p:ℤ)^v*g*hb - (p:ℤ)^K*(p:ℤ)^v*h*huw
  linear_combination hlinear - R*V^2*z^2*hc

end Erdos396.TaylorLift
end TaylorLiftSource

section FixedPrimeBlockSource
/- Simultaneous high carry digits for bounded shifts of a polynomial value.
The carry-counting argument is the finite interval form of Kummer's formula,
as in the independent Aligned727 window comparison. -/
namespace Erdos396.TaylorLift
open Polynomial Finset

private theorem carry_interval {p n B s : ℕ} (hp : p.Prime)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ s → p^(B+i) ≤ 2*(n%p^(B+i))) :
    s ≤ n.centralBinom.factorization p := by
  let b := max (B+s+1) (Nat.log p (n+n)+1)
  have hlog : Nat.log p (n+n) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hlog]
  have hs : Ico (B+1) (B+s+1) ⊆
      (Ico 1 b).filter (fun i => p^i  ≤  n%p^i+n%p^i) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,?_⟩
    simpa only [show B+(i-B)=i by omega,two_mul] using h (i-B) (by omega) (by omega)
  simpa using Finset.card_le_card hs

private theorem negative_block {p n c B s : ℕ} (hp : p.Prime)
    (hc : 0  <  c) (hs : 2*c ≤ p^B) (hd : p^(B+s) ∣ n+c) :
    (∀ i : ℕ, 1 ≤ i → i ≤ s → p^(B+i) ≤ 2*(n%p^(B+i))) ∧
      s ≤ n.centralBinom.factorization p := by
  suffices h : ∀ i : ℕ, 1 ≤ i → i ≤ s → p^(B+i) ≤ 2*(n%p^(B+i)) from ⟨h,carry_interval hp h⟩
  intro i _ hi
  let q := p^(B+i)
  have hq : 2*c ≤ q := hs.trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hdiv : q ∣ n+c := (pow_dvd_pow p (by omega : B+i ≤ B+s)).trans hd
  have hm : n+c ≡ (q-c)+c [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : c ≤ q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hdiv).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have he₀ : n%q = (q-c)%q := Nat.ModEq.add_right_cancel' c hm
  have he : n%q = q-c := he₀.trans (Nat.mod_eq_of_lt (by omega))
  change q  ≤  2*(n%q)
  omega

/-- The entire original parameter class may already impose other local
conditions. The new relative residue is less than p^(s+3), and the new step
is the old step times p^(K+s+3). The common s Kummer levels are explicit. -/
theorem fixed_prime_block (F : ℤ[X]) {p : ℕ} (hp : p.Prime) (a V : ℤ)
    (hd : V*F.derivative.eval a  ≠  0) (s J K : ℕ)
    (hK : (V*F.derivative.eval a).natAbs.factorization p+(s+3) ≤ K)
    (hJ : J ≤ p^(K+(V*F.derivative.eval a).natAbs.factorization p)) :
    let v := (V*F.derivative.eval a).natAbs.factorization p
    ∃ r : ℕ, r < p^(s+3) ∧ ∀ z : ℤ, z ≡ (r:ℤ) [ZMOD (p:ℤ)^(s+3)] →
      ∀ j : ℤ, -(J:ℤ) ≤ j → j ≤ (J:ℤ) → ∀ n : ℕ, (n:ℤ)=F.eval (a+V*(p:ℤ)^K*z)+j →
        (∀ i : ℕ, 1 ≤ i → i ≤ s → p^(K+v+3+i)  ≤  2*(n%p^(K+v+3+i))) ∧
          s ≤ n.centralBinom.factorization p := by
  let v := (V*F.derivative.eval a).natAbs.factorization p
  let P := (p:ℤ)^(K+v)
  let low := F.eval a%P
  let y := low-2*P
  have hP : 0  <  P := pow_pos (by exact_mod_cast hp.pos) _
  have hlo : 0 ≤ low := Int.emod_nonneg _ hP.ne'
  have hhi : low < P := Int.emod_lt_of_pos _ hP
  have hJ' : (J:ℤ) ≤ P := by dsimp [P,v]; exact_mod_cast hJ
  have hy : y ≡ F.eval a [ZMOD P] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨F.eval a/P+2,?_⟩
    dsimp [y,low]
    nlinarith only [Int.emod_add_ediv_mul (F.eval a) P]
  obtain ⟨g,hg,hu⟩ := derivative_unit hp hd
  obtain ⟨r,hr,hclass⟩ := target_class F hp a V g y hg hu hK hy
  refine ⟨r,hr,?_⟩
  intro z hz j hj₁ hj₂ n hn
  let c := (-y-j).toNat
  have hci : (c:ℤ) = -y-j := Int.toNat_of_nonneg (by dsimp [y]; omega)
  have hc : 0 < c := by dsimp [y] at hci; omega
  have hc3 : c  ≤  3*p^(K+v) := by
    have : (c:ℤ)  ≤  3*P := by dsimp [y] at hci; omega
    dsimp [P] at this
    exact_mod_cast this
  have hs : 2*c ≤ p^(K+v+3) := calc
    2*c  ≤  (p^(K+v))*6 := by omega
    _  ≤  (p^(K+v))*(p^3) := Nat.mul_le_mul_left _ ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left hp.two_le _))
    _ = _ := (pow_add p (K+v) 3).symm
  have hz' := Int.modEq_iff_dvd.mp (hclass z hz).symm
  have hdiv : p^(K+v+3+s) ∣ n+c := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    rw [show K+v+3+s=K+v+(s+3) by omega,hn,hci]
    convert hz' using 1
    ring
  exact negative_block hp hc hs hdiv

end Erdos396.TaylorLift
end FixedPrimeBlockSource

section IntegralAPSource
/- Clearing a fixed denominator after the initial affine specialization. -/
namespace Erdos396.TaylorLift
open Polynomial

theorem integral_on_progression (F : ℤ[X]) {a V M : ℤ}
    (ha : M ∣ F.eval a) (hV : M ∣ V) :
    ∃ G : ℤ[X], C M * G = F.comp (C a + C V*X) ∧
      (∀ x : ℤ, M*G.eval x = F.eval (a+V*x)) ∧
      M*G.derivative.eval 0=V*F.derivative.eval a := by
  obtain ⟨Q,hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p:=F) (a:=a)
  obtain ⟨b,hb⟩ := ha
  obtain ⟨w,hw⟩ := hV
  let W : ℤ[X] := C a + C V*X
  let G : ℤ[X] := C b + C w*X*Q.comp W
  have hcomp := congrArg (fun H : ℤ[X] => H.comp W) hQ
  simp only [sub_comp,C_comp,mul_comp,X_comp] at hcomp
  have heq : C M * G = F.comp W := by
    rw [hb,map_mul] at hcomp
    dsimp [G,W] at hcomp ⊢
    rw [hw,map_mul] at hcomp ⊢
    linear_combination -hcomp
  refine ⟨G,heq,?_,?_⟩
  · intro x
    simpa [W] using congrArg (Polynomial.eval x) heq
  · have h := congrArg (fun H : ℤ[X] => H.derivative.eval 0) heq
    simpa [W,derivative_comp,derivative_add,mul_comm] using h

end Erdos396.TaylorLift
end IntegralAPSource

section FiniteCarryFamilySource
/- A single bounded class for all prescribed primes, including primes
dividing an initial step or a polynomial denominator. -/
namespace Erdos396.TaylorLift
open Polynomial Finset

def depth (d : ℤ) (p s J : ℕ) : ℕ :=
  max (d.natAbs.factorization p + (s+3)) (Nat.log p J+1)

def period (d : ℤ) (p s J : ℕ) : ℕ := p^(depth d p s J+(s+3))

private theorem prime_class (F : ℤ[X]) (a V : ℤ) {p : ℕ} (hp : p.Prime)
    (hd : V*F.derivative.eval a ≠ 0) (s J : ℕ) :
    ∃ R : ℕ, R < period (V*F.derivative.eval a) p s J ∧
      ∀ x : ℕ, x ≡ R [MOD period (V*F.derivative.eval a) p s J] →
        ∀ j : ℤ, -(J:ℤ) ≤ j → j ≤ (J:ℤ) → ∀ n : ℕ,
          (n:ℤ)=F.eval (a+V*x)+j → s ≤ n.centralBinom.factorization p := by
  let d := V*F.derivative.eval a
  let v := d.natAbs.factorization p
  let K := depth d p s J
  have hK : v+(s+3) ≤ K := le_max_left _ _
  have hJ : J ≤ p^(K+v) := (Nat.lt_pow_succ_log_self hp.one_lt J).le.trans
    (Nat.pow_le_pow_right hp.pos ((le_max_right _ _).trans (Nat.le_add_right K v)))
  obtain ⟨r,hr,h⟩ := fixed_prime_block F hp a V hd s J K hK hJ
  refine ⟨p^K*r,?_,?_⟩
  · change p^K*r < p^(K+(s+3))
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left hr (pow_pos hp.pos _)
  intro x hx j hlo hhi n hn
  have hx' : (x:ℤ) ≡ (p:ℤ)^K*r [ZMOD (p:ℤ)^(K+(s+3))] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr hx
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hx'
  let z := (r:ℤ)-(p:ℤ)^(s+3)*k
  have heq : (x:ℤ)=(p:ℤ)^K*z := by
    dsimp [z]; rw [pow_add] at hk; nlinarith only [hk]
  have hz : z ≡ (r:ℤ) [ZMOD (p:ℤ)^(s+3)] := Int.modEq_iff_dvd.mpr ⟨k,by dsimp [z]; ring⟩
  exact (h z hz j hlo hhi n (by rwa [heq,← mul_assoc] at hn)).2

/-- For a finite set of primes, the input step multiplier Q is the product
of the explicit prime-power periods. R is reduced modulo Q. -/
theorem finite_carries (F : ℤ[X]) (a V : ℤ) (hd : V*F.derivative.eval a ≠ 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (s : ℕ → ℕ) (J : ℕ) :
    let Q := ∏ p ∈ S, period (V*F.derivative.eval a) p (s p) J
    ∃ R : ℕ, R < Q ∧ ∀ k : ℕ, ∀ p ∈ S, ∀ j : ℤ, -(J:ℤ) ≤ j → j ≤ (J:ℤ) →
      ∀ n : ℕ, (n:ℤ)=F.eval (a+V*((R+Q*k:ℕ):ℤ))+j → s p ≤ n.centralBinom.factorization p := by
  classical
  let d := V*F.derivative.eval a
  let P (p : ℕ) := period d p (s p) J
  let Q := S.prod P
  have per (p : ℕ) (hp : p∈S) := prime_class F a V (hS p hp) hd (s p) J
  choose r hr h using per
  let residue (p : ℕ) := if hp : p∈S then r p hp else 0
  have hpos : ∀ p ∈ S, P p ≠ 0 := fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  have hpair : (S : Set ℕ).Pairwise (fun p q => (P p).Coprime (P q)) := by
    intro p hp q hq hne
    exact (((hS p hp).coprime_iff_not_dvd.mpr (fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hdvd))).pow_left _).pow_right _
  let crt := Nat.chineseRemainderOfFinset residue P S hpos hpair
  refine ⟨crt.val,Nat.chineseRemainderOfFinset_lt_prod residue P hpos hpair,?_⟩
  intro k p hp j hlo hhi n hn
  have hdvd : P p ∣ Q := Finset.dvd_prod_of_mem P hp
  have hq : crt.val+Q*k ≡ crt.val [MOD Q] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  have ht : crt.val+Q*k ≡ r p hp [MOD P p] := by
    have h' := (hq.of_dvd hdvd).trans (crt.property p hp)
    simpa only [residue,dif_pos hp] using h'
  exact h p hp (crt.val+Q*k) ht j hlo hhi n hn

/-- Clearing a denominator on a pre-existing integral progression causes
the derivative valuation in the period to use V F'(a) / M. The input
progression remains a subset of a+Vℕ. All covering constraints previously
uniform on that class persist under this refinement. -/
theorem finite_rational_carries (F : ℤ[X]) (a V M : ℤ) (hM : M≠0)
    (ha : M ∣ F.eval a) (hV : M ∣ V) (hd : V*F.derivative.eval a ≠ 0)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (s : ℕ → ℕ) (J : ℕ) :
    let d := V*F.derivative.eval a/M
    let Q := ∏ p ∈ S, period d p (s p) J
    ∃ R : ℕ, R < Q ∧ ∀ k : ℕ, ∀ p ∈ S, ∀ j : ℤ, -(J:ℤ) ≤ j → j ≤ (J:ℤ) →
      ∀ n : ℕ, M*((n:ℤ)-j)=F.eval (a+V*((R+Q*k:ℕ):ℤ)) →
        s p ≤ n.centralBinom.factorization p := by
  obtain ⟨G,_,hG,hder⟩ := integral_on_progression F ha hV
  have he : 1*G.derivative.eval 0=V*F.derivative.eval a/M := by
    rw [← hder,Int.mul_ediv_cancel_left _ hM,one_mul]
  have hnon : 1*G.derivative.eval 0≠0 := by
    intro h
    rw [one_mul] at h
    exact hd (by rw [← hder,h,mul_zero])
  obtain ⟨R,hR,hw⟩ := finite_carries G 0 1 hnon S hS s J
  rw [he] at hR hw
  refine ⟨R,hR,?_⟩
  intro k p hp j hlo hhi n hn
  apply hw k p hp j hlo hhi n
  simp only [one_mul,zero_add]
  have hc := (mul_left_cancel₀ hM (hn.trans (hG _).symm))
  linarith only [hc]

end Erdos396.TaylorLift
end FiniteCarryFamilySource

section FrozenValuationsSource
/- The progression keeps previous finite valuations, and a positive polynomial
numerator has actual arbitrarily large nonnegative binomial indices on it. -/
namespace Erdos396.TaylorLift
open Polynomial Finset Filter Topology

/-- Freezing one digit past the current valuation preserves it on the initial
parameter class and therefore on every Taylor refinement of that class. -/
theorem frozen_valuation (G : ℤ[X]) {p : ℕ} (hp : p.Prime) (a V : ℤ)
    (h0 : G.eval a ≠ 0)
    (hV : (p:ℤ)^((G.eval a).natAbs.factorization p+1) ∣ V) (x : ℤ) :
    (G.eval (a+V*x)).natAbs.factorization p = (G.eval a).natAbs.factorization p := by
  let v := (G.eval a).natAbs.factorization p
  let out := G.eval (a+V*x)
  have haf : (G.eval a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have he : (G.eval a) ≡ out [ZMOD (p:ℤ)^(v+1)] := by
    apply Int.modEq_iff_dvd.mpr
    apply dvd_trans _ (Polynomial.sub_dvd_eval_sub (a+V*x) a G)
    simpa only [add_sub_cancel_left] using (dvd_mul_of_dvd_left hV x)
  have equiv (k : ℕ) (hk : k ≤ v+1) :
      p^k ∣ (G.eval a).natAbs ↔ p^k ∣ out.natAbs := by
    rw [← Int.natCast_dvd,← Int.natCast_dvd]
    push_cast
    exact (he.of_dvd (pow_dvd_pow _ hk)).dvd_iff
  have hv : p^v ∣ out.natAbs := (equiv _ (by omega)).mp
    ((hp.pow_dvd_iff_le_factorization haf).mpr le_rfl)
  have hnv : ¬p^(v+1) ∣ out.natAbs := fun h =>
    Nat.not_succ_le_self v ((hp.pow_dvd_iff_le_factorization haf).mp ((equiv _ le_rfl).mpr h))
  have hn : out.natAbs ≠ 0 := by intro h; apply hnv; rw [h]; exact dvd_zero _
  have h₁ := (hp.pow_dvd_iff_le_factorization hn).mp hv
  have h₂ : ¬v+1 ≤ out.natAbs.factorization p := fun h =>
    hnv ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  change out.natAbs.factorization p=v
  omega

private theorem int_growth (F : ℤ[X]) (hdeg : 0 < F.degree) (hlc : 0 < F.leadingCoeff) (B : ℤ) :
    ∃ A : ℤ, ∀ t ≥ A, B < F.eval t := by
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hdeg' : 0 < (F.map g).degree := by rwa [degree_map_eq_of_injective hg]
  have hlc' : 0 ≤ (F.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hg]; change 0 ≤ (F.leadingCoeff:ℝ); exact_mod_cast hlc.le
  have ht : Tendsto (fun t : ℤ => g t) atTop atTop := by
    simpa [g] using (tendsto_intCast_atTop_atTop (R := ℝ))
  have h := (((F.map g).tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc').comp ht).eventually
    (eventually_gt_atTop (B:ℝ))
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  refine ⟨A,fun t h => ?_⟩
  have h' := hA t h
  change (B:ℝ) < (F.map g).eval (g t) at h'
  rw [eval_map_apply] at h'
  change (B:ℝ) < ((F.eval t : ℤ) : ℝ) at h'
  exact_mod_cast h'

/-- On one explicit progression, every sufficiently large parameter supplies
actual nonnegative indices N, N+1, ..., N+J with all prescribed valuations.
The lower bound A for N is arbitrary. -/
theorem positive_rational_family (F : ℤ[X]) (a V M : ℤ) (hM : 0 < M) (hV : 0 < V)
    (ha : M ∣ F.eval a) (hVd : M ∣ V) (hd : V*F.derivative.eval a ≠ 0)
    (hdeg : 0 < F.degree) (hlc : 0 < F.leadingCoeff)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (s : ℕ → ℕ) (J : ℕ) :
    let d := V*F.derivative.eval a/M
    let Q := ∏ p ∈ S, period d p (s p) J
    ∃ R : ℕ, R < Q ∧ ∀ A : ℕ, ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      A < N ∧ M*N=F.eval (a+V*((R+Q*k:ℕ):ℤ)) ∧
        ∀ p ∈ S, ∀ j ≤ J, s p ≤ (N+j).centralBinom.factorization p := by
  let d := V*F.derivative.eval a/M
  let Q := ∏ p ∈ S, period d p (s p) J
  obtain ⟨R,hR,hw⟩ := finite_rational_carries F a V M hM.ne' ha hVd hd S hS s J
  obtain ⟨G,_,heval,_⟩ := integral_on_progression F ha hVd
  refine ⟨R,hR,?_⟩
  intro A
  obtain ⟨B,hB⟩ := int_growth F hdeg hlc (M*(A:ℤ))
  apply eventually_atTop.mpr
  refine ⟨(B-a).toNat,?_⟩
  intro k hk
  let x : ℤ := ((R+Q*k:ℕ):ℤ)
  have hQ : 1 ≤ Q := Nat.zero_lt_of_lt hR
  have hx : (k:ℤ) ≤ x := by
    have h := Nat.mul_le_mul_right k hQ
    have : k ≤ R+Q*k := by omega
    dsimp [x]; exact_mod_cast this
  have ht : B≤a+V*x := by
    have hb : B-a ≤ (k:ℤ) := by omega
    have hx0 : 0≤x := by dsimp [x]; positivity
    have hh := mul_le_mul_of_nonneg_right (show 1≤V by omega) hx0
    linarith
  have hlarge := hB _ ht
  rw [← heval x] at hlarge
  have hg : (A:ℤ)<G.eval x := (mul_lt_mul_iff_right₀ hM).mp hlarge
  have hnat : ((G.eval x).toNat:ℤ)=G.eval x := Int.toNat_of_nonneg (by omega)
  refine ⟨(G.eval x).toNat,by omega,?_,?_⟩
  · rw [hnat]; exact heval x
  · intro p hp j hj
    apply hw k p hp (j:ℤ) (by omega) (by exact_mod_cast hj) ((G.eval x).toNat+j)
    rw [Nat.cast_add]
    rw [hnat,add_sub_cancel_right]
    exact heval x

end Erdos396.TaylorLift
end FrozenValuationsSource

section MultiplierProgressionSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.NormalizedCRT

/-- On this common progression the selected cofactor has its prescribed full valuation
in its own row. The other rows are units at every prime of that cofactor, and the
parameter remains in any previously prescribed class modulo D. -/
theorem MultiplierFamily.frozen_progression {ι : Type*} {s : Finset ι}
    {F : ι → ℤ[X]} {u : ι → ℤ} {M D : ℕ} {T b : ι → ℕ}
    (w : MultiplierFamily s F u M D T b) (hM : M ≠ 0) (hD : D ≠ 0) (a : ℕ) :
    let V := D * ∏ i ∈ s, (b i)^2
    ∃ r : ℕ, r < V ∧ ∀ k : ℕ, let n := r + V*k
      n ≡ a [MOD D] ∧ ∀ i ∈ s, n ≡ T i [MOD (b i)^2] ∧
        ∀ p : ℕ, p.Prime → p ∣ b i →
          ((F i).eval (n : ℤ)).natAbs.factorization p = (b i).factorization p ∧
          ∀ j ∈ s, i ≠ j → ¬(p : ℤ) ∣ (F j).eval (n : ℤ) := by
  classical
  let Q := ∏ i ∈ s, (b i)^2
  let V := D*Q
  have hb (i : ι) (hi : i ∈ s) : b i ≠ 0 := by have := w.gt_one i hi; omega
  have hbpow (i : ι) (hi : i ∈ s) : (b i)^2 ≠ 0 := pow_ne_zero _ (hb i hi)
  have hpairs : (s : Set ι).Pairwise (fun i j ↦ ((b i)^2).Coprime ((b j)^2)) :=
    fun i hi j hj hne ↦ ((w.pairwise hi hj hne).pow_left 2).pow_right 2
  let row := Nat.chineseRemainderOfFinset T (fun i ↦ (b i)^2) s hbpow hpairs
  have hDQ : D.Coprime Q := Nat.coprime_prod_right_iff.mpr fun i hi ↦
    ((w.coprime_avoid i hi).symm.pow_right 2)
  let crt := Nat.chineseRemainder hDQ a row.val
  refine ⟨crt.val, Nat.chineseRemainder_lt_mul hDQ a row.val hD
    (prod_ne_zero_iff.mpr hbpow), ?_⟩
  intro k
  let n := crt.val + V*k
  have hn : n ≡ crt.val [MOD V] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
  refine ⟨(hn.of_dvd (dvd_mul_right _ _)).trans crt.property.1, ?_⟩
  intro i hi
  have hbiQ : (b i)^2 ∣ Q := dvd_prod_of_mem _ hi
  have hnt : n ≡ T i [MOD (b i)^2] := ((hn.of_dvd (dvd_mul_left _ _)).trans
    crt.property.2).of_dvd hbiQ |>.trans (row.property i hi)
  refine ⟨hnt, ?_⟩
  intro p hp hpb
  have hpM : ¬ p ∣ M := fun hd ↦
    (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpb hd) (w.coprime_base i hi)
  have hval : ((F i).eval (T i : ℤ)).natAbs.factorization p = (b i).factorization p := by
    rw [w.eval_eq i hi, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.factorization_mul hM (hb i hi), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpM, zero_add]
  have hpPow : p^((b i).factorization p + 1) ∣ (b i)^2 := by
    rw [pow_succ, pow_two]
    exact mul_dvd_mul ((hp.pow_dvd_iff_le_factorization (hb i hi)).mpr le_rfl) hpb
  have hz : (T i : ℤ) ≡ (n : ℤ) [ZMOD (b i : ℤ)^2] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr hnt.symm
  obtain ⟨z,hz'⟩ := Int.modEq_iff_dvd.mp hz
  have he : (n : ℤ) = (T i : ℤ) + (b i : ℤ)^2 * z := by linarith only [hz']
  constructor
  · have h0 : (F i).eval (T i : ℤ) ≠ 0 := by
      rw [w.eval_eq i hi]; exact_mod_cast mul_ne_zero hM (hb i hi)
    have hmod : (p : ℤ)^(((F i).eval (T i : ℤ)).natAbs.factorization p + 1) ∣
        (b i : ℤ)^2 := by rw [hval]; exact_mod_cast hpPow
    change ((F i).eval (n : ℤ)).natAbs.factorization p = _
    rw [he, Erdos396.TaylorLift.frozen_valuation (F i) hp _ _ h0 hmod, hval]
  · intro j hj hij hdiv
    have hpd : p ∣ (b i)^2 := hpb.trans (by rw [pow_two]; exact dvd_mul_right _ _)
    have hcon : (T i : ℤ) ≡ (n : ℤ) [ZMOD (p : ℤ)] := hz.of_dvd (by exact_mod_cast hpd)
    exact w.exclusive i hi j hj hij p hp hpb ((eval_modEq (F j) hcon).dvd_iff.mpr hdiv)


end Erdos396.NormalizedCRT
end MultiplierProgressionSource

section InitialCofactorsSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.NormalizedCRT

/-- Pick a positive integer in a prescribed class, beyond any lower bound, where
every member of a finite family is nonzero. Includes numerators and derivatives. -/
theorem initial_sample {ι : Type*} (s : Finset ι) (F : ι → ℤ[X])
    (hF : ∀ i ∈ s, F i ≠ 0) (a D K : ℕ) (hD : 0 < D) :
    ∃ t : ℕ, K < t ∧ t ≡ a [MOD D] ∧ ∀ i ∈ s, (F i).eval (t : ℤ) ≠ 0 := by
  classical
  let f := ∏ i ∈ s, F i
  have hf : f ≠ 0 := prod_ne_zero_iff.mpr hF
  obtain ⟨B,hB⟩ := (finite_setOfPred_isRoot hf).bddAbove
  obtain ⟨j,hj⟩ := exists_nat_gt B
  let k := max j (K+1)
  let t := a+D*k
  have hkt : k ≤ t := by
    have := Nat.mul_le_mul_right k hD
    dsimp [t]; omega
  have hBt : B < (t : ℤ) := lt_of_lt_of_le hj (by exact_mod_cast (le_max_left j (K+1)).trans hkt)
  refine ⟨t,by have := (le_max_right j (K+1)).trans hkt; omega,
    Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _), ?_⟩
  intro i hi he
  apply hBt.not_ge
  apply hB
  change f.eval (t : ℤ) = 0
  simp only [f, eval_prod]
  exact Finset.prod_eq_zero hi he

/-- The part of n supported on S. Only the existing prime exponents of n contribute. -/
noncomputable def initialPart (S : Finset ℕ) (n : ℕ) : ℕ :=
  (n.factorization.filter (· ∈ S)).prod (· ^ ·)

theorem initialPart_spec (S : Finset ℕ) (n : ℕ) (hn : n ≠ 0) :
    initialPart S n ≠ 0 ∧ initialPart S n ∣ n ∧
    ∀ p : ℕ, (initialPart S n).factorization p = if p ∈ S then n.factorization p else 0 := by
  classical
  have hle : n.factorization.filter (· ∈ S) ≤ n.factorization := by
    intro p
    by_cases h : p ∈ S <;> simp [h]
  have hd := Nat.prod_pow_dvd_of_le_factorization hle
  refine ⟨fun h ↦ hn (zero_dvd_iff.mp (h ▸ hd)), hd, ?_⟩
  intro p
  rw [initialPart, Nat.factorization_prod_pow_eq_self_of_le_factorization hle,
    Finsupp.filter_apply]

/-- The designated prime of a row stays a unit in its initial cofactor. -/
theorem not_dvd_initialPart {S : Finset ℕ} {n p : ℕ} (hn : n ≠ 0) (h : ¬ p ∣ n) :
    ¬ p ∣ initialPart S n := fun hd ↦ h (hd.trans (initialPart_spec S n hn).2.1)

/-- An explicit common modulus freezes the old S-parts of all rows on the whole progression.
The congruence input lets any later CRT refinement use this lemma directly. -/
theorem initial_parts_frozen {ι : Type*} (s : Finset ι) (F : ι → ℤ[X]) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (a : ℕ) (ha : ∀ i ∈ s, (F i).eval (a : ℤ) ≠ 0) :
    let V := ∏ p ∈ S, p ^ (1 + ∑ i ∈ s, ((F i).eval (a : ℤ)).natAbs.factorization p)
    V ≠ 0 ∧ ∀ n : ℕ, n ≡ a [MOD V] → ∀ i ∈ s, ∀ p ∈ S,
      ((F i).eval (n : ℤ)).natAbs.factorization p =
        (initialPart S ((F i).eval (a : ℤ)).natAbs).factorization p := by
  classical
  let w (p : ℕ) := p ^ (1 + ∑ i ∈ s, ((F i).eval (a : ℤ)).natAbs.factorization p)
  let V := ∏ p ∈ S, w p
  refine ⟨prod_ne_zero_iff.mpr (fun p h ↦ pow_ne_zero _ (hp p h).ne_zero), ?_⟩
  intro n hn i hi p h
  have hdiv : p^(((F i).eval (a : ℤ)).natAbs.factorization p + 1) ∣ V := by
    have hle := Finset.single_le_sum (fun j (_ : j ∈ s) ↦
      Nat.zero_le (((F j).eval (a : ℤ)).natAbs.factorization p)) hi
    exact (pow_dvd_pow p (by omega)).trans (dvd_prod_of_mem w h)
  have he : (a : ℤ) ≡ (n : ℤ) [ZMOD (V : ℤ)] := Int.natCast_modEq_iff.mpr hn.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  have hnk : (n : ℤ) = a + (V : ℤ)*k := by linarith only [hk]
  have hmod : (p : ℤ)^(((F i).eval (a : ℤ)).natAbs.factorization p+1) ∣ (V : ℤ) :=
    by exact_mod_cast hdiv
  rw [hnk, Erdos396.TaylorLift.frozen_valuation (F i) (hp p h) _ _ (ha i hi) hmod,
    (initialPart_spec S _ (Int.natAbs_ne_zero.mpr (ha i hi))).2.2 p, if_pos h]


end Erdos396.NormalizedCRT
end InitialCofactorsSource

section CofactorSupportSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.NormalizedCRT

structure FrozenBase {ι : Type*} (s : Finset ι) (F : ι → ℤ[X])
    (A a D : ℕ) (β : ι → ℕ) : Prop where
  positive : 0 < D
  base_dvd : A ∣ D
  support : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ A
  part_pos : ∀ i ∈ s, 0 < β i
  part_dvd : ∀ i ∈ s, β i ∣ D
  part_at_origin : ∀ i ∈ s, β i ∣ ((F i).eval (a : ℤ)).natAbs
  exact : ∀ n : ℕ, n ≡ a [MOD D] → ∀ i ∈ s, ∀ p : ℕ, p.Prime → p ∣ D →
    ((F i).eval (n : ℤ)).natAbs.factorization p = (β i).factorization p

theorem prepare_frozen_base {ι : Type*} (s : Finset ι) (F : ι → ℤ[X])
    (A a : ℕ) (hA : A ≠ 0) (ha : ∀ i ∈ s, (F i).eval (a : ℤ) ≠ 0) :
    ∃ D β, FrozenBase s F A a D β := by
  classical
  let β (i : ι) := initialPart A.primeFactors ((F i).eval (a : ℤ)).natAbs
  let D := A * ∏ i ∈ s, β i
  have spec (i : ι) (hi : i ∈ s) := initialPart_spec A.primeFactors _
    (Int.natAbs_ne_zero.mpr (ha i hi))
  have hb0 (i : ι) (hi : i ∈ s) : β i ≠ 0 := (spec i hi).1
  have hsup (p : ℕ) (hp : p.Prime) (hd : p ∣ D) : p ∣ A := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact h
    obtain ⟨i,hi,hh⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    have hpos := hp.factorization_pos_of_dvd (hb0 i hi) hh
    rw [show (β i).factorization p = _ from (spec i hi).2.2 p] at hpos
    by_contra hn
    simp [Nat.mem_primeFactors, hn] at hpos
  refine ⟨D,β,⟨Nat.pos_of_ne_zero (mul_ne_zero hA (prod_ne_zero_iff.mpr hb0)),
    dvd_mul_right _ _, hsup, fun i hi ↦ Nat.pos_of_ne_zero (hb0 i hi),
    fun i hi ↦ (dvd_prod_of_mem β hi).trans (dvd_mul_left _ _),
    fun i hi ↦ (spec i hi).2.1, ?_⟩⟩
  intro n hn i hi p hp hpd
  have hpa := hsup p hp hpd
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpa,hA⟩
  have he : (β i).factorization p = ((F i).eval (a : ℤ)).natAbs.factorization p := by
    simpa only [if_pos hmem] using (spec i hi).2.2 p
  have hmod : p ^ (((F i).eval (a : ℤ)).natAbs.factorization p + 1) ∣ D := by
    rw [← he, pow_succ, mul_comm]
    exact mul_dvd_mul hpa (((hp.pow_dvd_iff_le_factorization (hb0 i hi)).mpr le_rfl).trans
      (dvd_prod_of_mem β hi))
  have hz : (a : ℤ) ≡ (n : ℤ) [ZMOD (D : ℤ)] := Int.natCast_modEq_iff.mpr hn.symm
  obtain ⟨z,hz'⟩ := Int.modEq_iff_dvd.mp hz
  have hn' : (n : ℤ) = a + (D : ℤ)*z := by linarith only [hz']
  rw [hn', Erdos396.TaylorLift.frozen_valuation (F i) hp _ _ (ha i hi) (by exact_mod_cast hmod), he]

structure FrozenFactors {ι : Type*} (s : Finset ι) (F : ι → ℤ[X])
    (D a r V : ℕ) (b : ι → ℕ) : Prop where
  residue : r ≡ a [MOD D]
  lt_period : r < V
  base_dvd : D ∣ V
  positive : ∀ i ∈ s, 0 < b i
  dvd_period : ∀ i ∈ s, b i ∣ V
  never_zero : ∀ k i, i ∈ s → (F i).eval ((r + V*k : ℕ) : ℤ) ≠ 0
  divides : ∀ k i, i ∈ s → (b i : ℤ) ∣ (F i).eval ((r + V*k : ℕ) : ℤ)
  no_extra : ∀ k i, i ∈ s → ∀ p : ℕ, p.Prime → p ∣ V →
    ¬(p : ℤ)*(b i : ℤ) ∣ (F i).eval ((r + V*k : ℕ) : ℤ)

theorem freeze_total_factors {ι : Type*} {s : Finset ι} {F : ι → ℤ[X]} {u : ι → ℤ}
    {M A a D : ℕ} {T β b : ι → ℕ} (hM : M ≠ 0) (v : FrozenBase s F A a D β)
    (w : MultiplierFamily s F u M D T b) :
    ∃ r V : ℕ, FrozenFactors s F D a r V (fun i ↦ β i * b i) := by
  classical
  let Q := ∏ i ∈ s, (b i)^2
  let V := D*Q
  obtain ⟨r,hr,hw⟩ := w.frozen_progression hM v.positive.ne' a
  have hrow (i : ι) (hi : i ∈ s) : b i ∣ Q := (show b i ∣ (b i)^2 by
    rw [pow_two]; exact dvd_mul_right _ _).trans (dvd_prod_of_mem _ hi)
  have hpos (i : ι) (hi : i ∈ s) : 0 < β i * b i :=
    Nat.mul_pos (v.part_pos i hi) (lt_trans Nat.zero_lt_one (w.gt_one i hi))
  have hdiv (i : ι) (hi : i ∈ s) : β i * b i ∣ V := mul_dvd_mul (v.part_dvd i hi) (hrow i hi)
  let N (k : ℕ) (i : ι) := ((F i).eval ((r+V*k : ℕ) : ℤ)).natAbs
  have hnz (k : ℕ) (i : ι) (hi : i ∈ s) : N k i ≠ 0 := by
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd (w.gt_one i hi).ne'
    have he := (((hw k).2 i hi).2 p hp hpb).1
    have hpos := hp.factorization_pos_of_dvd (ne_zero_of_lt (w.gt_one i hi)) hpb
    change (N k i).factorization p = _ at he
    intro hz
    simp [hz] at he
    omega
  have hval (k : ℕ) (i : ι) (hi : i ∈ s) (p : ℕ) (hp : p.Prime) (hpV : p ∣ V) :
      (N k i).factorization p = (β i * b i).factorization p := by
    rw [Nat.factorization_mul (v.part_pos i hi).ne' (ne_zero_of_lt (w.gt_one i hi)), Finsupp.add_apply]
    by_cases hpD : p ∣ D
    · have hnb : ¬ p ∣ b i := fun h ↦
        (Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hpD) (w.coprime_avoid i hi)
      rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
      exact v.exact _ (hw k).1 i hi p hp hpD
    · have hnβ : ¬ p ∣ β i := fun h ↦ hpD (h.trans (v.part_dvd i hi))
      rw [Nat.factorization_eq_zero_of_not_dvd hnβ, zero_add]
      obtain ⟨j,hj,hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((hp.dvd_mul.mp hpV).resolve_left hpD)
      have hjb := hp.dvd_of_dvd_pow hpj
      have he := ((hw k).2 j hj).2 p hp hjb
      by_cases hij : j = i
      · subst j; exact he.1
      · have hnbi : ¬p ∣ b i := fun h ↦
          (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hjb h) (w.pairwise hj hi hij)
        rw [Nat.factorization_eq_zero_of_not_dvd hnbi]
        exact Nat.factorization_eq_zero_of_not_dvd (fun h ↦ he.2 i hi hij (Int.natCast_dvd.mpr h))
  refine ⟨r,V,⟨by simpa using (hw 0).1, hr, dvd_mul_right _ _, hpos, hdiv,
    fun k i hi ↦ Int.natAbs_ne_zero.mp (hnz k i hi), ?_, ?_⟩⟩
  · intro k i hi
    apply Int.natCast_dvd.mpr
    apply (Nat.factorization_le_iff_dvd (hpos i hi).ne' (hnz k i hi)).mp
    intro p
    by_cases hm : p ∈ (β i*b i).primeFactors
    · obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
      exact (hval k i hi p hp (hd.trans (hdiv i hi))).ge
    · have hnf : (β i*b i).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa using hm)
      rw [hnf]; exact Nat.zero_le _
  · intro k i hi p hp hpV hd
    have hd' : p*(β i*b i) ∣ N k i := Int.natCast_dvd.mp (by exact_mod_cast hd)
    have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero (hpos i hi).ne')
      (hnz k i hi)).mpr hd' p
    rw [Nat.factorization_mul hp.ne_zero (hpos i hi).ne', Finsupp.add_apply,
      hp.factorization_self, hval k i hi p hp hpV] at hle
    omega


end Erdos396.NormalizedCRT
end CofactorSupportSource

section DesignatedCRTSource
/- A bounded CRT representative for all designated auxiliary primes and
the good cyclotomic quotient tests at their respective rows. -/
namespace Erdos396.GoodRoot
open Finset Polynomial

theorem compatible_residues (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (P : (p : ℕ) → ZMod p → Prop) (hg : ∀ p ∈ S, ∃ a, P p a) :
    ∃ t : ℕ, t < S.prod id ∧ ∀ p ∈ S, P p (t:ZMod p) := by
  classical
  choose a ha using hg
  let r (p : ℕ) := if hp : p∈S then (a p hp).val else 0
  have hpos : ∀ p ∈ S, id p ≠ 0 := fun p hp => (hS p hp).ne_zero
  have hpair : (S : Set ℕ).Pairwise (fun p q => (id p).Coprime (id q)) := by
    intro p hp q hq hne
    exact (hS p hp).coprime_iff_not_dvd.mpr fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hd)
  let crt := Nat.chineseRemainderOfFinset r id S hpos hpair
  refine ⟨crt.val,Nat.chineseRemainderOfFinset_lt_prod r id hpos hpair,?_⟩
  intro p hp
  have : NeZero p := ⟨(hS p hp).ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (crt.property p hp)
  rw [he]
  simpa only [r,dif_pos hp,ZMod.natCast_zmod_val] using ha p hp

theorem designated_good (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (D : ℕ) (γ m h : ℕ → ℕ)
    (hf : ∀ p ∈ S, γ p*m p = D)
    (hγ : ∀ p ∈ S, 0 < γ p) (hm : ∀ p ∈ S, 0 < m p) (hh : ∀ p ∈ S, 0 < h p)
    (hd : ∀ p ∈ S, 2*D ∣ p-1) (hsize : ∀ p ∈ S, 2*(2*h p).totient ≤ γ p) :
    ∃ t : ℕ, t < S.prod id ∧ ∀ p ∈ S, (t:ZMod p)^D = -1 ∧
      (cyclotomic (2*h p) ℤ).eval₂ (Int.castRingHom _) ((t:ZMod p)^(m p)) ≠ 0 ∧
      (integerQuotient (γ p) (h p)).eval₂ (Int.castRingHom _) ((t:ZMod p)^(m p)) ≠ 0 := by
  apply compatible_residues S hS (fun p τ => τ^D = -1 ∧
    (cyclotomic (2*h p) ℤ).eval₂ (Int.castRingHom _) (τ^(m p)) ≠ 0 ∧
    (integerQuotient (γ p) (h p)).eval₂ (Int.castRingHom _) (τ^(m p)) ≠ 0)
  intro p hp
  have : Fact p.Prime := ⟨hS p hp⟩
  rw [← hf p hp]
  exact good_cyclotomic (hγ p hp) (hm p hp) (hh p hp) (by simpa only [hf p hp] using hd p hp) (hsize p hp)

end Erdos396.GoodRoot
end DesignatedCRTSource

section UpperPhaseSource
/- The one-level Schinzel construction needs a unit square placing a
possibly nonunit, nonzero numerator in the strict upper half modulo M. -/
namespace Erdos396.Phase
open Finset

theorem negative_square {M : ℕ} (hM : Squarefree M)
    (hfour : ∀ p ∈ M.primeFactors, p%4=1) :
    ∃ t < M, M ∣ t^2+1 := by
  have hS (p : ℕ) (hp : p∈M.primeFactors) := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨t,ht,hw⟩ := GoodRoot.compatible_residues M.primeFactors hS
    (fun p (x : ZMod p) => x^2 = -1) (by
      intro p hp
      have : Fact p.Prime := ⟨hS p hp⟩
      obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by rw [hfour p hp]; decide)
      exact ⟨y,(pow_two _).trans hy.symm⟩)
  have hprod : M.primeFactors.prod id=M := Nat.prod_primeFactors_of_squarefree hM
  refine ⟨t,hprod ▸ ht,?_⟩
  rw [← hprod]
  apply Finset.prod_primes_dvd _ (fun p hp => (hS p hp).prime)
  · intro p hp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,hw p hp,neg_add_cancel]

theorem upper_square {M : ℕ} (hM : Squarefree M) (hfour : ∀ p ∈ M.primeFactors, p%4=1)
    (A : ℤ) (hn : ¬ (M:ℤ) ∣ A) :
    ∃ u : ℕ, 0 < u ∧ u ≤ M ∧ u.Coprime M ∧ (M:ℤ) < 2*((A*(u:ℤ)^2)%(M:ℤ)) := by
  have hM0 : M ≠ 0 := hM.ne_zero
  have hpos : 0 < (M:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have hodd : M%2=1 := by
    by_contra! h
    have h2 : 2 ∣ M := Nat.dvd_of_mod_eq_zero (by omega)
    have := hfour 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hM0⟩)
    omega
  by_cases hhi : (M:ℤ)<2*(A%(M:ℤ))
  · exact ⟨1,by decide,Nat.pos_of_ne_zero hM0,Nat.coprime_one_left _,by simpa using hhi⟩
  obtain ⟨t,ht,htd⟩ := negative_square hM hfour
  have htz : 0<t := by
    by_contra! hz
    have hz' : t=0 := by omega
    have h1 : M=1 := Nat.dvd_one.mp (by simpa [hz'] using htd)
    exact hn (by simp [h1])
  have hunit : t.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpM
    have hdouble := hpM.trans htd
    have hsq : p ∣ t^2 := hpt.trans (dvd_pow_self _ (by decide : 2≠0))
    exact hp.not_dvd_one ((Nat.dvd_add_right hsq).mp hdouble)
  have hrem := Int.emod_lt_of_pos A hpos
  have hrem0 := Int.emod_nonneg A hpos.ne'
  have hr0 : A%(M:ℤ)≠0 := fun hz => hn (Int.dvd_of_emod_eq_zero hz)
  have htint : (M:ℤ) ∣ (t:ℤ)^2+1 := by exact_mod_cast htd
  obtain ⟨k,hk⟩ := htint
  have hc : A*(t:ℤ)^2 ≡ (M:ℤ) - (A%(M:ℤ)) [ZMOD (M:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1+A/(M:ℤ)-A*k,?_⟩
    linear_combination -(A*hk) - Int.emod_add_mul_ediv A (M:ℤ)
  have hr : (A*(t:ℤ)^2)%(M:ℤ)=(M:ℤ)-A%(M:ℤ) :=
    (show (A*(t:ℤ)^2)%(M:ℤ) = ((M:ℤ)-A%(M:ℤ))%(M:ℤ) from hc).trans (Int.emod_eq_of_lt (by omega) (by omega))
  refine ⟨t,htz,ht.le,hunit,?_⟩
  rw [hr]
  omega

end Erdos396.Phase
end UpperPhaseSource

section FrozenPhaseWindowSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.NormalizedCRT

/-- A common arithmetic progression with the final positive cofactors. Every row
keeps its full valuation at every prime of the period, at every parameter. -/
structure FrozenPhaseWindow {ι : Type*} (F Q : ι → ℤ[X]) (A z₀ : ι → ℤ)
    (M d τ P : ℕ) (r V : ℕ) (b : ι → ℕ) : Prop where
  positive : 0 < V
  lt_period : r < V
  modulus_dvd : M ∣ V
  align_dvd : d ∣ V
  fixed_dvd : P ∣ V
  zero_class : d ∣ r
  designated_class : r ≡ τ [MOD M]
  cofactor_pos : ∀ i, 0 < b i
  cofactor_dvd : ∀ i, b i ∣ V
  cofactor_at : ∀ k i, (b i : ℤ) ∣ (F i).eval ((r + V*k : ℕ) : ℤ)
  exact_at : ∀ k i p, p.Prime → p ∣ V → ¬(p : ℤ)*(b i : ℤ) ∣ (F i).eval ((r + V*k : ℕ) : ℤ)
  strict_phase : ∀ i (z : ℤ), z ≡ z₀ i [ZMOD (M : ℤ)] →
    (M : ℤ) < 2*((A i * (b i : ℤ)^2 * (Q i).eval z) % (M : ℤ))

/-- Combine designated-prime nonvanishing, the initial fixed support, and the upper-half
square correction into the exact finite cofactor data required before the carry lift. -/
theorem frozen_phase_window {ι : Type*} [Fintype ι] (F Q : ι → ℤ[X]) (A z₀ : ι → ℤ)
    (ℓ : ι → ℕ) (M d τ P : ℕ) (hM : 1 < M) (hd : 0 < d) (hP : 0 < P)
    (hMd : M.Coprime d) (hsq : Squarefree M) (hfour : ∀ p ∈ M.primeFactors, p % 4 = 1)
    (hzero : ∀ i, (F i).eval 0 = 1) (hlc : ∀ i, 0 < (F i).leadingCoeff)
    (hdeg : ∀ i, (F i).natDegree ≠ 0)
    (hres : ∀ i j, i ≠ j → (F i).resultant (F j) (F i).natDegree (F j).natDegree ≠ 0)
    (hroot : ∀ i, ∀ p ∈ M.primeFactors, ∃ a : ℤ,
      (p : ℤ) ∣ (F i).eval a ∧ ¬(p : ℤ) ∣ (F i).derivative.eval a)
    (hℓ : ∀ i, (ℓ i).Prime ∧ ℓ i ∣ M)
    (hA : ∀ i, ¬(ℓ i : ℤ) ∣ A i)
    (hF : ∀ i, ¬(ℓ i : ℤ) ∣ (F i).eval (τ : ℤ))
    (hQ : ∀ i, ¬(ℓ i : ℤ) ∣ (Q i).eval (z₀ i)) :
    ∃ r V b, FrozenPhaseWindow F Q A z₀ M d τ P r V b := by
  classical
  let A₀ := M*d*P
  have hA₀ : A₀ ≠ 0 := mul_ne_zero (mul_ne_zero hsq.ne_zero hd.ne') hP.ne'
  have hM₀ : M ∣ A₀ := (dvd_mul_right M d).trans (dvd_mul_right _ _)
  have hd₀ : d ∣ A₀ := (dvd_mul_left d M).trans (dvd_mul_right _ _)
  have hP₀ : P ∣ A₀ := dvd_mul_left _ _
  let crt := Nat.chineseRemainder hMd τ 0
  obtain ⟨a,_,hao,havoid⟩ := initial_sample univ F (fun i _ h ↦ by simpa [h] using hzero i)
    crt.val A₀ 0 (Nat.pos_of_ne_zero hA₀)
  have haM : a ≡ τ [MOD M] := (hao.of_dvd hM₀).trans crt.property.1
  have had : a ≡ 0 [MOD d] := (hao.of_dvd hd₀).trans crt.property.2
  obtain ⟨D,β,base⟩ := prepare_frozen_base univ F A₀ a hA₀ havoid
  have hβ (i : ι) : ¬ (ℓ i : ℤ) ∣ (β i : ℤ) := by
    have hτ : (a : ℤ) ≡ (τ : ℤ) [ZMOD (ℓ i : ℤ)] :=
      Int.natCast_modEq_iff.mpr (haM.of_dvd (hℓ i).2)
    intro hv
    have hFβ := (Int.natCast_dvd.mpr (base.part_at_origin i (mem_univ i)))
    exact hF i ((eval_modEq (F i) hτ).dvd_iff.mp (hv.trans hFβ))
  let amp (i : ι) := A i * (β i : ℤ)^2 * (Q i).eval (z₀ i)
  have hamp (i : ι) : ¬ (M : ℤ) ∣ amp i := by
    intro h
    have hℓM : (ℓ i : ℤ) ∣ (M : ℤ) := by exact_mod_cast (hℓ i).2
    have hp := Nat.prime_iff_prime_int.mp (hℓ i).1
    rcases hp.dvd_mul.mp (hℓM.trans h) with hprod | hq
    · rcases hp.dvd_mul.mp hprod with ha | hb
      · exact hA i ha
      · exact hβ i (hp.dvd_of_dvd_pow hb)
    · exact hQ i hq
  choose u _ _ hu hup using fun i ↦ Erdos396.Phase.upper_square hsq hfour (amp i) (hamp i)
  obtain ⟨T,b,w⟩ := allocate_exclusive_multipliers univ F (fun i ↦ (u i : ℤ)) hM hsq
    base.positive.ne' (fun i _ ↦ hzero i) (fun i _ ↦ hlc i) (fun i _ ↦ hdeg i)
    (fun i _ j _ ↦ hres i j) (fun i _ ↦ hroot i)
    (fun i _ ↦ Nat.isCoprime_iff_coprime.mpr (hu i))
  obtain ⟨r,V,final⟩ := freeze_total_factors hsq.ne_zero base w
  have hMd' := hM₀.trans base.base_dvd
  have hdd' := hd₀.trans base.base_dvd
  refine ⟨r,V,fun i ↦ β i*b i,⟨Nat.zero_lt_of_lt final.lt_period, final.lt_period,
    hMd'.trans final.base_dvd, hdd'.trans final.base_dvd, (hP₀.trans base.base_dvd).trans final.base_dvd,
    Nat.modEq_zero_iff_dvd.mp ((final.residue.of_dvd hdd').trans had),
    (final.residue.of_dvd hMd').trans haM, fun i ↦ final.positive i (mem_univ i),
    fun i ↦ final.dvd_period i (mem_univ i), fun k i ↦ final.divides k i (mem_univ i),
    fun k i ↦ final.no_extra k i (mem_univ i), ?_⟩⟩
  intro i z hz
  have hmod := (((Int.ModEq.refl (A i)).mul (((Int.ModEq.refl (β i : ℤ)).mul
    (w.residue i (mem_univ i))).pow 2)).mul (eval_modEq (Q i) hz))
  have he : A i*((β i : ℤ)*(u i : ℤ))^2*(Q i).eval (z₀ i) = amp i*(u i : ℤ)^2 := by
    dsimp [amp]; ring
  rw [he] at hmod
  change (A i * ((β i : ℤ)*(b i : ℤ))^2*(Q i).eval z)%(M : ℤ) = _ at hmod
  push_cast
  rw [hmod]
  exact hup i


end Erdos396.NormalizedCRT
end FrozenPhaseWindowSource

section IndexedFrozenSource
open Polynomial Finset
open scoped Polynomial

namespace Erdos396.CyclotomicSupply

/-- The full fixed-cofactor and corrected-phase package on the actual dependent
type of cyclotomic rows, with initial exceptional primes supplied by the sites. -/
theorem RootModulus.frozen_pencil_window {L d : ℕ} {g : Fin L → ℕ} (R : RootModulus g d)
    (hL : 0 < L) (hd : 0 < d) (hg : ∀ i, 0 < g i)
    (c : ℕ) (hc : 0 < c) (hcm : c ≡ 1 [MOD R.M])
    (B : Fin L → ℕ) (hB : ∀ i, B i ≡ 1 [MOD R.M])
    (row : ∀ r, 0 < (rowPoly g B r).natDegree ∧ 0 < (rowPoly g B r).leadingCoeff ∧
      Irreducible ((rowPoly g B r).map (Int.castRingHom ℚ)) ∧ (rowPoly g B r).eval 0 = 1)
    (res : ∀ i j, i ≠ j → (rowPoly g B i).resultant (rowPoly g B j)
      (rowPoly g B i).natDegree (rowPoly g B j).natDegree ≠ 0) :
    let a (i : Fin L) := c + R.M*(i.val+1)
    ∃ t V b, NormalizedCRT.FrozenPhaseWindow (rowPoly g B)
      (fun r ↦ GoodRoot.integerQuotient (g r.1) r.2.val) (fun r ↦ (a r.1 : ℤ))
      (fun r ↦ (B r.1 : ℤ)*(R.τ : ℤ)^otherProduct g r.1) R.M d R.τ (∏ i, a i) t V b := by
  classical
  let a (i : Fin L) := c + R.M*(i.val+1)
  let i₀ : Fin L := ⟨0,hL⟩
  let r₀ : Row g := ⟨i₀,1,Nat.mem_divisors.mpr ⟨one_dvd _,(hg _).ne'⟩⟩
  have hl := Nat.mem_primeFactors.mp (R.label r₀)
  have hM := hl.1.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hl.2.2) hl.2.1)
  have hroot := R.local_data hg B hB
  have ha (i : Fin L) : a i ≡ 1 [MOD R.M] :=
    (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans hcm
  apply NormalizedCRT.frozen_phase_window _ _ _ _ R.l _ _ _ _ hM hd
    (prod_pos fun i _ ↦ Nat.add_pos_left hc _) R.coprime R.squarefree R.all_four
    (fun r ↦ (row r).2.2.2) (fun r ↦ (row r).2.1) (fun r ↦ (row r).1.ne') res hroot.1
    (fun r ↦ ⟨(Nat.mem_primeFactors.mp (R.label r)).1,(Nat.mem_primeFactors.mp (R.label r)).2.1⟩)
    _ (fun r ↦ (hroot.2 r).1) (fun r ↦ (hroot.2 r).2)
  intro r hdiv
  have hdiv' : R.l r ∣ a r.1 := by exact_mod_cast hdiv
  have h := Nat.mem_primeFactors.mp (R.label r)
  exact h.1.not_dvd_one (((ha r.1).dvd_iff h.2.1).mp hdiv')


end Erdos396.CyclotomicSupply
end IndexedFrozenSource

section PencilFactorizationSource
/- Exact cyclotomic factors at odd exponents and coprimality of the
resulting polynomial pencil, before any specializations to integer values. -/
namespace Erdos396.Pencil
open Finset Polynomial

theorem extra_divisors {g : ℕ} (hg : Odd g) :
    (2*g).divisors \ g.divisors = g.divisors.image (fun h => 2*h) := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have hg2 : 2*g≠0 := Nat.mul_ne_zero (by decide) h0
  ext x
  rw [Finset.mem_sdiff,Finset.mem_image]
  constructor
  · rintro ⟨hd,hn⟩
    have hxd := (Nat.mem_divisors.mp hd).1
    by_cases h2 : 2∣x
    · obtain ⟨a,ha⟩ := h2
      rw [ha] at hxd
      exact ⟨a,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hxd,h0⟩,ha.symm⟩
    · have ho : Odd x := Nat.odd_iff.mpr (by rw [Nat.dvd_iff_mod_eq_zero] at h2; omega)
      exact False.elim (hn (Nat.mem_divisors.mpr ⟨ho.coprime_two_right.dvd_of_dvd_mul_left hxd,h0⟩))
  · rintro ⟨a,ha,rfl⟩
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp ha).1,hg2⟩,?_⟩
    intro d
    exact hg.not_two_dvd_nat ((dvd_mul_right 2 a).trans (Nat.mem_divisors.mp d).1)

/-- X^g+1 is the product over h|g of Φ_(2h). -/
theorem odd_cyclotomic_int {g : ℕ} (hg : Odd g) :
    (X^g+1 : ℤ[X])=∏ h ∈ g.divisors, cyclotomic (2*h) ℤ := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have h := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
    (dvd_mul_left g 2) (Nat.mul_ne_zero (by decide) h0)
  rw [extra_divisors hg,Finset.prod_image (by intro i _ j _ he; change 2*i=2*j at he; omega)] at h
  have hne : (X^g-1 : ℤ[X])≠0 := by
    intro hz
    have he := congrArg (Polynomial.eval (0:ℤ)) hz
    simp [h0] at he
  apply mul_left_cancel₀ hne
  rw [h]
  rw [show 2*g=g*2 by omega,pow_mul]
  ring

/-- Arbitrary coefficient specialization, including every integer base B,
and arbitrary powers in the composition. -/
theorem odd_factorization {R : Type*} [CommRing R] {g : ℕ} (hg : Odd g) (T : R[X]) :
    T^g+1=∏ h ∈ g.divisors, (cyclotomic (2*h) R).comp T := by
  have H := congrArg (fun P : ℤ[X] => P.map (Int.castRingHom R)) (odd_cyclotomic_int hg)
  simp only [Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one,
    Polynomial.map_prod,map_cyclotomic] at H
  simpa only [add_comp,pow_comp,X_comp,one_comp,Polynomial.prod_comp] using congrArg (fun P : R[X] => P.comp T) H

theorem factor_dvd_pencil {R : Type*} [CommRing R] {g m h : ℕ} (hg : Odd g)
    (hh : h∣g) (a B : R) :
    (cyclotomic (2*h) R).comp (C B*X^m) ∣ C (a*B^g)*X^(m*g)+C a := by
  have h0 : g≠0 := by obtain ⟨k,hk⟩ := hg; omega
  have ht : (cyclotomic (2*h) R).comp (C B*X^m) ∣ (C B*X^m)^g+1 := by
    rw [odd_factorization hg]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hh,h0⟩)
  convert dvd_mul_of_dvd_right ht (C a) using 1
  rw [mul_add,mul_one,mul_pow,← pow_mul,← map_pow,← mul_assoc,← map_mul]

/-- Composing a Bézout identity preserves it. -/
theorem same_site {h k : ℕ} (hne : h≠k) (T : ℚ[X]) :
    IsCoprime ((cyclotomic (2*h) ℚ).comp T) ((cyclotomic (2*k) ℚ).comp T) :=
  (cyclotomic.isCoprime_rat (by omega : 2*h≠2*k)).map (compRingHom T)

/-- Any two divisors belonging to distinct constant translates of a common
pencil are coprime, independently of their degrees and normalization. -/
theorem cross_site {K : Type*} [Field K] (P : K[X]) {a b : K} (hab : a≠b)
    {F G : K[X]} (hF : F∣P+C a) (hG : G∣P+C b) : IsCoprime F G := by
  have h : IsCoprime (P+C a) (P+C b) := by
    refine ⟨C (a-b)⁻¹,-C (a-b)⁻¹,?_⟩
    calc
      _ = C (a-b)⁻¹*(C a-C b) := by ring
      _ = 1 := by rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hab),map_one]
  exact (h.of_isCoprime_of_dvd_left hF).of_isCoprime_of_dvd_right hG

end Erdos396.Pencil
end PencilFactorizationSource

section IndexedFactorsSource
namespace Erdos396.CyclotomicSupply
open Polynomial Finset

/-- The exact site identity in the same sigma indexing as rowPoly. -/
theorem site_eval_product {L c M C₀ : ℕ} (g B : Fin L → ℕ) (i : Fin L) (t : ℤ)
    (hg : Odd (g i)) (hc : C₀=(c+M*(i.val+1))*(B i)^(g i)) :
    (C₀:ℤ)*t^(∏ j,g j)+((c+M*(i.val+1):ℕ):ℤ) =
      ((c+M*(i.val+1):ℕ):ℤ) * ∏ h : {h : ℕ // h ∈ (g i).divisors},
        (rowPoly g B ⟨i,h⟩).eval t := by
  let a := c+M*(i.val+1)
  have he := congrArg (Polynomial.eval t)
    (Pencil.odd_factorization hg (C (B i:ℤ)*X^(otherProduct g i)))
  simp only [eval_add,eval_pow,eval_one,eval_mul,eval_C,eval_X,eval_prod] at he
  simp only [rowPoly]
  rw [Finset.prod_coe_sort (s:=(g i).divisors) (f:=fun h : ℕ =>
    ((cyclotomic (2*h) ℤ).comp (C (B i:ℤ)*X^(otherProduct g i))).eval t)]
  change (C₀:ℤ)*t^(∏ j,g j)+(a:ℤ)=(a:ℤ)*_
  rw [← he, mul_add, mul_one, mul_pow, ← pow_mul, mul_comm (otherProduct g i),full_degree,
    ← mul_assoc, hc, Nat.cast_mul,Nat.cast_pow]

theorem row_dvd_rational {L c M C₀ : ℕ} (g B : Fin L → ℕ)
    (hg : ∀ i, Odd (g i)) (hc : ∀ i, C₀=(c+M*(i.val+1))*(B i)^(g i)) (r : Row g) :
    (rowPoly g B r).map (Int.castRingHom ℚ) ∣
      C (C₀:ℚ)*X^(∏ j,g j) + C ((c+M*(r.1.val+1):ℕ):ℚ) := by
  have h := Pencil.factor_dvd_pencil (m:=otherProduct g r.1) (hg r.1)
    (Nat.mem_divisors.mp r.2.property).1 ((c+M*(r.1.val+1):ℕ):ℚ) (B r.1:ℚ)
  rw [mul_comm (otherProduct g _),full_degree] at h
  rw [hc r.1,Nat.cast_mul,Nat.cast_pow]
  simpa only [rowPoly,Polynomial.map_comp,map_cyclotomic,Polynomial.map_mul,map_C,
    Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast] using h

theorem rows_coprime {L c M C₀ : ℕ} (g B : Fin L → ℕ)
    (hM : 0 < M) (hg : ∀ i, Odd (g i)) (hc : ∀ i, C₀=(c+M*(i.val+1))*(B i)^(g i)) :
    Pairwise (fun r s : Row g => IsCoprime ((rowPoly g B r).map (Int.castRingHom ℚ))
      ((rowPoly g B s).map (Int.castRingHom ℚ))) := by
  rintro ⟨i,h⟩ ⟨j,k⟩ hne
  by_cases hij : i=j
  · subst j
    have hh : h.val ≠ k.val := fun he => hne (by rw [Subtype.ext he])
    simpa only [rowPoly,Polynomial.map_comp,map_cyclotomic,Polynomial.map_mul,map_C,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast] using
      Pencil.same_site hh (C (B i:ℚ)*X^(otherProduct g i))
  · have hi : ((c+M*(i.val+1):ℕ):ℚ)≠((c+M*(j.val+1):ℕ):ℚ) := by
      intro he
      have hn : c+M*(i.val+1)=c+M*(j.val+1) := by exact_mod_cast he
      have hj := Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hn)
      exact hij (Fin.ext (by omega))
    exact Pencil.cross_site _ hi (row_dvd_rational g B hg hc ⟨i,h⟩) (row_dvd_rational g B hg hc ⟨j,k⟩)

theorem int_resultant_ne_zero {F G : ℤ[X]}
    (hc : IsCoprime (F.map (Int.castRingHom ℚ)) (G.map (Int.castRingHom ℚ))) :
    F.resultant G F.natDegree G.natDegree ≠ 0 := by
  have h := resultant_ne_zero _ _ hc
  have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,resultant_map_map] at h
  exact fun hz => h (by rw [hz,map_zero])

theorem rows_resultant {L c M C₀ : ℕ} (g B : Fin L → ℕ)
    (hM : 0 < M) (hg : ∀ i, Odd (g i)) (hc : ∀ i, C₀=(c+M*(i.val+1))*(B i)^(g i)) :
    Pairwise (fun r s : Row g => (rowPoly g B r).resultant (rowPoly g B s) ≠ 0) :=
  fun _ _ h => int_resultant_ne_zero (rows_coprime g B hM hg hc h)

theorem rows_injective {L c M C₀ : ℕ} (g B : Fin L → ℕ)
    (hM : 0 < M) (hg : ∀ i, Odd (g i)) (hc : ∀ i, C₀=(c+M*(i.val+1))*(B i)^(g i))
    (hdeg : ∀ r, 0 < (rowPoly g B r).natDegree) : Function.Injective (rowPoly g B) := by
  intro r s he
  by_contra! hn
  have hp := rows_coprime g B hM hg hc hn
  dsimp only at hp
  rw [he,isCoprime_self] at hp
  apply not_isUnit_of_natDegree_pos _ _ hp
  rw [natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
  exact hdeg s

end Erdos396.CyclotomicSupply
end IndexedFactorsSource

section PrecertificateSource
namespace Erdos396.CyclotomicSupply
open Finset Polynomial

/-- The complete supply of the frozen polynomial data, with no hypothesis on prime values. -/
theorem precertificate (L d : ℕ) (hL : 0<L) (hd : 0<d) :
    ∃ g : Fin L → ℕ, ∃ B : Fin L → ℕ, ∃ M τ C₀ c t V : ℕ, ∃ b : Row g → ℕ,
      0<M ∧ d.Coprime M ∧ d∣c+M*(L+1) ∧ M∣C₀*τ^(∏ i,g i)+c ∧ 0<C₀ ∧ 0<c ∧
      (∀ i, Odd (g i)) ∧ (∀ i, 0<g i) ∧
      (∀ i, 0<B i ∧ B i≡1 [MOD M] ∧ C₀=(c+M*(i.val+1))*(B i)^(g i)) ∧
      (∀ r, 0<(rowPoly g B r).natDegree ∧ 0<(rowPoly g B r).leadingCoeff ∧
       Irreducible ((rowPoly g B r).map (Int.castRingHom ℚ)) ∧ (rowPoly g B r).eval 0=1) ∧
      NormalizedCRT.FrozenPhaseWindow (rowPoly g B)
        (fun r => GoodRoot.integerQuotient (g r.1) r.2.val)
        (fun r => ((c+M*(r.1.val+1):ℕ):ℤ))
        (fun r => (B r.1:ℤ)*(τ:ℤ)^otherProduct g r.1)
        M d τ (∏ i : Fin L, (c+M*(i.val+1))) t V b := by
  classical
  obtain ⟨g,hg,pair⟩ := exponent_family L 2
  have hp i : 0<g i := (hg i).2.1.ne_zero.bot_lt
  have ho i := (hg i).1
  obtain ⟨R⟩ := root_modulus g hd ho hp (fun i => (hg i).2.2)
  have hM := R.squarefree.ne_zero.bot_lt
  obtain ⟨c,C₀,B,hc,hcm,hcd,hC,hCM,hB,row⟩ := pencil_coefficients g ((d-1)*(L+1))
    hM hd R.coprime ho hp pair
  have res := rows_resultant g B hM ho (fun i => (hB i).2.2)
  obtain ⟨t,V,b,hf⟩ := R.frozen_pencil_window hL hd hp c hc hcm B (fun i => (hB i).2.1)
    row (fun _ _ h => res h)
  exact ⟨g,B,R.M,R.τ,C₀,c,t,V,b,hM,R.coprime.symm,initial_alignment hd hcd,
    initial_integral hCM hcm R.tau_power,hC,hc,ho,hp,hB,row,hf⟩

end Erdos396.CyclotomicSupply
end PrecertificateSource

section AffineNormalizationSource
/- Normalizing integral polynomials on one common positive-slope progression. -/

namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter

/-- Substitution of the integer progression parameter. -/
noncomputable def affine (s : ℤ) (V : ℕ) : ℤ[X] := C (V : ℤ) * X + C s

@[simp] theorem eval_affine (s : ℤ) (V : ℕ) (x : ℤ) :
    (affine s V).eval x = (V : ℤ)*x+s := by simp [affine]

/-- The two divisibility tests are sufficient for coefficientwise normalization. -/
theorem factor_affine (F : ℤ[X]) {s : ℤ} {b V : ℕ}
    (hV : b ∣ V) (hs : (b : ℤ) ∣ F.eval s) :
    ∃ G : ℤ[X], F.comp (affine s V) = C (b : ℤ) * G := by
  obtain ⟨R,hR⟩ := X_sub_C_dvd_sub_C_eval (a := s) (p := F)
  obtain ⟨v,hv⟩ := hV
  obtain ⟨c,hc⟩ := hs
  have h := congrArg (fun P : ℤ[X] => P.comp (affine s V)) hR
  simp only [sub_comp, C_comp, mul_comp, X_comp] at h
  have hlin : affine s V - C s = C (V : ℤ) * X := by simp [affine]
  rw [hlin, hc, hv] at h
  push_cast at h
  simp only [map_mul] at h
  refine ⟨C c + C (v : ℤ) * X * R.comp (affine s V), ?_⟩
  subst V
  linear_combination h

theorem eval_normalized {F G : ℤ[X]} {s : ℤ} {V b : ℕ}
    (h : F.comp (affine s V) = C (b : ℤ)*G) (x : ℤ) :
    F.eval ((V : ℤ)*x+s) = (b : ℤ)*G.eval x := by
  simpa using congrArg (Polynomial.eval x) h

theorem natDegree_normalized {F G : ℤ[X]} {s : ℤ} {V b : ℕ}
    (hV : 0<V) (hb : 0<b) (h : F.comp (affine s V) = C (b : ℤ)*G) :
    G.natDegree = F.natDegree := by
  have hV' : (V : ℤ) ≠ 0 := by exact_mod_cast hV.ne'
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have he := (congrArg natDegree h).symm
  rw [natDegree_C_mul hb',natDegree_comp,affine,natDegree_linear hV',mul_one] at he
  exact he

theorem leadingCoeff_normalized_pos {F G : ℤ[X]} {s : ℤ} {V b : ℕ}
    (hV : 0<V) (hb : 0<b) (hF : 0<F.leadingCoeff)
    (h : F.comp (affine s V) = C (b : ℤ)*G) : 0<G.leadingCoeff := by
  have hV' : (0 : ℤ)<V := by exact_mod_cast hV
  have hb' : (0 : ℤ)<b := by exact_mod_cast hb
  have hdeg : (affine s V).natDegree ≠ 0 := by rw [affine,natDegree_linear hV'.ne']; decide
  have hh := congrArg leadingCoeff h
  rw [leadingCoeff_comp hdeg,leadingCoeff_mul,leadingCoeff_C] at hh
  have ha : (affine s V).leadingCoeff=(V:ℤ) := leadingCoeff_linear hV'.ne'
  rw [ha] at hh
  exact (mul_pos_iff_of_pos_left hb').mp (hh ▸ mul_pos hF (pow_pos hV' _))

theorem map_affine (F : ℤ[X]) (s : ℤ) (V : ℕ) :
    (F.comp (affine s V)).map (Int.castRingHom ℚ) =
    (F.map (Int.castRingHom ℚ)).comp (C (V:ℚ)*X+C (s:ℚ)) := by
  simp [affine,Polynomial.map_comp]

theorem affine_comp_injective (s : ℤ) {V : ℕ} (hV : 0<V) :
    Function.Injective (fun F : ℤ[X] => F.comp (affine s V)) := by
  intro F G h
  let : Invertible (V : ℚ) := invertibleOfNonzero (by exact_mod_cast hV.ne')
  change F.comp (affine s V) = G.comp (affine s V) at h
  have he := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
  rw [map_affine,map_affine,comp_eq_aeval,comp_eq_aeval,← algEquivCMulXAddC_apply,
    ← algEquivCMulXAddC_apply] at he
  exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    ((algEquivCMulXAddC (V:ℚ) (s:ℚ)).injective he)

/-- Irreducibility is transported through an affine automorphism over the rationals. -/
theorem irreducible_normalized_map {F G : ℤ[X]} {s : ℤ} {V b : ℕ}
    (hV : 0<V) (hb : 0<b) (h : F.comp (affine s V) = C (b:ℤ)*G)
    (hF : Irreducible (F.map (Int.castRingHom ℚ))) :
    Irreducible (G.map (Int.castRingHom ℚ)) := by
  let : Invertible (V : ℚ) := invertibleOfNonzero (by exact_mod_cast hV.ne')
  have hir := (MulEquiv.irreducible_iff (algEquivCMulXAddC (V:ℚ) (s:ℚ))).mpr hF
  rw [algEquivCMulXAddC_apply,← comp_eq_aeval,← map_affine,h] at hir
  simp only [Polynomial.map_mul,Polynomial.map_C,Int.coe_castRingHom,Int.cast_natCast] at hir
  have hu : IsUnit (C (b:ℚ) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hb.ne'))
  rcases irreducible_mul_iff.mp hir with ⟨hl,_⟩ | ⟨hr,_⟩
  · exact False.elim (hl.not_isUnit hu)
  · exact hr

/-- Avoidance of all fixed numerical primes implies primitivity as a polynomial. -/
theorem primitive_of_no_fixed_prime {G : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p:ℤ) ∣ G.eval (n:ℤ)) : G.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro z hz
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hpz⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨n,hn'⟩ := h p hp
  exact hn' ((Int.natCast_dvd.mpr hpz).trans (by simpa using (Polynomial.eval_dvd (x := (n:ℤ)) hz)))

/-- Outside the progression modulus, the single parameter where the raw input becomes
zero modulo p works for the whole family. At primes of V one common input, zero, suffices. -/
theorem normalized_base_unit {F G : ℤ[X]} {s : ℤ} {V b p : ℕ}
    (h : F.comp (affine s V) = C (b:ℤ)*G)
    (hex : ¬ (p:ℤ)*(b:ℤ) ∣ F.eval s) : ¬ (p:ℤ) ∣ G.eval 0 := by
  rintro ⟨a,ha⟩
  apply hex
  have hh := eval_normalized h 0
  simp only [mul_zero,zero_add] at hh
  refine ⟨a,?_⟩
  simpa [ha,mul_left_comm,mul_comm,mul_assoc] using hh

/-- A single parameter avoids p in every normalized row. -/
theorem normalized_common_avoidance {ι : Type*} (F G : ι → ℤ[X]) (b : ι → ℕ)
    {V : ℕ} {s : ℤ}
    (hF : ∀ i, (F i).eval 0=1)
    (h : ∀ i, (F i).comp (affine s V) = C (b i:ℤ)*G i)
    (hfixed : ∀ p : ℕ, p.Prime → p∣V → ∀ i, ¬ (p:ℤ)*(b i:ℤ) ∣ (F i).eval s) :
    ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i, ¬ (p:ℤ) ∣ (G i).eval (n:ℤ) := by
  intro p hp
  by_cases hd : p∣V
  · exact ⟨0,fun i => normalized_base_unit (h i) (hfixed p hp hd i)⟩
  · let : Fact p.Prime := ⟨hp⟩
    have hv : (V : ZMod p) ≠ 0 := fun hv => hd ((ZMod.natCast_eq_zero_iff V p).mp hv)
    let z : ZMod p := -(s : ZMod p)/(V : ZMod p)
    refine ⟨z.val,fun i hi => ?_⟩
    have hc : ((V:ℤ)*(z.val:ℤ)+s : ZMod p)=0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp [z]
      field_simp
      ring
    have hfx := congrArg (fun a : ℤ => (a : ZMod p)) (eval_normalized (h i) z.val)
    have hr : (((G i).eval (z.val:ℤ) : ℤ) : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
    have hh : (((F i).eval ((V:ℤ)*z.val+s) : ℤ) : ZMod p) =
        (((F i).eval 0 : ℤ) : ZMod p) := by
      let f := Int.castRingHom (ZMod p)
      change f ((F i).eval _) = f ((F i).eval 0)
      rw [←eval_map_apply,←eval_map_apply]
      congr 1
      simpa [f] using hc
    rw [hh,hF i] at hfx
    push_cast at hfx
    rw [hr,mul_zero] at hfx
    exact one_ne_zero hfx

/-- Different raw polynomials with constant term one stay different on normalization,
even when different rows have different positive divisors. -/
theorem normalized_injective {ι : Type*} {F G : ι → ℤ[X]} {b : ι → ℕ}
    {s : ℤ} {V : ℕ} (hV : 0<V) (hb : ∀ i, 0<b i)
    (hF : Function.Injective F) (hzero : ∀ i, (F i).eval 0=1)
    (h : ∀ i, (F i).comp (affine s V) = C (b i:ℤ)*G i) :
    Function.Injective G := by
  intro i j hij
  have hcross : C (b j:ℤ) * F i = C (b i:ℤ) * F j := by
    apply affine_comp_injective s hV
    simp only [mul_comp,C_comp,h,hij]
    ring
  have he := congrArg (Polynomial.eval (0:ℤ)) hcross
  simp only [eval_mul,eval_C,hzero,mul_one] at he
  rw [he] at hcross
  have hb' : C (b i : ℤ) ≠ 0 := by simpa using (show (b i : ℤ) ≠ 0 by exact_mod_cast (hb i).ne')
  exact hF (mul_left_cancel₀ hb' hcross)

end Erdos396.CertificateAssembly
end AffineNormalizationSource

section WindowContentSource
/- Finite specializations, integral fixed content and eventual separation. -/

namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter

/-- Absolute value of the descending window over the integers, including at a small or
negative specialization of the endpoint polynomial. -/
def windowAbs (L : ℕ) (y : ℤ) : ℕ := ∏ j ∈ range L, (y - (j:ℤ)).natAbs

theorem windowAbs_eq_descFactorial {L : ℕ} {y : ℤ} (hy : 0 ≤ y) (h : L ≤ y.natAbs) :
    windowAbs L y = y.natAbs.descFactorial L := by
  rw [windowAbs,Nat.descFactorial_eq_prod_range]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  conv_lhs => rw [←Int.natAbs_of_nonneg hy]
  exact Int.natAbs_natCast_sub_natCast_of_ge (by omega)

/-- The per-site algebraic equalities multiply to the common-denominator identity.
The dependent index β assigns exactly the factors of each site. -/
theorem multiply_site_identities {L M : ℕ} {β : Fin L → Type*} [∀ j, Fintype (β j)]
    (y : ℤ) (a : Fin L → ℕ) (f : (j : Fin L) → β j → ℤ)
    (h : ∀ j : Fin L, (M:ℤ)*(y-(j:ℕ)) = (a j:ℤ)* ∏ k, f j k) :
    M^L * windowAbs L y = (∏ j, a j) * ∏ i : Sigma β, (f i.1 i.2).natAbs := by
  classical
  have habs : ∀ j : Fin L, M*(y-(j:ℕ)).natAbs = (a j)*∏ k, (f j k).natAbs := by
    intro j
    have hh := congrArg Int.natAbsHom (h j)
    simpa only [map_mul,map_prod,Int.natAbsHom_apply,Int.natAbs_natCast] using hh
  calc
    M^L * windowAbs L y = ∏ j : Fin L, M*(y-(j:ℕ)).natAbs := by
      rw [prod_mul_distrib]
      simp only [prod_const,card_fin,windowAbs]
      rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => (y-(j:ℤ)).natAbs) L]
    _ = ∏ j : Fin L, a j*∏ k, (f j k).natAbs := Finset.prod_congr rfl fun j _ => habs j
    _ = _ := by rw [prod_mul_distrib,Fintype.prod_sigma]

/-- Euclid's lemma at a single common specialization establishes integrality of
the fixed multiplier. The same multiplier works for every parameter. -/
theorem integral_fixed_content {M A : ℕ} (hM : 0<M) (hA : 0<A) (W P : ℕ → ℕ)
    (hc : M.Coprime (P 0)) (h : ∀ x, M*W x=A*P x) :
    ∃ K, 0<K ∧ A=M*K ∧ ∀ x, W x=K*P x := by
  have hdiv : M ∣ A*P 0 := by rw [←h]; exact dvd_mul_right _ _
  obtain ⟨K,hK⟩ := hc.dvd_of_dvd_mul_right hdiv
  refine ⟨K,?_,hK,?_⟩
  · by_contra hn
    have hz : K=0 := by omega
    simp [hz] at hK
    omega
  · intro x
    apply Nat.eq_of_mul_eq_mul_left hM
    rw [h,hK,mul_assoc]

theorem eventually_eval_gt (F : ℤ[X]) (hdeg : 0<F.natDegree) (hlc : 0<F.leadingCoeff)
    (N : ℕ) : ∀ᶠ n : ℕ in atTop, (N:ℤ)<F.eval (n:ℤ) := by
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hd : 0<(F.map g).degree := by
    rw [degree_map_eq_of_injective hg]
    exact natDegree_pos_iff_degree_pos.mp hdeg
  have hl : 0≤(F.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hg]
    change (0:ℝ)≤(F.leadingCoeff:ℝ)
    exact_mod_cast hlc.le
  have hnat : Tendsto (fun n : ℕ => g (n:ℤ)) atTop atTop := by
    simpa [g] using tendsto_natCast_atTop_atTop (R := ℝ)
  have hgrowth := ((F.map g).tendsto_atTop_of_leadingCoeff_nonneg hd hl).comp hnat
  filter_upwards [hgrowth.eventually (eventually_gt_atTop (N:ℝ))] with n hn
  change (N:ℝ)<(F.map g).eval (g (n:ℤ)) at hn
  rw [eval_map_apply] at hn
  change (N:ℝ)<((F.eval (n:ℤ):ℤ):ℝ) at hn
  exact_mod_cast hn

theorem eventually_eval_ne {F G : ℤ[X]} (h : F≠G) :
    ∀ᶠ n : ℕ in atTop, F.eval (n:ℤ) ≠ G.eval (n:ℤ) := by
  obtain ⟨B,hB⟩ := (finite_setOfPred_isRoot (sub_ne_zero.mpr h)).bddAbove
  filter_upwards [eventually_gt_atTop B.natAbs] with n hn hEq
  have hr : (F-G).IsRoot (n:ℤ) := by simp [Polynomial.IsRoot.def,hEq]
  have hn' : (B.natAbs:ℤ)<n := by exact_mod_cast hn
  exact (Int.le_natAbs.trans_lt hn').not_ge (hB hr)

/-- Eventual injectivity is simultaneous over all indexed factors and applies to
absolute values, including before a prime-producing hypothesis is used. -/
theorem eventually_injective_values {ι : Type*} [Finite ι] (G : ι → ℤ[X])
    (hinj : Function.Injective G) (hdeg : ∀ i, 0 < (G i).natDegree)
    (hlc : ∀ i, 0 < (G i).leadingCoeff) :
    ∀ᶠ x : ℕ in atTop, Function.Injective (fun i => ((G i).eval (x:ℤ)).natAbs) := by
  have hpos : ∀ᶠ x : ℕ in atTop, ∀ i, 0 < (G i).eval (x:ℤ) :=
    Filter.eventually_all.mpr (fun i => eventually_eval_gt _ (hdeg i) (hlc i) 0)
  have hneq : ∀ᶠ x : ℕ in atTop, ∀ i j, i≠j → (G i).eval (x:ℤ)≠(G j).eval (x:ℤ) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ hh => (hh hij).elim)
    · exact (eventually_eval_ne (hinj.ne hij)).mono fun _ hh _ => hh
  filter_upwards [hpos,hneq] with x hp hn
  intro i j heq
  by_contra hne
  have h := congrArg (fun n : ℕ => (n:ℤ)) heq
  simp only [Int.natAbs_of_nonneg (hp i).le,Int.natAbs_of_nonneg (hp j).le] at h
  exact hn i j hne h

theorem abs_product_normalized {ι : Type*} [Fintype ι] {F G : ι → ℤ[X]}
    {b : ι → ℕ} {s : ℤ} {V : ℕ}
    (h : ∀ i, (F i).comp (affine s V) = C (b i:ℤ)*G i) (x : ℤ) :
    (∏ i, ((F i).eval ((V:ℤ)*x+s)).natAbs) = (∏ i, b i)*∏ i, ((G i).eval x).natAbs := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [eval_normalized (h i),Int.natAbs_mul,Int.natAbs_natCast]

end Erdos396.CertificateAssembly
end WindowContentSource

section CertificateAssemblySource
/- Assemble the exact registered H2 from the raw cyclotomic progression. -/

namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter

/-- Data supplied by the factorization, local progression, and moving carry bound.
Rows may be any finite index type, such as a dependent sum over sites and factors.
The local carry data concern the original window and unnormalized evaluations. -/
structure RawWindow (L d : ℕ) (ι : Type*) [Fintype ι] where
  E : ℤ[X]
  F : ι → ℤ[X]
  s : ℤ
  V : ℕ
  M : ℕ
  A : ℕ
  b : ι → ℕ
  positiveV : 0<V
  positiveM : 0<M
  positiveA : 0<A
  positiveB : ∀ i, 0<b i
  modulus_dvd : M∣V
  fixed_support : ∀ p : ℕ, p.Prime → p∣A → p∣V
  cofactor_dvd : ∀ i, b i∣V
  cofactor_at_origin : ∀ i, (b i:ℤ)∣(F i).eval s
  exact_at_origin : ∀ p : ℕ, p.Prime → p∣V → ∀ i, ¬(p:ℤ)*(b i:ℤ)∣(F i).eval s
  endpoint_degree : 0<E.natDegree
  endpoint_lead : 0<E.leadingCoeff
  row_degree : ∀ i, 0<(F i).natDegree
  row_lead : ∀ i, 0<(F i).leadingCoeff
  row_irreducible : ∀ i, Irreducible ((F i).map (Int.castRingHom ℚ))
  row_at_zero : ∀ i, (F i).eval 0=1
  distinct_rows : Function.Injective F
  numerator_identity : ∀ x : ℕ,
    M^L * windowAbs L (E.eval (x:ℤ)) =
      A * ∏ i, ((F i).eval ((V:ℤ)*(x:ℤ)+s)).natAbs
  aligned : ∀ᶠ x : ℕ in atTop, d∣(E.eval (x:ℤ)).natAbs+1
  fixed_carry : ∀ p ∈ V.primeFactors, L<p →
    ∀ᶠ x : ℕ in atTop,
      ((A * ∏ i,b i)/M^L).factorization p ≤ (E.eval (x:ℤ)).natAbs.centralBinom.factorization p
  moving_carry : ∀ i, ∀ᶠ x : ℕ in atTop,
    let u := ((F i).eval ((V:ℤ)*(x:ℤ)+s)).natAbs/b i
    u^2 ≤ 2*((E.eval (x:ℤ)).natAbs%u^2)

/-- The registration's concrete existential conclusion, including the original common
prime-avoidance condition and the product indexed by distinct evaluation values. -/
theorem RawWindow.certificate {L d : ℕ} {ι : Type*} [Fintype ι] (R : RawWindow L d ι) :
    ∃ E : ℤ[X], ∃ fs : Finset ℤ[X], ∃ K T : ℕ,
    0 < E.natDegree ∧ 0 < K ∧ (∀ f ∈ fs, BunyakovskyCondition f) ∧ SchinzelCondition fs ∧
    ∀ t ≥ T, let n := (E.eval (t:ℤ)).natAbs
             let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
             L ≤ n ∧ d ∣ n+1 ∧ n.descFactorial L ∣ K * U.prod id ∧
             (∀ p ∈ K.primeFactors, L < p → K.factorization p ≤ n.centralBinom.factorization p) ∧
             ∀ u ∈ U, K < u ∧ u^2 ≤ 2*(n%u^2) := by
  classical
  choose G hG using (fun i => factor_affine (R.F i) (R.cofactor_dvd i) (R.cofactor_at_origin i))
  let fs := Finset.univ.image G
  have hi : Function.Injective G :=
    normalized_injective R.positiveV R.positiveB R.distinct_rows R.row_at_zero hG
  have hdeg i : 0<(G i).natDegree := by
    rw [natDegree_normalized R.positiveV (R.positiveB i) (hG i)]
    exact R.row_degree i
  have hlc i : 0<(G i).leadingCoeff :=
    leadingCoeff_normalized_pos R.positiveV (R.positiveB i) (R.row_lead i) (hG i)
  have hadm := normalized_common_avoidance R.F G R.b R.row_at_zero hG R.exact_at_origin
  have hfs : SchinzelCondition fs := by
    intro p hp
    obtain ⟨n,hn⟩ := hadm p hp
    refine ⟨n,?_⟩
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hn i
  have hbun : ∀ f ∈ fs, BunyakovskyCondition f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hprim : (G i).IsPrimitive := primitive_of_no_fixed_prime (fun p hp => by
      obtain ⟨n,hn⟩ := hadm p hp
      exact ⟨n,hn i⟩)
    have hg0 : G i≠0 := fun hz => (hlc i).ne' (leadingCoeff_eq_zero.mpr hz)
    refine ⟨?_, (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
      (irreducible_normalized_map R.positiveV (R.positiveB i) (hG i) (R.row_irreducible i)),hlc i⟩
    rw [degree_eq_natDegree hg0]
    exact WithBot.coe_le_coe.mpr (hdeg i)
  let P (x : ℕ) := ∏ i, ((G i).eval (x:ℤ)).natAbs
  let W (x : ℕ) := windowAbs L (R.E.eval (x:ℤ))
  let A := R.A * ∏ i, R.b i
  have hap : 0<A := Nat.mul_pos R.positiveA (Finset.prod_pos (fun i _ => R.positiveB i))
  have hm : 0<R.M^L := pow_pos R.positiveM _
  have hcop : (R.M^L).Coprime (P 0) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro i _
    apply Nat.coprime_of_dvd
    intro p hp hd hpg
    have h0 := normalized_base_unit (hG i) (R.exact_at_origin p hp (hd.trans R.modulus_dvd) i)
    exact h0 (Int.natCast_dvd.mpr hpg)
  have hprod (x : ℕ) : R.M^L*W x=A*P x := by
    rw [show W x=windowAbs L (R.E.eval (x:ℤ)) from rfl,R.numerator_identity,
      abs_product_normalized hG]
    exact (mul_assoc _ _ _).symm
  obtain ⟨K,hK,hAK,hwindow⟩ := integral_fixed_content hm hap W P hcop hprod
  have hKvalue : A/R.M^L=K := by rw [hAK,Nat.mul_div_cancel_left _ hm]
  have hKsupport {p : ℕ} (hp : p.Prime) (hd : p∣K) : p∣R.V := by
    have hpa : p∣A := hAK ▸ (dvd_mul_of_dvd_right hd _)
    rcases hp.dvd_mul.mp hpa with hpa | hpb
    · exact R.fixed_support p hp hpa
    · obtain ⟨i,_,hpi⟩ := (hp.prime.dvd_finsetProd_iff R.b).mp hpb
      exact hpi.trans (R.cofactor_dvd i)
  have hbig : ∀ᶠ x : ℕ in atTop, ∀ i, (K:ℤ)<(G i).eval (x:ℤ) :=
    Filter.eventually_all.mpr (fun i => eventually_eval_gt _ (hdeg i) (hlc i) K)
  have hcarry : ∀ᶠ x : ℕ in atTop, ∀ i,
      let u := ((G i).eval (x:ℤ)).natAbs
      u^2 ≤ 2*((R.E.eval (x:ℤ)).natAbs%u^2) := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [R.moving_carry i] with x hx
    simpa only [eval_normalized (hG i),Int.natAbs_mul,Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ (R.positiveB i)] using hx
  have hfc : ∀ᶠ x : ℕ in atTop, ∀ p ∈ R.V.primeFactors, L<p →
      let n := (R.E.eval (x:ℤ)).natAbs
      K.factorization p ≤ n.centralBinom.factorization p := by
    apply R.V.primeFactors.eventually_all.mpr
    intro p hp
    by_cases hL : L<p
    · exact (R.fixed_carry p hp hL).mono fun _ h _ => hKvalue ▸ h
    · exact Filter.Eventually.of_forall (fun _ hh => (hL hh).elim)
  refine ⟨R.E,fs,K,?_⟩
  have hall := (eventually_atTop.mp (by
    filter_upwards [eventually_eval_gt R.E R.endpoint_degree R.endpoint_lead L,
      eventually_injective_values G hi hdeg hlc,hbig,hcarry,hfc,R.aligned]
      with x he hinj hbound hc hf ha
    let n := (R.E.eval (x:ℤ)).natAbs
    let U := fs.image fun f => (f.eval (x:ℤ)).natAbs
    have hn : L≤n := by
      change L≤(R.E.eval (x:ℤ)).natAbs
      exact_mod_cast (he.le.trans Int.le_natAbs)
    have he0 : 0≤R.E.eval (x:ℤ) := le_trans (by exact_mod_cast (Nat.zero_le L)) he.le
    have hW : n.descFactorial L=K*P x :=
      (windowAbs_eq_descFactorial he0 hn).symm.trans (hwindow x)
    have hU : U.prod id=P x := by
      change ((Finset.univ.image G).image (fun f => (f.eval (x:ℤ)).natAbs)).prod id=P x
      rw [Finset.image_image]
      exact Finset.prod_image (f := id) (s := Finset.univ)
        (g := fun i => ((G i).eval (x:ℤ)).natAbs) hinj.injOn
    refine ⟨hn,ha,?_,?_,?_⟩
    · rw [hU,hW]
    · intro p hp hL
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      have hmem : p∈R.V.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr,hKsupport hpr hpd,R.positiveV.ne'⟩
      exact hf p hmem hL
    · intro u hu
      obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf'
      refine ⟨?_,hc i⟩
      exact_mod_cast ((hbound i).trans_le Int.le_natAbs)
    : ∀ᶠ x : ℕ in atTop, let n := (R.E.eval (x:ℤ)).natAbs
                          let U := fs.image (fun f => (f.eval (x:ℤ)).natAbs)
                          L ≤ n ∧ d ∣ n+1 ∧ n.descFactorial L ∣ K * U.prod id ∧
                          (∀ p ∈ K.primeFactors, L<p → K.factorization p ≤ n.centralBinom.factorization p) ∧
                          ∀ u ∈ U, K<u ∧ u^2 ≤ 2*(n%u^2)))
  obtain ⟨T,hT⟩ := hall
  exact ⟨T,R.endpoint_degree,hK,hbun,hfs,hT⟩

/-- The unresolved construction is exposed explicitly. The conclusion of this
implication is definitionally the currently registered H2, with no conjecture used. -/
theorem registered_H2_of_raw
    (supply : ∀ L d : ℕ, 19≤L → 0<d →
      ∃ m : ℕ, Nonempty (RawWindow L d (Fin m))) :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 := by
  intro L d hL hd
  obtain ⟨_,⟨R⟩⟩ := supply L d hL hd
  exact R.certificate

end Erdos396.CertificateAssembly
end CertificateAssemblySource

section ResidueCarrySource
namespace Erdos396.Hypothesis

/-- The integer residual coordinate of the candidate quotient determines exactly
when this quotient occurs with a carry. Both errors and quotients can be signed. -/
theorem exact_margin {M P s c q : ℤ} (hM : 0 < M) (hP : 0 < P) :
    (s / P = q ∧ P ≤ 2 * (s % P)) ↔
      P*(M-2*(c-M*q)) ≤ 2*(M*s-P*c) ∧ M*s-P*c < P*(M-(c-M*q)) := by
  have hdecomp := Int.emod_add_ediv_mul s P
  constructor
  · rintro ⟨hq,hcarry⟩
    rw [hq] at hdecomp
    have hlow : P ≤ 2*(s-q*P) := by omega
    have hhigh : s-q*P < P := by have := Int.emod_lt_of_pos s hP; omega
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hlow hM.le]
    · nlinarith only [mul_lt_mul_of_pos_left hhigh hM]
  · rintro ⟨hlo,hhi⟩
    have hlow : P ≤ 2*(s-q*P) := by
      apply (mul_le_mul_iff_right₀ hM).mp
      nlinarith only [hlo]
    have hhigh : s-q*P < P := by
      apply (mul_lt_mul_iff_right₀ hM).mp
      nlinarith only [hhi]
    have hrem : s % P = s-q*P := calc
      s % P = ((s-q*P)+q*P) % P := by rw [sub_add_cancel]
      _ = s-q*P := by rw [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) hhigh]
    rw [hrem] at hdecomp ⊢
    refine ⟨?_,hlow⟩
    apply mul_right_cancel₀ hP.ne'
    linarith only [hdecomp]

theorem strict_upper_half {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : M < 2*(c%M)) (herr : 2*|M*s-P*c| ≤ P) :
    s/P=c/M ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M)=c%M := by linarith only [Int.emod_add_mul_ediv c M]
  rw [heq]
  have hr := Int.emod_lt_of_pos c hM
  constructor
  · have h := mul_le_mul_of_nonneg_left (show M-2*(c%M) ≤ -1 by omega) hP.le
    nlinarith only [h,herr,neg_abs_le (M*s-P*c)]
  · have h := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ M-c%M by omega) hP.le
    nlinarith only [h,herr,le_abs_self (M*s-P*c),hP]

theorem midpoint {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : 2*(c%M)=M) (hlo : 0 ≤ M*s-P*c) (hhi : 2*(M*s-P*c)<M*P) :
    s/P=c/M ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M)=c%M := by linarith only [Int.emod_add_mul_ediv c M]
  rw [heq]
  have h := congrArg (fun z : ℤ => P*z) hres
  constructor <;> nlinarith only [hlo,hhi,h]

theorem zero_from_below {M P s c : ℤ} (hM : 0 < M) (hP : 0 < P)
    (hres : c%M=0) (hlo : -(M*P) ≤ 2*(M*s-P*c)) (hhi : M*s-P*c < 0) :
    s/P=c/M-1 ∧ P ≤ 2*(s%P) := by
  apply (exact_margin hM hP).mpr
  have heq : c-M*(c/M-1)=M := by nlinarith only [Int.emod_add_mul_ediv c M,hres]
  rw [heq]
  constructor <;> nlinarith only [hlo,hhi]

/-- A single Kummer level pays one copy of the prime. -/
theorem supplies_one {s p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hc : p^e ≤ 2*(s%p^e)) : 1 ≤ s.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he,?_⟩,?_⟩⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le hp.one_lt
    have := Nat.mod_le s (p^e)
    omega
  · omega

/-- Evaluation of a signed Euclidean quotient and remainder at one parameter.
The same identity applies to any quotient, and to a composite H(z) = b*p. -/
theorem evaluated_quotient {s p e : ℕ} {M A b H Q R f : ℤ}
    (hp : p.Prime) (he : 0<e) (hM : 0<M) (hsite : M*s=A*f)
    (hdiv : f=H^e*Q+R) (hH : H=b*p) (hres : M < 2*((A*b^e*Q)%M))
    (herr : 2*|A*R| ≤ (p:ℤ)^e) :
    p^e ≤ 2*(s%p^e) ∧ 1 ≤ s.centralBinom.factorization p := by
  have hdelta : M*s-(p:ℤ)^e*(A*b^e*Q)=A*R := by
    rw [hsite,hdiv,hH,mul_pow]
    ring
  have h := (strict_upper_half (s := (s:ℤ)) hM (pow_pos (by exact_mod_cast hp.pos) e)
    hres (hdelta ▸ herr)).2
  have hnat : p^e ≤ 2*(s%p^e) := by exact_mod_cast h
  exact ⟨hnat,supplies_one hp he hnat⟩

end Erdos396.Hypothesis
end ResidueCarrySource

section CompositeMarkSource
open Polynomial Filter Topology
namespace Erdos396.Phase

/-- For an integer target offset, the low-degree error numerator includes its
constant Mj. This estimate is uniform in all positive composite or prime
normalizations u for the given evaluation. -/
theorem shifted_mark (f H : ℤ[X]) (hH : H.Monic) (hpos : 0 < H.natDegree)
    {M A b : ℤ} (hM : 0 < M) (hb : b ≠ 0) {e : ℕ} (he : 0 < e) (j : ℤ) :
    ∀ᶠ z : ℕ in atTop, ∀ s : ℤ, ∀ u : ℕ, 0 < u →
      M*s=A*f.eval (z:ℤ) → H.eval (z:ℤ)=b*u →
      M < 2*((A*b^e*(f /ₘ (H^e)).eval (z:ℤ))%M) →
      (u:ℤ)^e ≤ 2*((s+j)%(u:ℤ)^e) := by
  let R := f %ₘ (H^e)
  let E : ℤ[X] := C A*R+C (M*j)
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hHpow : (0:WithBot ℕ)<(H^e).degree := by
    rw [degree_eq_natDegree (pow_ne_zero e hH.ne_zero),natDegree_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mul_pos he hpos)
  have hE : E.degree < (H^e).degree := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt
    · by_cases hA : A=0
      · simpa [hA] using (bot_le.trans_lt hHpow : (⊥ : WithBot ℕ)<(H^e).degree)
      · rw [degree_C_mul hA]
        exact degree_modByMonic_lt f (hH.pow e)
    · exact degree_C_le.trans_lt hHpow
  have hdeg : (E.map g).degree < ((H^e).map g).degree := by
    rwa [degree_map_eq_of_injective hg,degree_map_eq_of_injective hg]
  have hz : Tendsto (fun z : ℕ => g (z:ℤ)) atTop atTop := by
    simpa [g] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have ratio := ((E.map g).div_tendsto_atTop_zero_of_degree_lt ((H^e).map g) hdeg).comp hz
  have hr : Tendsto (fun z : ℕ => g (E.eval (z:ℤ)) / (g (H.eval (z:ℤ)))^e) atTop (𝓝 0) := by
    change Tendsto (fun z : ℕ => (E.map g).eval (g (z:ℤ)) / ((H^e).map g).eval (g (z:ℤ))) atTop (𝓝 0) at ratio
    simpa only [eval_map_apply,eval_pow,map_pow] using ratio
  have hs : Tendsto (fun z : ℕ => (2*(b:ℝ)^e)*
      (((E.eval (z:ℤ) : ℤ) : ℝ)/((H.eval (z:ℤ) : ℤ) : ℝ)^e)) atTop (𝓝 0) := by
    simpa [g] using hr.const_mul (2*(b:ℝ)^e)
  filter_upwards [Metric.tendsto_nhds.mp hs 1 (by norm_num)] with z hbound
  intro s u hu hsite hnorm hres
  have heval : ((H.eval (z:ℤ) : ℤ) : ℝ)=(b:ℝ)*u := by exact_mod_cast hnorm
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hnormed : |2*((E.eval (z:ℤ) : ℤ) : ℝ)/(u:ℝ)^e|<1 := by
    rw [Real.dist_eq,sub_zero,heval,mul_pow] at hbound
    convert hbound using 2
    field_simp
  rw [abs_div,abs_of_pos (pow_pos hu' e),div_lt_one (pow_pos hu' e),
    abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))] at hnormed
  have hint : 2*|E.eval (z:ℤ)| ≤ (u:ℤ)^e := by exact_mod_cast hnormed.le
  have hdiv : f.eval (z:ℤ)=(H.eval (z:ℤ))^e*(f /ₘ (H^e)).eval (z:ℤ) + R.eval (z:ℤ) := by
    have h := congrArg (Polynomial.eval (z:ℤ)) (modByMonic_add_div f (H^e))
    simpa [R,add_comm,eq_comm] using h
  apply (Hypothesis.strict_upper_half hM (pow_pos (by exact_mod_cast hu : 0 < (u:ℤ)) e) hres ?_).2
  have heq : M*(s+j)-(u:ℤ)^e*(A*b^e*(f /ₘ H^e).eval (z:ℤ))=E.eval (z:ℤ) := by
    rw [mul_add,hsite,hdiv,hnorm,mul_pow]
    simp only [E,eval_add,eval_mul,eval_C]
    ring
  rwa [heq]

/-- One cutoff for all signed offsets in a fixed finite set, with no
primality or positivity assumption on u. Natural targets handle u=0. -/
theorem finite_composite_marks (f H : ℤ[X]) (hH : H.Monic) (hpos : 0 < H.natDegree)
    {M A b : ℤ} (hM : 0 < M) (hb : b ≠ 0) {e : ℕ} (he : 0 < e) (J : Finset ℤ) :
    ∀ᶠ z : ℕ in atTop, ∀ j ∈ J, ∀ s : ℤ, ∀ u n : ℕ,
      M*s=A*f.eval (z:ℤ) → H.eval (z:ℤ)=b*u → (n:ℤ)=s+j →
      M < 2*((A*b^e*(f /ₘ (H^e)).eval (z:ℤ))%M) →
      u^e ≤ 2*(n%u^e) := by
  apply (eventually_all_finset J).mpr
  intro j _
  filter_upwards [shifted_mark f H hH hpos hM hb he j] with z hz
  intro s u n hs hu hn hm
  by_cases hu0 : u = 0
  · simp [hu0,zero_pow he.ne']
  · have h := hz s u (Nat.pos_of_ne_zero hu0) hs hu hm
    rw [← hn] at h
    exact_mod_cast h

end Erdos396.Phase
end CompositeMarkSource

section PullbackMarkSource
namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter

/-- Pull the already verified composite mark back through a growing parameter.
A single upper-half congruence is needed at the initial residue, before any Taylor lift. -/
theorem whole_factor_mark (f H : ℤ[X]) (hmonic : H.Monic) (hdeg : 0<H.natDegree)
    {M b : ℕ} (hM : 0<M) (hb : 0<b) (A j z₀ : ℤ) (z n : ℕ → ℕ)
    (hz : Tendsto z atTop atTop) (hres : ∀ x, (z x:ℤ)≡z₀ [ZMOD (M:ℤ)])
    (hsite : ∀ x, (M:ℤ)*((n x:ℤ)-j)=A*f.eval (z x:ℤ))
    (hdiv : ∀ x, b∣(H.eval (z x:ℤ)).natAbs)
    (hupper : (M:ℤ)<2*((A*(b:ℤ)^2*(f /ₘ H^2).eval z₀)%(M:ℤ))) :
    ∀ᶠ x : ℕ in atTop, let u := (H.eval (z x:ℤ)).natAbs/b
      u^2≤2*(n x%u^2) := by
  let Q := f /ₘ H^2
  have h := Phase.finite_composite_marks f H hmonic hdeg (M := (M:ℤ)) (A := A)
    (b := (b:ℤ)) (by exact_mod_cast hM) (by exact_mod_cast hb.ne') (by decide : 0<2) {j}
  have hlead : 0<H.leadingCoeff := by rw [hmonic.leadingCoeff]; decide
  filter_upwards [hz.eventually h,hz.eventually (eventually_eval_gt H hdeg hlead 0)]
    with x hx hp
  let u := (H.eval (z x:ℤ)).natAbs/b
  have hnorm : H.eval (z x:ℤ)=(b:ℤ)*u := by
    have hnat : (H.eval (z x:ℤ)).natAbs=b*u := (Nat.mul_div_cancel' (hdiv x)).symm
    calc
      H.eval (z x:ℤ) = (((H.eval (z x:ℤ)).natAbs:ℕ):ℤ) := (Int.natAbs_of_nonneg hp.le).symm
      _ = _ := by rw [hnat,Nat.cast_mul]
  apply hx j (by simp) ((n x:ℤ)-j) u (n x) (hsite x) hnorm (by ring)
  have he : Q.eval (z x:ℤ) ≡ Q.eval z₀ [ZMOD (M:ℤ)] :=
      Int.modEq_iff_dvd.mpr ((Int.modEq_iff_dvd.mp (hres x)).trans
        (Polynomial.sub_dvd_eval_sub z₀ (z x:ℤ) Q))
  have hq := (Int.ModEq.refl (A*(b:ℤ)^2)).mul he
  change (M:ℤ)<2*((A*(b:ℤ)^2*Q.eval (z x:ℤ))%(M:ℤ))
  rw [show (A*(b:ℤ)^2*Q.eval (z x:ℤ))%(M:ℤ)=_ from hq]
  exact hupper

end Erdos396.CertificateAssembly
end PullbackMarkSource

section CyclicEndpointSource
/- Integer endpoint polynomial for the explicit cyclic construction. -/
namespace Erdos396.CertificateAssembly
open Polynomial

/-- Starting with the raw numerator A t^D + c and endpoint shift L, denominator M
is removed coefficientwise on t=s+Vx. The chosen congruences then give
the required alignment d | E(x)+1 at every nonnegative x. -/
theorem cyclic_endpoint {A D M V s c L d : ℕ} (hA : 0<A) (hD : 0<D)
    (hM : 0<M) (hV : 0<V) (hMV : M∣V) (hbase : M∣A*s^D+c)
    (hco : d.Coprime M) (hdV : d∣V) (hds : d∣s) (hc : d∣c+M*(L+1)) :
    ∃ E : ℤ[X], E.natDegree=D ∧ 0<E.leadingCoeff ∧
      ∀ x : ℕ, 0≤E.eval (x:ℤ) ∧
        M*(E.eval (x:ℤ)).natAbs = A*(V*x+s)^D+c+M*L ∧ d∣(E.eval (x:ℤ)).natAbs+1 := by
  let P : ℤ[X] := C (A:ℤ) * X^D + C ((c+M*L:ℕ):ℤ)
  have hA' : (0:ℤ)<A := by exact_mod_cast hA
  have hdeg : P.natDegree=D := by
    rw [show P=C (A:ℤ) * X^D + C ((c+M*L:ℕ):ℤ) from rfl,natDegree_add_C,
      natDegree_C_mul_X_pow _ _ hA'.ne']
  have hl : 0<P.leadingCoeff := by
    change 0<(C (A:ℤ) * X^D + C ((c+M*L:ℕ):ℤ)).leadingCoeff
    rw [add_comm,leadingCoeff_add_of_degree_lt,leadingCoeff_C_mul_X_pow]
    · exact hA'
    · apply lt_of_le_of_lt degree_C_le
      rw [degree_C_mul_X_pow D hA'.ne']
      exact_mod_cast hD
  have heval (x : ℕ) : P.eval (x:ℤ) = ((A*x^D+c+M*L:ℕ):ℤ) := by
    simp [P]
    ring
  have hbs : (M:ℤ)∣P.eval (s:ℤ) := by
    rw [heval]
    exact_mod_cast (Nat.dvd_add hbase (dvd_mul_right M L))
  obtain ⟨E,hE⟩ := factor_affine P hMV hbs
  refine ⟨E,(natDegree_normalized hV hM hE).trans hdeg,
    leadingCoeff_normalized_pos hV hM hl hE,?_⟩
  intro x
  have he := eval_normalized hE (x:ℤ)
  have hy : (V:ℤ)*(x:ℤ)+s = ((V*x+s:ℕ):ℤ) := by push_cast; rfl
  rw [hy,heval] at he
  have hm' : (0:ℤ)<M := by exact_mod_cast hM
  have hpos : 0≤E.eval (x:ℤ) := by
    apply (mul_nonneg_iff_of_pos_left hm').mp
    rw [←he]
    exact Int.natCast_nonneg _
  have hn := congrArg Int.natAbs he
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at hn
  refine ⟨hpos,hn.symm, hco.dvd_of_dvd_mul_left ?_⟩
  have hdy : d∣V*x+s := dvd_add (dvd_mul_of_dvd_left hdV _) hds
  have hsum := dvd_add (dvd_mul_of_dvd_right (dvd_pow hdy hD.ne') A) hc
  rw [mul_add,mul_one,←hn]
  simpa only [mul_add,mul_one,add_assoc] using hsum

/-- At each input the per-site identity in the raw polynomial variable t directly
gives the absolute product identity consumed by RawWindow. Here the offset j counts
back from the endpoint and each raw site contains the coefficient c+M(L-j). -/
theorem cyclic_product_identity {L A D c M : ℕ} {y t : ℤ} {β : Fin L → Type*}
    [∀ j, Fintype (β j)] (a : Fin L → ℕ) (F : (j : Fin L) → β j → ℤ[X])
    (hendpoint : (M:ℤ)*y=(A:ℤ)*t^D+c+(M:ℤ)*L)
    (hsite : ∀ j : Fin L, (A:ℤ)*t^D+c+(M:ℤ)*((L:ℤ)-(j:ℕ)) =
      (a j:ℤ)*∏ k, (F j k).eval t) :
    M^L*windowAbs L y=(∏ j,a j)*∏ i : Sigma β, ((F i.1 i.2).eval t).natAbs := by
  apply multiply_site_identities y a (fun j k => (F j k).eval t)
  intro j
  rw [←hsite j,mul_sub,hendpoint]
  ring

/-- With positive modulus, an equality of the two finite valuations supplies exactly
the unit test at the base point required by the affine normalization. -/
theorem exact_at_origin_of_factorization {b p : ℕ} {y : ℤ}
    (hp : p.Prime) (hb : 0<b) (hy : y ≠ 0)
    (hv : y.natAbs.factorization p=b.factorization p) : ¬(p:ℤ)*(b:ℤ) ∣ y := by
  intro hd
  have hd' : p*b∣y.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd)
  have hle := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hp.ne_zero hb.ne')
     (Int.natAbs_ne_zero.mpr hy)).mpr hd' p
  rw [Nat.factorization_mul hp.ne_zero hb.ne',Finsupp.add_apply,hp.factorization_self,hv] at hle
  omega

end Erdos396.CertificateAssembly
end CyclicEndpointSource

section FinalProgressionSource
/- A single Taylor refinement of an integral frozen endpoint. Every new period prime
already divides the incoming modulus. All old uniform parameter constraints survive. -/

namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter

theorem tendsto_natural_progression {V : ℕ} (hV : 0<V) (s : ℕ) :
    Tendsto (fun x : ℕ => s+V*x) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_id
  exact Filter.Eventually.of_forall fun x =>
    (Nat.le_mul_of_pos_left x hV).trans (Nat.le_add_left _ _)

/-- A genuine fixed-prime simultaneous lift, with a prime-support-preserving period.
Only nonvanishing of the endpoint derivative as a polynomial is needed: a working
point is chosen inside the already frozen progression. -/
theorem refine_fixed_carries (E : ℤ[X]) (hdeg : 0<E.natDegree)
    (hpos : ∀ x : ℕ, 0≤E.eval (x:ℤ)) (V K : ℕ) :
    ∃ a Q : ℕ, 0<Q ∧ (∀ p : ℕ, p.Prime → p∣Q → p∣V) ∧
      ∀ x : ℕ, ∀ p ∈ V.primeFactors,
        K.factorization p ≤ (E.eval ((a+Q*x:ℕ):ℤ)).natAbs.centralBinom.factorization p := by
  classical
  obtain ⟨c,hc⟩ := (eventually_eval_ne (derivative_ne_zero.mpr hdeg.ne')).exists
  have hder : (1:ℤ)*E.derivative.eval (c:ℤ)≠0 := by simpa using hc
  let S := V.primeFactors
  let P (p : ℕ) := TaylorLift.period ((1:ℤ)*E.derivative.eval (c:ℤ)) p (K.factorization p) 0
  let Q := S.prod P
  obtain ⟨R,hR,hw⟩ := TaylorLift.finite_carries E (c:ℤ) 1 hder S
    (fun _ hp => (Nat.mem_primeFactors.mp hp).1) K.factorization 0
  have hQ : 0<Q := Nat.zero_lt_of_lt hR
  refine ⟨c+R,Q,hQ,?_,?_⟩
  · intro p hp hdiv
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff P).mp hdiv
    have hpd : p∣q := hp.dvd_of_dvd_pow hpq
    have hqp := Nat.mem_primeFactors.mp hq
    exact ((Nat.prime_dvd_prime_iff_eq hp hqp.1).mp hpd) ▸ hqp.2.1
  · intro x p hp
    apply hw x p hp 0 (by norm_num) (by norm_num)
    rw [Int.natAbs_of_nonneg (hpos _)]
    simp only [Nat.cast_add,Nat.cast_mul,one_mul,add_zero,add_assoc]
    simp [Q,P]

theorem refined_support {p V Q : ℕ} (hp : p.Prime) (hQ : ∀ q : ℕ, q.Prime → q∣Q → q∣V)
    (h : p∣V*Q) : p∣V :=
  (hp.dvd_mul.mp h).elim id (hQ p hp)

/-- Ascending sites N+i+1 and the descending factorial at E=N+L have the same
absolute product, including at signed specializations. -/
theorem windowAbs_ascending (L : ℕ) (y : ℤ) :
    windowAbs L y=∏ i : Fin L, (y-(L:ℤ)+(i.val+1)).natAbs := by
  rw [windowAbs,←Fin.prod_univ_eq_prod_range (fun j : ℕ => (y-(j:ℤ)).natAbs) L]
  rw [←Equiv.prod_comp (Fin.revPerm (n := L)) (fun j : Fin L => (y-(j.val:ℤ)).natAbs)]
  apply Finset.prod_congr rfl
  intro i _
  change (y-((L-(i.val+1):ℕ):ℤ)).natAbs=_
  rw [Nat.cast_sub (by omega : i.val+1≤L)]
  push_cast
  congr 1
  ring

/-- Normalizing the product by the common denominator also works in the site order
used by the labelled cyclotomic polynomials. -/
theorem ascending_site_product {L M : ℕ} {β : Fin L → Type*} [∀ i,Fintype (β i)]
    (y : ℤ) (a : Fin L → ℕ) (F : (i : Fin L) → β i → ℤ)
    (h : ∀ i, (M:ℤ)*(y-(L:ℤ)+(i.val+1))=(a i:ℤ)*∏ k,F i k) :
    M^L*windowAbs L y=(∏ i,a i)*∏ r : Sigma β,(F r.1 r.2).natAbs := by
  classical
  rw [windowAbs_ascending]
  calc
    _ = ∏ i : Fin L, M*(y-(L:ℤ)+(i.val+1)).natAbs := by rw [prod_mul_distrib]; simp
    _ = ∏ i : Fin L, a i*∏ k,(F i k).natAbs := by
      apply prod_congr rfl
      intro i _
      have hh := congrArg Int.natAbsHom (h i)
      simpa only [map_mul,map_prod,Int.natAbsHom_apply,Int.natAbs_natCast] using hh
    _ = _ := by rw [prod_mul_distrib,Fintype.prod_sigma]

end Erdos396.CertificateAssembly
end FinalProgressionSource

section PencilMarkSource
namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter CyclotomicSupply

def siteCoefficient {L : ℕ} (c M : ℕ) (i : Fin L) := c+M*(i.val+1)

noncomputable abbrev WindowClass {L : ℕ} (g B : Fin L → ℕ)
    (c M d τ r V : ℕ) (b : Row g → ℕ) :=
  NormalizedCRT.FrozenPhaseWindow (rowPoly g B)
    (fun j => GoodRoot.integerQuotient (g j.1) j.2.val)
    (fun j => (siteCoefficient c M j.1:ℤ))
    (fun j => (B j.1:ℤ)*(τ:ℤ)^otherProduct g j.1)
    M d τ (∏ i : Fin L,siteCoefficient c M i) r V b

theorem scaled_power_site {L C₀ c M : ℕ} (g B : Fin L → ℕ) (i : Fin L)
    (hC : C₀=siteCoefficient c M i*(B i)^(g i)) (t : ℕ) :
    C₀*t^(∏ j,g j)+siteCoefficient c M i =
      siteCoefficient c M i*((B i*t^(otherProduct g i))^(g i)+1) := by
  rw [hC,mul_pow,←pow_mul,mul_comm (otherProduct g i) (g i),full_degree]
  ring

/-- For the actual scaled cyclotomic indices, their monic quotients and frozen
multipliers, every raw row has the endpoint's second-level mark on the common AP. -/
theorem pencil_marks {L c M d τ C₀ r V : ℕ} (g B : Fin L → ℕ) (b : Row g → ℕ)
    (hM : 0<M) (hg : ∀ i, 0<g i) (hB : ∀ i, 0<B i)
    (hC : ∀ i,C₀=siteCoefficient c M i*(B i)^(g i))
    (w : WindowClass g B c M d τ r V b)
    (n : ℕ → ℕ) (he : ∀ x, M*n x=C₀*(r+V*x)^(∏ j,g j)+c+M*L) (j : Row g) :
    ∀ᶠ x : ℕ in atTop, let u := ((rowPoly g B j).eval ((r+V*x:ℕ):ℤ)).natAbs/b j
      u^2≤2*(n x%u^2) := by
  let i := j.1
  let m := otherProduct g i
  let z (x : ℕ) := B i*(r+V*x)^m
  let f : ℤ[X] := X^(g i)+1
  let H := cyclotomic (2*j.2.val) ℤ
  let A := siteCoefficient c M i
  let shift := (L:ℤ)-(i.val+1)
  have hm : 0 < m := Finset.prod_pos fun k _ => hg k
  have hz : Tendsto z atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natural_progression w.positive r)
    exact Filter.Eventually.of_forall fun x =>
      (Nat.le_pow (a := r+V*x) hm).trans (Nat.le_mul_of_pos_left _ (hB i))
  have hres x : (z x:ℤ)≡(B i:ℤ)*(τ:ℤ)^m [ZMOD (M:ℤ)] := by
    rw [←Nat.cast_pow,←Nat.cast_mul]
    apply Int.natCast_modEq_iff.mpr
    have ht : r+V*x≡r [MOD V] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl r)
    exact (Nat.ModEq.refl (B i)).mul (((ht.of_dvd w.modulus_dvd).trans w.designated_class).pow m)
  have hrow (x : ℕ) : (rowPoly g B j).eval ((r+V*x:ℕ):ℤ)=H.eval (z x:ℤ) := by
    simp only [rowPoly,eval_comp,eval_mul,eval_C,eval_pow,eval_X, H,z, i,m,Nat.cast_mul,Nat.cast_pow]
  have hsite (x : ℕ) : (M:ℤ)*((n x:ℤ)-shift)=(A:ℤ)*f.eval (z x:ℤ) := by
    have hel : (M:ℤ)*(n x:ℤ)=(C₀:ℤ)*((r+V*x:ℕ):ℤ)^(∏ k,g k)+c+(M:ℤ)*L := by
      exact_mod_cast he x
    have hpol := scaled_power_site g B i (hC i) (r+V*x)
    have hpp : (C₀:ℤ)*((r+V*x:ℕ):ℤ)^(∏ k,g k)+(A:ℤ) =
        (A:ℤ)*((z x:ℤ)^(g i)+1) := by exact_mod_cast hpol
    simp only [f,eval_add,eval_pow,eval_X,eval_one,shift]
    rw [←hpp,mul_sub,hel]
    dsimp [A,siteCoefficient]
    ring
  have hdiv x : b j∣(H.eval (z x:ℤ)).natAbs := by
    rw [←hrow]
    exact Int.natCast_dvd.mp (w.cofactor_at x j)
  have hdeg : 0<H.natDegree := by
    rw [show H=cyclotomic (2*j.2.val) ℤ from rfl,natDegree_cyclotomic]
    exact Nat.totient_pos.mpr (Nat.mul_pos (by decide) (Nat.pos_of_mem_divisors j.2.property))
  have hres0 := w.strict_phase j _ (Int.ModEq.refl _)
  have hmarks := whole_factor_mark f H (cyclotomic.monic _ ℤ) hdeg hM (w.cofactor_pos j)
    (A:ℤ) shift ((B i:ℤ)*(τ:ℤ)^m) z n hz hres hsite hdiv hres0
  filter_upwards [hmarks] with x hx
  simpa only [hrow] using hx

end Erdos396.CertificateAssembly
end PencilMarkSource

section FrozenPencilAssemblySource
/- Global assembly on the actual labelled cyclotomic rows. -/
namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter CyclotomicSupply

/-- The frozen class and its chosen units produce a fully populated raw certificate.
All remaining conditions in this interface concern the pencil coefficients, its initial
base congruences, and the local frozen class before the final Taylor refinement. -/
theorem rawWindow_of_frozen_pencil {L c M d τ C₀ r V : ℕ} (g B : Fin L → ℕ)
    (b : Row g → ℕ) (hc : 0<c) (hM : 0<M) (hC₀ : 0<C₀) (hco : d.Coprime M)
    (halign : d∣c+M*(L+1)) (hbase : M∣C₀*τ^(∏ j,g j)+c)
    (hg : ∀ i, 0<g i) (ho : ∀ i, Odd (g i)) (hB : ∀ i,0<B i)
    (hC : ∀ i,C₀=siteCoefficient c M i*(B i)^(g i))
    (rows : ∀ j, 0<(rowPoly g B j).natDegree ∧ 0<(rowPoly g B j).leadingCoeff ∧
      Irreducible ((rowPoly g B j).map (Int.castRingHom ℚ)) ∧ (rowPoly g B j).eval 0=1)
    (w : WindowClass g B c M d τ r V b) : Nonempty (RawWindow L d (Row g)) := by
  classical
  let D := ∏ i,g i
  let a := @siteCoefficient L c M
  let P := ∏ i,a i
  let K := (P*∏ j,b j)/M^L
  have hD : 0<D := Finset.prod_pos fun i _ => hg i
  have hbase' : M∣C₀*r^D+c := by
    have he : C₀*r^D+c≡C₀*τ^D+c [MOD M] :=
      ((Nat.ModEq.refl C₀).mul (w.designated_class.pow D)).add (Nat.ModEq.refl c)
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hbase))
  obtain ⟨E₀,hdE,hlE,hE⟩ := cyclic_endpoint hC₀ hD hM w.positive w.modulus_dvd
    hbase' hco w.align_dvd w.zero_class halign
  let n₀ (x : ℕ) := (E₀.eval (x:ℤ)).natAbs
  have hn₀ (x : ℕ) : M*n₀ x=C₀*(r+V*x)^D+c+M*L := by
    simpa only [n₀,add_comm (V*x) r] using (hE x).2.1
  have hmarks := pencil_marks g B b hM hg hB hC w n₀ hn₀
  obtain ⟨u,q,hq,hqS,hlift⟩ := refine_fixed_carries E₀ (hdE ▸ hD) (fun x => (hE x).1) V K
  let step := V*q
  let base := r+V*u
  let ξ (x : ℕ) := u+q*x
  let t (x : ℕ) := r+V*ξ x
  let E := E₀.comp (affine (u:ℤ) q)
  have hEcomp : E₀.comp (affine (u:ℤ) q)=C ((1:ℕ):ℤ)*E := by simp [E]
  have hev (x : ℕ) : E.eval (x:ℤ)=E₀.eval (ξ x:ℤ) := by
    change (E₀.comp (affine (u:ℤ) q)).eval (x:ℤ)=_
    rw [eval_comp,eval_affine]
    congr 1
    simp [ξ,add_comm]
  have hpar (x : ℕ) : (step:ℤ)*(x:ℤ)+base=(t x:ℤ) := by
    dsimp [base,step,t,ξ]
    ring
  have hP : 0<P := Finset.prod_pos fun i _ => Nat.add_pos_left hc _
  have hVstep : V∣step := dvd_mul_right _ _
  refine ⟨{
    E := E, F := rowPoly g B, s := (base:ℤ), V := step, M := M, A := P, b := b
    positiveV := Nat.mul_pos w.positive hq, positiveM := hM, positiveA := hP
    positiveB := w.cofactor_pos, modulus_dvd := w.modulus_dvd.trans hVstep
    fixed_support := fun p _ hp => (hp.trans w.fixed_dvd).trans hVstep
    cofactor_dvd := fun i => (w.cofactor_dvd i).trans hVstep
    cofactor_at_origin := fun i => w.cofactor_at u i
    exact_at_origin := fun p hp hd i => w.exact_at u i p hp (refined_support hp hqS hd)
    endpoint_degree := ?_, endpoint_lead := leadingCoeff_normalized_pos hq (by decide) hlE hEcomp
    row_degree := fun j => (rows j).1, row_lead := fun j => (rows j).2.1
    row_irreducible := fun j => (rows j).2.2.1, row_at_zero := fun j => (rows j).2.2.2
    distinct_rows := rows_injective g B hM ho hC (fun j => (rows j).1)
    numerator_identity := ?_, aligned := ?_, fixed_carry := ?_, moving_carry := ?_
  }⟩
  · rw [natDegree_normalized hq (by decide) hEcomp,hdE]
    exact hD
  · intro x
    rw [hpar]
    apply ascending_site_product (E.eval (x:ℤ)) a
      (fun i k => (rowPoly g B ⟨i,k⟩).eval (t x:ℤ))
    intro i
    have h := site_eval_product g B i (t x:ℤ) (ho i) (hC i)
    change (M:ℤ)*(E.eval (x:ℤ)-(L:ℤ)+(i.val+1)) =
      ((c+M*(i.val+1):ℕ):ℤ)*∏ k : {h : ℕ // h∈(g i).divisors},(rowPoly g B ⟨i,k⟩).eval (t x:ℤ)
    rw [←h,hev]
    have haa := hn₀ (ξ x)
    have heint : (M:ℤ)*E₀.eval (ξ x:ℤ)=(C₀:ℤ)*(t x:ℤ)^D+c+(M:ℤ)*L := by
      have hn : ((n₀ (ξ x):ℕ):ℤ)=E₀.eval (ξ x:ℤ) := Int.natAbs_of_nonneg (hE _).1
      rw [←hn]
      exact_mod_cast haa
    change (M:ℤ)*(E₀.eval (ξ x:ℤ)-(L:ℤ)+(i.val+1)) =
      (C₀:ℤ)*(t x:ℤ)^D+((c+M*(i.val+1):ℕ):ℤ)
    rw [mul_add,mul_sub,heint]
    push_cast
    ring
  · exact Filter.Eventually.of_forall fun x => by rw [hev]; exact (hE (ξ x)).2.2
  · intro p hp _
    have hpp := Nat.mem_primeFactors.mp hp
    have hmem : p∈V.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hpp.1,refined_support hpp.1 hqS hpp.2.1,w.positive.ne'⟩
    exact Filter.Eventually.of_forall fun x => by rw [hev]; exact hlift x p hmem
  · intro j
    filter_upwards [(tendsto_natural_progression hq u).eventually (hmarks j)] with x hx
    rw [hpar,hev]
    exact hx

end Erdos396.CertificateAssembly
end FrozenPencilAssemblySource

section RegisteredCertificateSource
namespace Erdos396.CyclotomicSupply

/-- The arithmetic input of the registered Schinzel reduction, unconditionally. -/
theorem registered_certificate :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 := by
  intro L d hL hd
  obtain ⟨g,B,M,τ,C₀,c,t,V,b,hM,hMd,halign,hbase,hC,hc,ho,hp,hB,row,hf⟩ :=
    precertificate L d (by omega) hd
  obtain ⟨w⟩ := CertificateAssembly.rawWindow_of_frozen_pencil g B b hc hM hC hMd halign hbase
    hp ho (fun i => (hB i).1) (fun i => (hB i).2.2) row hf
  exact w.certificate

end Erdos396.CyclotomicSupply
end RegisteredCertificateSource

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 :=
  Erdos396.CyclotomicSupply.registered_certificate
