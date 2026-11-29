import VariableCoreComponents

/-! Two elementary obstructions for a sole repeated odd prime power.
These specialize the ordinary prime-power budget from the registered R2
decomposition by @ubuwaits and the unitary-divisor product formula by
@adammcarter. The cubic source construction in VariableCoreCandidates only
concerns candidate cores. Here the balance of an actual number is essential. -/

namespace CubicCollision
open VariableCoreComponents CorePair

private theorem shifts_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (sub : T ⊆ vertices n) : (∏ x ∈ T, (1 + x)) ∣ 2 * n := by
  rw [← (component_products hn).2]
  exact dvd_mul_of_dvd_right (Finset.prod_dvd_prod_of_subset _ _ (1 + ·) sub) _

private theorem base_of_square {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (r2 : r ≠ 2) (square : r^2 ∣ 2*n) : r ∈ bases n := by
  have cop : r.Coprime 2 := pr.coprime_iff_not_dvd.mpr
    (fun d => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  have d := (cop.pow_left 2).dvd_of_dvd_mul_left square
  exact mem_bases.mpr ⟨pr, r2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mp d⟩

/-- An odd prime dividing the shifts of two distinct full odd components
is itself a repeated base. The components may be prime or composite. -/
theorem two_shift_collision {n r x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (r2 : r ≠ 2) (hx : x ∈ vertices n) (hy : y ∈ vertices n)
    (ne : x ≠ y) (dx : r ∣ 1+x) (dy : r ∣ 1+y) : r ∈ bases n := by
  have factor := shifts_dvd hn {x,y} (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
  simp [ne] at factor
  apply base_of_square hn pr r2
  exact (show r^2 ∣ (1+x)*(1+y) by rw [pow_two]; exact Nat.mul_dvd_mul dx dy).trans factor

private theorem sole {n p e : ℕ} (core_eq : core n = p^e) (pp : p.Prime) (he : e ≠ 0) :
    p^e ∈ vertices n ∧ bases n = {p} := by
  have fs := Nat.primeFactors_prime_pow he pp
  have bases_eq : (core n).primeFactors = bases n :=
    OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart (S := bases n) (n := n) (Finset.filter_subset ..)
  have bs : bases n = {p} := by rw [←bases_eq, core_eq, fs]
  have count := marked_card n
  rw [core_eq, fs, Finset.card_singleton] at count
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp count
  have value := marked_product n
  rw [hw, Finset.prod_singleton, core_eq] at value
  exact ⟨Finset.mem_union_right _ (by rw [hw, Finset.mem_singleton]; exact value.symm), bs⟩

private theorem simple_of_source {n p e q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core_eq : core n = p^e) (pp : p.Prime) (he : e ≠ 0) (pq : q.Prime)
    (q2 : q ≠ 2) (src : q ∣ p^e+1) : q ∈ simple n := by
  obtain ⟨vertex, bs⟩ := sole core_eq pp he
  have shift := shifts_dvd hn {p^e} (Finset.singleton_subset_iff.mpr vertex)
  rw [Finset.prod_singleton, Nat.add_comm 1] at shift
  have d := (pq.dvd_mul.mp (src.trans shift)).resolve_left
    (fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h))
  have m := Nat.mem_primeFactors.mpr ⟨pq,d,hn.2.ne'⟩
  by_cases eq : n.factorization q = 1
  · exact mem_simple.mpr ⟨pq,q2,eq⟩
  have qb : q ∈ bases n := Finset.mem_filter.mpr ⟨m,q2,eq⟩
  rw [bs, Finset.mem_singleton] at qb
  subst q
  exact (pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p he)).mpr src)).elim

/-- No prime -1 modulo 1081 can be the sole repeated odd base with an odd
exponent. The source supplies 23 and 47, whose two shifts both contain 3. -/
theorem no_1081 {n p e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (he : Odd e) (h : p % 1081 = 1080) : core n ≠ p^e := by
  intro eq
  have nz := he.pos.ne'
  have ap : 1081 ∣ p+1 := by omega
  have all : 1081 ∣ p^e+1 := ap.trans
    (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow p 1)
  have s23 := simple_of_source hn eq pp nz (by decide : Nat.Prime 23) (by decide)
    ((by decide : 23 ∣ 1081).trans all)
  have s47 := simple_of_source hn eq pp nz (by decide : Nat.Prime 47) (by decide)
    ((by decide : 47 ∣ 1081).trans all)
  have b := two_shift_collision hn Nat.prime_three (by decide)
    (Finset.mem_union_left (marked n) s23) (Finset.mem_union_left (marked n) s47)
    (by decide) (by decide) (by decide)
  rw [(sole eq pp nz).2, Finset.mem_singleton] at b
  omega

/-- A prime 2 modulo 3 cannot be the base of a sole repeated odd cube. -/
theorem no_cube_two_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (h : p % 3 = 2) : core n ≠ p^3 := by
  intro eq
  let k := p / 3
  have step : p = 3*k + 2 := by dsimp [k]; omega
  have nine : 9 ∣ p^3+1 := by
    refine ⟨3*k^3 + 6*k^2 + 4*k + 1, ?_⟩
    conv_lhs => rw [step]
    ring
  obtain ⟨vertex, bs⟩ := sole eq pp (by decide)
  have shift := shifts_dvd hn {p^3} (Finset.singleton_subset_iff.mpr vertex)
  rw [Finset.prod_singleton, Nat.add_comm 1] at shift
  have b := base_of_square hn Nat.prime_three (by decide) (nine.trans shift)
  rw [bs, Finset.mem_singleton] at b
  omega

end CubicCollision
