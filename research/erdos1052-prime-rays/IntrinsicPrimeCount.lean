import OriginalFiniteness
import MarkedSupply

/-! # Two bounds on actual unitary perfect numbers

The exceptional primes are recognizable from the integer p alone. Membership
does not depend on another prime factor being present in the same number.
Every member of either class is seven modulo eight. The additive identity
therefore counts the same primes in the successors, up to a fixed-core term.
This combines @ubuwaits's fixed-core reduction, @adammcarter's unitary divisor
formula, and the prime-path and residue-height results of OriginalFiniteness.
-/
namespace IntrinsicPrimeCount
open LiftedPrimes (part exponent)
open ShiftPotential (same_phase lifted)
open MersenneSupplyCount (sigma)

def selected (v p : ℕ) : Prop :=
  (8∣1+p ∧ part p=1) ∨
    ((part p).Prime ∧ v∣1+p ∧ same_phase p (part p) ∧ ¬lifted (exponent p))

instance (v : ℕ) : DecidablePred (selected v) := fun p => by unfold selected; infer_instance

/-- One absolute bound on the number of distinct selected divisors of actual numbers. -/
def GlobalBound (v : ℕ) : Prop :=
  ∃ K : ℕ, ∀ n, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.filter (selected v)).card ≤ K

private def AtCore (g : Finset ℕ → ℕ) : Prop :=
  ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := sigma b
      5≤a → 4≤S.card → S⊆Finset.Icc 3 u → (∀p∈S,p.Prime ∧ ¬p∣b) →
      u*(∏p∈S,(1+p))=(2*b)*(∏p∈S,p) → g S≤K

/-- The fixed-core arithmetic bound on the shifted simple primes. -/
def SupplierBound (v : ℕ) : Prop := AtCore (fun S => ∑q∈S,MarkedSupply.weight (selected v) (1+q))

private theorem mod_eight {v p : ℕ} (hv : 8∣v) (_ : p.Prime) (s : selected v p) : p%8=7 := by
  rcases s with h|h
  · have := h.1; omega
  · have := hv.trans h.2.1; omega

private theorem large_terminal {p : ℕ} (big : 3<p) (unit : part p=1) : 8∣1+p := by
  have prod := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  change (2^((1+p).factorization 2))*part p=1+p at prod
  rw [unit,mul_one] at prod
  let k := (1+p).factorization 2
  change 2^k=1+p at prod
  have k3 : 3≤k := by
    by_contra! small
    interval_cases k <;> norm_num at prod <;> omega
  have dvd := Nat.pow_dvd_pow 2 k3
  rw [prod] at dvd
  exact dvd

private theorem of_finite (v : ℕ) (h : {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite) :
    GlobalBound v := by
  let size (n : ℕ) := (n.primeFactors.filter (selected v)).card
  obtain ⟨K,up⟩ := (h.image size).bddAbove
  exact ⟨K,fun n hn => up ⟨n,hn,rfl⟩⟩

private theorem support_bound {v : ℕ} (h : GlobalBound v) :
    AtCore (fun S => (S.filter (selected v)).card) := by
  obtain ⟨K,high⟩ := h
  intro c hc _
  refine ⟨K,?_⟩
  intro a S
  dsimp only
  intro _ _ _ hp balance
  let b := 2^a*c
  have bp : 0<b := Nat.mul_pos (by positivity) hc.pos
  have actual := FixedCoreEquivalence.unitaryPerfect_of_balance bp S hp balance
  apply le_trans _ (high _ actual)
  apply Finset.card_le_card
  intro p mem
  obtain ⟨pm,mark⟩ := Finset.mem_filter.mp mem
  apply Finset.mem_filter.mpr ⟨?_,mark⟩
  exact Nat.mem_primeFactors.mpr ⟨(hp p pm).1,
    (Finset.dvd_prod_of_mem id pm).trans (dvd_mul_left _ b),actual.2.ne'⟩

private theorem split_bound {v : ℕ} (h : AtCore (fun S => (S.filter (selected v)).card)) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LiftedPrimes.KeptCount v := by
  classical
  constructor
  · intro c hc strong
    obtain ⟨K,up⟩ := h c hc strong
    refine ⟨K+1,?_⟩
    intro a S
    dsimp only
    intro ha count sub hp balance
    have bound := up a S ha count sub hp balance
    change (S.filter (selected v)).card ≤ K at bound
    have incl : S.filter (fun q => part q=1) ⊆ insert 3 (S.filter (selected v)) := by
      intro p mem
      obtain ⟨pm,u⟩ := Finset.mem_filter.mp mem
      have lo := (Finset.mem_Icc.mp (sub pm)).1
      by_cases three : p=3
      · simp [three]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨pm,Or.inl ⟨large_terminal (by omega) u,u⟩⟩)
    exact ((Finset.card_le_card incl).trans (Finset.card_insert_le _ _)).trans (by omega)
  · intro c hc strong
    obtain ⟨K,up⟩ := h c hc strong
    refine ⟨K,?_⟩
    intro a S
    dsimp only
    intro ha count sub hp balance
    apply le_trans _ (up a S ha count sub hp balance)
    apply Finset.card_le_card
    intro p mem
    obtain ⟨pm,rm,rest⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨pm,Or.inr ⟨(hp _ rm).1,rest⟩⟩

private theorem weight_iff {v : ℕ} (hv : 8∣v) :
    AtCore (fun S => (S.filter (selected v)).card) ↔ SupplierBound v := by
  constructor <;> intro given c hc power <;> obtain ⟨K,bound⟩ := given c hc power
  · refine ⟨K+MarkedSupply.weight (selected v) c,?_⟩
    intro a S
    dsimp only
    intro ha count sub hp balance
    have up := bound a S ha count sub hp balance
    change (S.filter (selected v)).card ≤ K at up
    have eq := MarkedSupply.balance_identity (selected v) (fun _ => mod_eight hv)
      (by omega : 0<a) hc (fun q hq => (hp q hq).1) balance
    omega
  · refine ⟨K+MarkedSupply.weight (selected v) (sigma c),?_⟩
    intro a S
    dsimp only
    intro ha count sub hp balance
    have up := bound a S ha count sub hp balance
    change (∑q∈S,MarkedSupply.weight (selected v) (1+q)) ≤ K at up
    have eq := MarkedSupply.balance_identity (selected v) (fun _ => mod_eight hv)
      (by omega : 0<a) hc (fun q hq => (hp q hq).1) balance
    omega

private theorem exact_bounds {v : ℕ} (hv : 8∣v)
    (prior : (type_of% @_root_.Erdos1052.erdos_1052) ↔
      OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LiftedPrimes.KeptCount v) :
    ((type_of% @_root_.Erdos1052.erdos_1052) ↔ OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ GlobalBound v) ∧
    ((type_of% @_root_.Erdos1052.erdos_1052) ↔ OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ SupplierBound v) := by
  constructor
  · exact ⟨fun fin => ⟨(prior.mp fin).1,of_finite v fin⟩,
      fun ⟨core,b⟩ => prior.mpr ⟨core,split_bound (support_bound b)⟩⟩
  · exact ⟨fun fin => ⟨(prior.mp fin).1,(weight_iff hv).mp (support_bound (of_finite v fin))⟩,
      fun ⟨core,b⟩ => prior.mpr ⟨core,split_bound ((weight_iff hv).mpr b)⟩⟩

theorem root_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ GlobalBound 32 :=
  (exact_bounds (by decide) OriginalFiniteness.root_iff).1

theorem root_iff_supply : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ SupplierBound 32 :=
  (exact_bounds (by decide) OriginalFiniteness.root_iff).2

theorem root_iff_512 (oneFive : PrimeRayFour.NoOneFive) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ GlobalBound 512 :=
  (exact_bounds (by decide) (OriginalFiniteness.root_iff_512 oneFive)).1

theorem root_iff_supply_512 (oneFive : PrimeRayFour.NoOneFive) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ SupplierBound 512 :=
  (exact_bounds (by decide) (OriginalFiniteness.root_iff_512 oneFive)).2

end IntrinsicPrimeCount
#print axioms IntrinsicPrimeCount.root_iff
#print axioms IntrinsicPrimeCount.root_iff_supply
#print axioms IntrinsicPrimeCount.root_iff_512
