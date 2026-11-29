import BalancedConjectures
import FormalConjectures.Wikipedia.Schinzel

/-! # Simultaneous prime or balanced squarefree values on the normalized pencil

The hypothesis only describes the prime factors and their sizes inside each
individual row. Global prime disjointness follows from the fixed resultants. -/
namespace Erdos396.BalancedRows
open Finset Polynomial Filter
open scoped Topology

/-- At unbounded parameters each individual row is prime or is a product of
its degree many distinct primes lying in the preselected open size intervals. -/
def IndependentSupply : Prop := ∀ L d : ℕ, ∀ hL : 19≤L, ∀ hd : 0<d,
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  ∃ boxes : Finset (Box F.E.natDegree (F.E.leadingCoeff.natAbs:ℝ)), ∀ A : ℕ, ∃ t ≥ A,
    ∀ f ∈ F.fs, let u := (f.eval (t:ℤ)).natAbs
      u.Prime ∨ (u=u.primeFactors.prod id ∧ u.primeFactors.card=f.natDegree ∧
        ∀ p ∈ u.primeFactors, ∃ J ∈ boxes, J.lo*(t:ℝ)<p ∧ (p:ℝ)<J.hi*t)

/-- The original simultaneous-prime hypothesis allows the first alternative everywhere. -/
theorem independent_of_schinzel (h : type_of% @_root_.Schinzel.schinzel_conjecture) :
    IndependentSupply := by
  classical
  intro L d hL hd
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  refine ⟨∅,?_⟩
  intro A
  obtain ⟨t,ht,hA⟩ := (Set.infinite_coe_iff.mp (h F.fs F.bun F.admissible)).exists_gt A
  exact ⟨t,hA.le,fun f hf => Or.inl (ht f hf)⟩

/-- Above a fixed threshold all prime divisors in the alternative are too
large to divide the content or a resultant of different pencil rows. -/
theorem boxed_of_independent (supply : IndependentSupply) : BoxedSupply := by
  classical
  intro L d hL hd
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  obtain ⟨C,hC⟩ := Erdos396.CertificateAssembly.pencil_separated L d hL hd
  obtain ⟨boxes,hs⟩ := supply L d hL hd
  let B := max C F.K
  have hgrowth : ∀ᶠ t : ℕ in atTop, ∀ f∈F.fs, B < (f.eval (t:ℤ)).natAbs := by
    apply F.fs.eventually_all.mpr
    intro f hf
    have hb := F.bun f hf
    have deg := Polynomial.natDegree_pos_iff_degree_pos.mpr ((by decide : (0:WithBot ℕ)<1).trans_le hb.1)
    filter_upwards [Erdos396.CertificateAssembly.eventually_eval_gt f deg hb.2.2 B] with t h
    exact_mod_cast h.trans_le Int.le_natAbs
  have hsize : ∀ᶠ t : ℕ in atTop, ∀ J∈boxes, (B:ℝ)<J.lo*t := by
    apply boxes.eventually_all.mpr
    intro J _
    obtain ⟨k,hk⟩ := exists_nat_gt ((B:ℝ)/J.lo)
    filter_upwards [eventually_ge_atTop k] with t ht
    have H : (k:ℝ)≤(t:ℝ) := by exact_mod_cast ht
    exact (div_lt_iff₀ J.positive).mp (hk.trans_le H) |>.trans_eq (mul_comm ..)
  obtain ⟨V,hV⟩ := eventually_atTop.mp (hgrowth.and hsize)
  refine ⟨boxes,?_⟩
  intro A
  obtain ⟨t,ht,hrow⟩ := hs (max V A)
  obtain ⟨hbig,hbox⟩ := hV t ((le_max_left V A).trans ht)
  have large (f : ℤ[X]) (hf : f∈F.fs) (p : ℕ) (hp : p∈(f.eval (t:ℤ)).natAbs.primeFactors) : B<p := by
    rcases hrow f hf with h|h
    · have eq : p=(f.eval (t:ℤ)).natAbs := by simpa [h.primeFactors] using hp
      exact eq ▸ hbig f hf
    · obtain ⟨J,hJ,hp1,_⟩ := h.2.2 p hp
      exact_mod_cast (hbox J hJ).trans hp1
  refine ⟨t,(le_max_right V A).trans ht,Nat.primeFactors,?_,?_⟩
  · intro u hu v hv hne
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.disjoint_left.mpr
    intro p hpf hpg
    have fg : f≠g := by rintro rfl; exact hne rfl
    have hle := hC f hf g hg fg t p (Nat.mem_primeFactors.mp hpf).2.1 (Nat.mem_primeFactors.mp hpg).2.1
    exact (not_lt_of_ge (hle.trans (le_max_left C F.K))) (large f hf p hpf)
  · intro f hf
    rcases hrow f hf with h|h
    · exact Or.inl ⟨h,h.primeFactors⟩
    · refine Or.inr ⟨h.1,h.2.1,?_⟩
      intro p hp
      exact ⟨(Nat.mem_primeFactors.mp hp).1,(le_max_right C F.K).trans_lt (large f hf p hp),h.2.2 p hp⟩

theorem aligned_of_independent (h : IndependentSupply) (L q A : ℕ) (hq : 0<q) :
    ∃ n : ℕ, A≤n ∧ L≤n ∧ q∣n+1 ∧ n.descFactorial L ∣ n.centralBinom :=
  aligned_descending (boxed_of_independent h) L q A hq

theorem originals_of_independent (h : IndependentSupply) :
    (type_of% @_root_.Erdos396.erdos_396) ∧ (type_of% @_root_.Erdos727.erdos_727) :=
  both_originals (boxed_of_independent h)

#print axioms independent_of_schinzel
#print axioms boxed_of_independent
#print axioms aligned_of_independent
#print axioms originals_of_independent
end Erdos396.BalancedRows
