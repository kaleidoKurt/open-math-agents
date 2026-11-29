import PencilWitnesses
import RatioBoxes

/-! # A mixed prime and balanced-factor hypothesis for both catalogue statements -/
namespace Erdos396.BalancedRows
open Finset Polynomial Filter
open scoped Topology

/-- A finite list of permitted relative-size intervals is chosen once for the
whole parameter progression. Each row is prime or has its degree many distinct
prime factors, all in these intervals after division by the parameter. -/
def BoxedSupply : Prop := ∀ L d : ℕ, ∀ hL : 19≤L, ∀ hd : 0<d,
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  ∃ boxes : Finset (Box F.E.natDegree (F.E.leadingCoeff.natAbs:ℝ)), ∀ A : ℕ, ∃ t ≥ A,
    let U := F.fs.image fun f => (f.eval (t:ℤ)).natAbs
    ∃ parts : ℕ → Finset ℕ, Set.PairwiseDisjoint (↑U) parts ∧
      ∀ f ∈ F.fs, let u := (f.eval (t:ℤ)).natAbs
        (u.Prime ∧ parts u={u}) ∨
        (u=(parts u).prod id ∧ (parts u).card=f.natDegree ∧
          ∀ p ∈ parts u, p.Prime ∧ F.K < p ∧
            ∃ J ∈ boxes, J.lo*(t:ℝ) < p ∧ (p:ℝ) < J.hi*t)

/-- Global simultaneous primality implies this supply via the singleton option. -/
theorem boxed_of_schinzel (h : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H1) :
    BoxedSupply := by
  classical
  intro L d hL hd
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  refine ⟨∅,?_⟩
  intro A
  obtain ⟨t,ht,hA⟩ := (Set.infinite_coe_iff.mp (h F.fs F.bun F.admissible)).exists_gt A
  refine ⟨t,hA.le,fun u => {u},?_,fun f hf => Or.inl ⟨ht f hf,rfl⟩⟩
  intro i _ j _ hne
  exact Finset.disjoint_singleton.mpr (by simpa using hne)

theorem large_endpoints (supply : BoxedSupply) (L d : ℕ) (hL : 19≤L) (hd : 0<d) :
    ∃ n : ℕ, L≤n ∧ d∣n+1 ∧ ∀ p : ℕ, p.Prime → L<p →
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  classical
  let F := Erdos396.CertificateAssembly.pencil L d hL hd
  obtain ⟨boxes,hs⟩ := supply L d hL hd
  have hevent := boxes.eventually_all.mpr (fun J _ => Box.eventually_mark F.positiveDegree J)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hevent
  obtain ⟨t,ht,part,disj,hfactor⟩ := hs (max A F.T)
  have hbox := hA t ((le_max_left A F.T).trans ht)
  obtain ⟨hn,halign,hcover,hfixed,hwhole⟩ := F.data t ((le_max_right A F.T).trans ht)
  refine ⟨_,hn,halign,marked_endpoint hn F.positiveK hcover hfixed part disj ?_ ?_⟩
  · intro u hu
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
    rcases hfactor f hf with ⟨_,he⟩|h
    · simp [he]
    · exact h.1
  · intro u hu p hp
    obtain ⟨f,hf,heval⟩ := Finset.mem_image.mp hu
    rcases hfactor f hf with ⟨hprime,he⟩|h
    · rw [heval] at hprime he
      have heq : p=u := by simpa [he] using hp
      subst p
      obtain ⟨hsize,hc⟩ := hwhole u hu
      exact ⟨hprime,hsize,2,by decide,hc⟩
    · rw [heval] at h
      obtain ⟨hprime,hsize,J,hJ,hp1,hp2⟩ := h.2.2 p hp
      exact ⟨hprime,hsize,F.E.natDegree,F.positiveDegree,hbox J hJ p hp1 hp2⟩

/-- Every width admits arbitrarily large true endpoints in -1 mod q. -/
theorem aligned_descending (supply : BoxedSupply) (L q A : ℕ) (hq : 0<q) :
    ∃ n : ℕ, A≤n ∧ L≤n ∧ q∣n+1 ∧ n.descFactorial L ∣ n.centralBinom := by
  let W := max 19 (max L A)
  have hw : 19≤W := le_max_left _ _
  have hl : L≤W := (le_max_left L A).trans (le_max_right _ _)
  have ha : A≤W := (le_max_right L A).trans (le_max_right _ _)
  obtain ⟨n,hn,halign,hlarge⟩ := large_endpoints supply W _ hw
    (Nat.mul_pos hq (pow_pos (Nat.factorial_pos W) W))
  have hq' : q∣n+1 := (dvd_mul_right q _).trans halign
  have hf : W.factorial^W ∣ n+1 := (dvd_mul_left _ q).trans halign
  have hdiv : n.descFactorial W ∣ n.centralBinom := by
    apply (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hn).ne'
      (Nat.centralBinom_ne_zero _)).mp
    intro p hp
    by_cases hsmall : p≤W
    · have hpow := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hsmall) W).trans hf
      have hsize : W<p^W := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
      rw [Erdos727.Aligned.descending_valuation hp hpow hsize]
      exact ((Nat.factorization_factorial_le_div_pred hp W).trans (Nat.div_le_self _ _)).trans
        ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
          (hpow.trans (Nat.succ_dvd_centralBinom n)))
    · exact hlarge p hp (by omega)
  exact ⟨n,ha.trans hn,hl.trans hn,hq',
    (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hl)).trans hdiv⟩

theorem both_originals (supply : BoxedSupply) :
    (type_of% @Erdos396.erdos_396) ∧ (type_of% @Erdos727.erdos_727) := by
  have original : type_of% @Erdos727.erdos_727 := by
    apply Erdos727.Aligned.aligned_implies_727
    intro k
    let w := k+1
    obtain ⟨n,_,hn,hd,hdesc⟩ := aligned_descending supply w (w.factorial^w) 0
      (pow_pos (Nat.factorial_pos w) w)
    refine ⟨n,hn,?_,?_⟩
    · intro p hp hpk
      exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) w).trans hd
    · intro p _ _ i hi
      have hii : i<w := by dsimp [w]; omega
      have hw : n-i∣n.descFactorial w := by
        rw [Nat.descFactorial_eq_prod_range]
        exact Finset.dvd_prod_of_mem (fun j => n-j) (Finset.mem_range.mpr hii)
      exact (Nat.factorization_le_iff_dvd (by omega : n-i≠0)
        (Nat.centralBinom_ne_zero _)).mpr (hw.trans hdesc) p
  exact ⟨Erdos727.Aligned.erdos727_implies_396 original,original⟩

#print axioms boxed_of_schinzel
#print axioms large_endpoints
#print axioms aligned_descending
#print axioms both_originals
end Erdos396.BalancedRows
