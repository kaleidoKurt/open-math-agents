import Mathlib

/-! Norm closures and finite local precision. The completion-integer topology facts below come from the EllipticCurves material assembled in @ysanatomic’s published Coates–Wiles balanced-integrality leaf. The short class-field alternative is by @strantalis, PR #30019. -/

/-
Portions adapted from EllipticCurves and the LSG Weierstrass library. LSG copyright (c) 2026. All rights reserved. Both libraries are licensed under the Apache License, Version 2.0, reproduced below.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- EllipticCurves.Mathlib.AdicCompletionExtension -/
section
section
open Polynomial IsDedekindDomain WithZero
namespace IsDedekindDomain.HeightOneSpectrum
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
 
theorem valued_irreducible_adicCompletionIntegers {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  rwa [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)] at huni

theorem span_singleton_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) x) =
      exp (-(e : ℤ))) :
    Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hx
    exact absurd hx.symm exp_ne_zero
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  have hval : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (↑u * π ^ n)) = exp (-(n : ℤ)) := by
    rw [map_mul, map_mul, hu2, one_mul, map_pow, map_pow,
      v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [hval, exp_inj, neg_inj, Int.natCast_inj] at hx
  subst hx
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_unit_mul_left _ _ u.isUnit),
    ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) (π ^ n)) =
      exp (-(n : ℤ)) := by
    rw [map_pow, map_pow, v.valued_irreducible_adicCompletionIntegers hπ, ← exp_nsmul]
    simp
  rw [← span_singleton_eq_maximalIdeal_pow v hπn, Ideal.mem_span_singleton]
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  exact ⟨fun h ↦ (hint.le_of_dvd h).trans hπn.le, fun h ↦ hint.dvd_of_le (h.trans_eq hπn.symm)⟩
instance isTopologicalRing_adicCompletionIntegers :
    IsTopologicalRing (v.adicCompletionIntegers K) :=
  inferInstanceAs (IsTopologicalRing
    (Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring)

theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  rw [isAdic_iff]
  constructor
  · 
    intro n
    obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (exp (-(n : ℤ)))
    have hr0 : Valued.v.restrict z ≠ 0 := by
      intro h
      have h0 : Valued.v z = 0 := by rw [← Valuation.embedding_restrict, h, map_zero]
      rw [hz] at h0
      exact exp_ne_zero h0
    have : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
          Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
        (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
          {y | Valued.v.restrict y ≤ Valued.v.restrict z} := by
      ext x
      rw [Set.mem_preimage, Set.mem_ofPred, Valuation.restrict_le_iff_le_embedding,
        Valuation.embedding_restrict, hz]
      exact v.mem_maximalIdeal_pow_iff (K := K)
    rw [this]
    exact (Valued.isOpen_closedBall _ hr0).preimage continuous_subtype_val
  · 
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
    rw [ZeroMemClass.coe_zero] at ht
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp ht
    obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      obtain ⟨a, ha⟩ :=
        WithZero.ne_zero_iff_exists.mp (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
      refine ⟨Multiplicative.toAdd a - 1, ?_⟩
      rw [← ha, show (a : ℤᵐ⁰) = exp (Multiplicative.toAdd a) from rfl]
      exact exp_lt_exp.mpr (by lia)
    refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
    refine Set.mem_preimage.mpr (hγ ?_)
    have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
    refine Set.mem_ofPred.mpr ((Valuation.restrict_lt_iff_lt_embedding (v := Valued.v)).mpr
      (h1.trans_lt ?_))
    calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
      _ < _ := hm
instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe
instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup
end IsDedekindDomain.HeightOneSpectrum
end
end


/-! Local residue tests for the closure of norms in the class-field alternative
of the even Tunnell tree, reduction #30019 by @strantalis. -/

namespace BSDLocalNormResidue
open Set NumberField IsDedekindDomain IsLocalRing Polynomial

theorem dense_units_of_dense_field {D V : Type*} [Field D] [Field V]
    [TopologicalSpace V] [T1Space V] [ContinuousInv₀ V] (f : D →+* V)
    (hf : DenseRange f) : DenseRange (Units.map f.toMonoidHom) := by
  intro x
  rw [mem_closure_iff]
  intro S hS hx
  obtain ⟨a,u,hu,he⟩ := hf.exists_mem_open (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap S hS)
    ⟨x.val,x,hx,rfl⟩
  have ha : a≠0 := by
    rintro rfl
    exact u.ne_zero (he.trans (map_zero f))
  refine ⟨u,hu,Units.mk0 a ha,Units.ext he.symm⟩

theorem local_powers_are_limits_of_norms (D N V : Type*) [Field D] [Field N] [Field V]
    [Algebra D N] [FiniteDimensional D N]
    [TopologicalSpace V] [T1Space V] [IsTopologicalRing V] [ContinuousInv₀ V]
    (f : D →+* V) (hf : DenseRange f) (u : Vˣ) :
    u ^ Module.finrank D N ∈ closure (Set.range ((Units.map f.toMonoidHom).comp
      (Units.map (Algebra.norm D (S:=N))))) := by
  let g := (Units.map f.toMonoidHom).comp (Units.map (Algebra.norm D (S:=N)))
  have h : Set.range (Units.map f.toMonoidHom) ⊆
      (fun x : Vˣ => x ^ Module.finrank D N) ⁻¹' closure (Set.range g) := by
    rintro _ ⟨a,rfl⟩
    apply subset_closure
    refine ⟨Units.map (algebraMap D N).toMonoidHom a,Units.ext ?_⟩
    change f ((Algebra.norm D) ((algebraMap D N) a.val))=(f a.val)^_
    rw [Algebra.norm_algebraMap,map_pow]
  exact closure_minimal h (isClosed_closure.preimage (continuous_id.pow _))
    (dense_units_of_dense_field f hf u)

theorem hensel_unit_power {R : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] {m : ℕ} (hm : 0 < m) (ht : (m : ResidueField R) ≠ 0)
    (u : Rˣ) (b : (ResidueField R)ˣ)
    (hb : b^m = Units.map (residue R).toMonoidHom u) : ∃ y : Rˣ, y^m=u := by
  obtain ⟨a,ha⟩ := residue_surjective (R:=R) b.val
  let F : R[X] := X^m-C u.val
  have hF : F.Monic := monic_X_pow_sub_C _ hm.ne'
  have hval : F.eval a ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (residue R) (F.eval a)=0
    simpa [F,ha] using sub_eq_zero.mpr (congrArg Units.val hb)
  have hder : IsUnit ((Ideal.Quotient.mk (maximalIdeal R)) (F.derivative.eval a)) := by
    change IsUnit ((residue R) (F.derivative.eval a))
    have derivative_eval : F.derivative.eval a = (m:R)*a^(m-1) := by simp [F, derivative_X_pow]
    rw [derivative_eval,map_mul,map_natCast,map_pow,ha]
    exact (mul_ne_zero ht (pow_ne_zero (m-1) b.ne_zero)).isUnit
  obtain ⟨y,hy,hy'⟩ := HenselianRing.is_henselian F hF a hval hder
  have hr : residue R (y-a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy'
  rw [map_sub,sub_eq_zero] at hr
  have hu : IsUnit y := (residue_ne_zero_iff_isUnit y).mp (by rw [hr,ha];exact b.ne_zero)
  refine ⟨hu.unit, Units.ext ?_⟩
  simpa [F,Polynomial.IsRoot,sub_eq_zero] using hy

open NumberField IsDedekindDomain IsLocalRing
/-- A residue-class norm test, with any global norm representative in the same unit residue class. -/
theorem residue_norm_test {R D N V : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Field D] [Field N] [Field V]
    [TopologicalSpace V] [T1Space V] [IsTopologicalRing V] [ContinuousInv₀ V]
    [Algebra D N] [FiniteDimensional D N] (f : D →+* V) (hf : DenseRange f)
    (i : R →+* V) (ht : (Module.finrank D N : ResidueField R) ≠ 0)
    (u w : Rˣ) (h : Units.map (residue R).toMonoidHom u =
      Units.map (residue R).toMonoidHom w) :
    let G := (Units.map f.toMonoidHom).comp (Units.map (Algebra.norm D (S:=N)))
    Units.map i.toMonoidHom u ∈ closure (Set.range G) ↔
      Units.map i.toMonoidHom w ∈ closure (Set.range G) := by
  let G := (Units.map f.toMonoidHom).comp (Units.map (Algebra.norm D (S:=N)))
  let H := G.range.topologicalClosure
  have hroot : (1 : (ResidueField R)ˣ)^(Module.finrank D N) =
      Units.map (residue R).toMonoidHom (u/w) := by rw [one_pow,_root_.map_div,h,div_self']
  obtain ⟨y,hy⟩ := hensel_unit_power (Module.finrank_pos (R:=D) (M:=N)) ht (u/w) 1 hroot
  have hmem : Units.map i.toMonoidHom u / Units.map i.toMonoidHom w ∈ H := by
    rw [← _root_.map_div,← hy,map_pow]
    exact local_powers_are_limits_of_norms D N V f hf _
  change Units.map i.toMonoidHom u ∈ H ↔ Units.map i.toMonoidHom w ∈ H
  constructor
  · intro hu
    simpa using H.div_mem hu hmem
  · intro hw
    simpa using H.mul_mem hmem hw

/-- If powering permutes the residue units, every local unit is a limit of global norms. -/
theorem all_units_of_residue_coprime {R D N V : Type*} [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] [Field D] [Field N] [Field V]
    [TopologicalSpace V] [T1Space V] [IsTopologicalRing V] [ContinuousInv₀ V]
    [Algebra D N] [FiniteDimensional D N] (f : D →+* V) (hf : DenseRange f)
    (i : R →+* V) (ht : (Module.finrank D N : ResidueField R) ≠ 0)
    (hc : (Nat.card (ResidueField R)ˣ).Coprime (Module.finrank D N)) (u : Rˣ) :
    Units.map i.toMonoidHom u ∈ closure (Set.range ((Units.map f.toMonoidHom).comp
      (Units.map (Algebra.norm D (S:=N))))) := by
  obtain ⟨b,hb⟩ := (Nat.Coprime.pow_left_bijective hc).surjective (Units.map (residue R).toMonoidHom u)
  obtain ⟨y,hy⟩ := hensel_unit_power (Module.finrank_pos (R:=D) (M:=N)) ht u b hb
  rw [←hy,map_pow]
  exact local_powers_are_limits_of_norms D N V f hf _

end BSDLocalNormResidue



/-!
# A finite-congruence criterion for local norm closures, including wild degrees

The Newton-lifting auxiliary proof below is the proof of Mathlib's
`IsAdicComplete.henselianRing` with its unused monicity hypothesis removed.
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/

namespace BSDWildNormCongruence
open Set NumberField IsDedekindDomain IsLocalRing Polynomial Function List
open scoped Ring

theorem hensel_complete {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a, f.IsRoot a ∧ a-a₀∈I := by
  classical
    let f' := derivative f
    -- we define a sequence `c n` by starting at `a₀` and then continually
    -- applying the function sending `b` to `b - f(b)/f'(b)` (Newton's method).
    -- Note that `f'.eval b` is a unit, because `b` has the same residue as `a₀` modulo `I`.
    let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
    have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
      intro n
      simp only [c]
    -- we now spend some time determining properties of the sequence `c : ℕ → R`
    -- `hc_mod`: for every `n`, we have `c n ≡ a₀ [SMOD I]`
    -- `hf'c`  : for every `n`, `f'.eval (c n)` is a unit
    -- `hfcI`  : for every `n`, `f.eval (c n)` is contained in `I ^ (n+1)`
    have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => ?_
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₁ ⊢
      exact (ih.eval f).trans h₁
    have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
      intro n
      have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
      apply IsUnit.of_map (Ideal.Quotient.mk I)
      convert! h₂ using 1
      exact SModEq.def.mp ((hc_mod n).eval _)
    have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
      intro n
      induction n with
      | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
      | succ n ih => ?_
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
        add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      · intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      · refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
    -- we are now in the position to show that `c : ℕ → R` is a Cauchy sequence
    have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
      intro m n hmn
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => rw [add_zero]
      | succ k ih => ?_
      rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      rw [add_assoc]
      exact le_self_add
    -- hence the sequence converges to some limit point `a`, which is the `a` we are looking for
    obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
    refine ⟨a, ?_, ?_⟩
    · show f.IsRoot a
      suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
      intro n
      specialize ha n
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
      refine (ha.symm.eval f).trans ?_
      rw [SModEq.zero]
      exact Ideal.pow_le_pow_right le_self_add (hfcI _)
    · show a - a₀ ∈ I
      specialize ha (0 + 1)
      rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
      rw [← SModEq.sub_mem, ← add_zero a₀]
      refine ha.symm.trans (SModEq.rfl.add ?_)
      rw [SModEq.zero, Ideal.neg_mem_iff]
      exact Ideal.mul_mem_right _ _ h₁

/-- In every adically complete ring, `1 + m²t` has an m-th root
whenever t lies in the ideal of completion. -/
theorem principal_power {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]
    (m : ℕ) (t : R) (ht : t∈I) :
    ∃ b : R, b^m = 1+(m:R)^2*t := by
  obtain ⟨C₂,hC₂⟩ := exists_mul_sq_add_linear_part_eq_eval_add
    (X^m : (R[X])[X]) 1 (X : R[X])
  have hpoly : C₂*X^2+(m:R[X])*X+1 = (1+X)^m := by
    simpa [derivative_X_pow] using hC₂
  let F : R[X] := X + X^2*C₂.comp (C (m:R)*X) - C t
  have h₀ : F.eval 0 ∈ I := by simpa [F] using I.neg_mem ht
  have h₁ : F.derivative.eval 0 = 1 := by simp [F,derivative_mul,derivative_X_pow]
  obtain ⟨y,hy,_⟩ := hensel_complete I F 0 h₀ (by rw [h₁,map_one];exact isUnit_one)
  have hy' : y+y^2*C₂.eval ((m:R)*y)=t := by
    simpa [F,Polynomial.IsRoot,sub_eq_zero,eval_comp] using hy
  use 1+(m:R)*y
  have h := congrArg (fun p : R[X] => p.eval ((m:R)*y)) hpoly
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_natCast] at h
  rw [← h,←hy']
  ring

section
variable {Γ₀ D N V : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  [Field D] [Field N] [Algebra D N] [FiniteDimensional D N]
  [Field V] [Valued V Γ₀] [CharZero V]
/-- One global field norm at the indicated precision decides membership in its local closure.
This applies at primes dividing the extension degree. -/
theorem finite_congruence_iff (f : D →+* V) (hf : DenseRange f) (u : Vˣ)
    [IsAdicComplete (maximalIdeal (Valued.v (R:=V)).valuationSubring)
      (Valued.v (R:=V)).valuationSubring] :
    let G := (Units.map f.toMonoidHom).comp (Units.map (Algebra.norm D (S:=N)))
    let m := Module.finrank D N
    u ∈ closure (Set.range G) ↔ ∃ a : Nˣ, Valued.v
      ((u.val / (G a).val - 1) / (m:V)^2) < 1 := by
  let G := (Units.map f.toMonoidHom).comp (Units.map (Algebra.norm D (S:=N)))
  let m := Module.finrank D N
  let v := Valued.v (R:=V)
  let O := v.valuationSubring
  let δ (z : Vˣ) := (u.val/z.val-1)/(m:V)^2
  change u ∈ closure (Set.range G) ↔ ∃ a : Nˣ, v (δ (G a)) < 1
  have hm : 0 < m := Module.finrank_pos
  have hmV : (m:V)≠0 := by exact_mod_cast hm.ne'
  constructor
  · intro h
    have cont : Continuous δ := by
      dsimp [δ]
      exact ((continuous_const.div₀ Units.continuous_val (fun z => z.ne_zero)).sub continuous_const).div_const _
    have hopen : IsOpen (δ ⁻¹' {x | v.restrict x < 1}) :=
      (Valued.isOpen_ball V 1).preimage cont
    have hu : u ∈ δ ⁻¹' {x | v.restrict x < 1} := by simp [δ,u.ne_zero]
    obtain ⟨z,hz,a,rfl⟩ := mem_closure_iff.mp h _ hopen hu
    exact ⟨a,v.restrict_lt_one_iff.mp hz⟩
  · rintro ⟨a,ha⟩
    let t : O := ⟨δ (G a),ha.le⟩
    have ht : t ∈ maximalIdeal O := v.mem_maximalIdeal_iff.mpr ha
    obtain ⟨b,hb⟩ := principal_power (maximalIdeal O) m t ht
    have hr : (b.val)^m = u.val/(G a).val := by
      have e := congrArg (fun x : O => (x:V)) hb
      change b.val^m = 1+(m:V)^2*δ (G a) at e
      rw [e]
      dsimp [δ]
      field_simp
      <;> ring
    have hb₀ : (b:V) ≠ 0 := by
      intro hz
      rw [hz,zero_pow hm.ne'] at hr
      exact (div_ne_zero u.ne_zero (G a).ne_zero) hr.symm
    let y := Units.mk0 (b:V) hb₀
    have hprod : y^m * G a = u := Units.ext (by
      change (b:V)^m*(G a).val=u.val
      rw [hr,div_mul_cancel₀ _ (G a).ne_zero])
    have hgroup : y^m ∈ G.range.topologicalClosure :=
      BSDLocalNormResidue.local_powers_are_limits_of_norms D N V f hf y
    rw [← hprod]
    exact G.range.topologicalClosure.mul_mem hgroup (subset_closure ⟨a,rfl⟩)
end

end BSDWildNormCongruence


/-! Finite valuation tests for the units in the global norm closure at an arbitrary
finite place of a number field. This specializes the class-field alternative
in @strantalis's reduction #30019 of the even Tunnell tree. -/
namespace BSDNormClosureAtPlace
open Set NumberField IsDedekindDomain IsLocalRing
open scoped NumberField
variable (D N : Type*) [Field D] [NumberField D] [Field N] [NumberField N]
  [Algebra D N] [FiniteDimensional D N] (v : HeightOneSpectrum (𝓞 D))

theorem exists_norm_congruence (u : (v.adicCompletion D)ˣ) :
    let G := (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom).comp
      (Units.map (Algebra.norm D (S:=N)))
    let m := Module.finrank D N
    u ∈ closure (Set.range G) ↔ ∃ a : Nˣ, Valued.v
      ((u.val/(G a).val-1)/(m:v.adicCompletion D)^2) < 1 := by
  let O := v.adicCompletionIntegers D
  letI : IsAdicComplete (maximalIdeal O) O :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K:=D)).isAdicComplete_iff.mpr
      ⟨inferInstance,inferInstance⟩
  letI : IsAdicComplete (maximalIdeal (Valued.v (R:=v.adicCompletion D)).valuationSubring)
      (Valued.v (R:=v.adicCompletion D)).valuationSubring :=
    (inferInstance : IsAdicComplete (maximalIdeal O) O)
  letI : CharZero (v.adicCompletion D) := charZero_of_injective_ringHom (algebraMap D (v.adicCompletion D)).injective
  exact BSDWildNormCongruence.finite_congruence_iff (algebraMap D _)
    (v.denseRange_algebraMap D) u

theorem all_integer_units (ht : (Module.finrank D N :
      ResidueField (v.adicCompletionIntegers D))≠0)
    (hc : (Nat.card (ResidueField (v.adicCompletionIntegers D))ˣ).Coprime (Module.finrank D N))
    (u : (𝓞 D)ˣ) :
    (Units.map ((algebraMap D (v.adicCompletion D)).comp (algebraMap (𝓞 D) D)).toMonoidHom u)
      ∈ closure (Set.range ((Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom).comp
        (Units.map (Algebra.norm D (S:=N))))) := by
  let O := v.adicCompletionIntegers D
  letI : IsAdicComplete (maximalIdeal O) O :=
    (v.isAdic_maximalIdeal_adicCompletionIntegers (K:=D)).isAdicComplete_iff.mpr
      ⟨inferInstance,inferInstance⟩
  exact BSDLocalNormResidue.all_units_of_residue_coprime
    (algebraMap D (v.adicCompletion D)) (v.denseRange_algebraMap D)
    (algebraMap O (v.adicCompletion D)) ht hc (Units.map (algebraMap (𝓞 D) O).toMonoidHom u)
/-- At a place with residue field of order two, every global integral unit is
a limit of norms from every extension of odd degree. -/
theorem units_at_binary_place (h₂ : Nat.card (ResidueField (v.adicCompletionIntegers D)) = 2)
    (ho : Odd (Module.finrank D N)) (u : (𝓞 D)ˣ) :
    (Units.map ((algebraMap D (v.adicCompletion D)).comp (algebraMap (𝓞 D) D)).toMonoidHom u)
      ∈ closure (Set.range ((Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom).comp
        (Units.map (Algebra.norm D (S:=N))))) := by
  let k := ResidueField (v.adicCompletionIntegers D)
  have hcard : Nat.card k = 2 := h₂
  letI : Finite k := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  letI : Fintype k := Fintype.ofFinite k
  have hchar : ringChar k = 2 := FiniteField.even_card_iff_char_two.mpr
    (by rw [←Nat.card_eq_fintype_card,hcard])
  apply all_integer_units D N v _ _ u
  · change (Module.finrank D N : k) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff k (ringChar k),hchar]
    obtain ⟨k,hk⟩ := ho
    omega
  · rw [Nat.card_units,h₂]
    simp

/-- Both conclusions in the short class-field reduction for binary residue and odd degree. -/
theorem both_unit_conditions (h₂ : Nat.card (ResidueField (v.adicCompletionIntegers D)) = 2)
    (ho : Odd (Module.finrank D N)) :
    let loc := Units.map ((algebraMap D (v.adicCompletion D)).comp (algebraMap (𝓞 D) D)).toMonoidHom
    let norms := (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom).comp
      (Units.map (Algebra.norm D (S:=N)))
    (∃ g : NumberField.Units.torsion D, (∀ z, z∈Subgroup.zpowers g) ∧
      loc g.val ∈ closure (Set.range norms)) ∧
    (∀ i : Fin (NumberField.Units.rank D),
      loc (NumberField.Units.fundSystem D i) ∈ closure (Set.range norms)) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=NumberField.Units.torsion D)
  exact ⟨⟨g,hg,units_at_binary_place D N v h₂ ho g.val⟩,
    fun i => units_at_binary_place D N v h₂ ho _⟩

end BSDNormClosureAtPlace

