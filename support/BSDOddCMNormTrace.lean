import Mathlib

/-! Odd squarefree quadratic twists of the Gaussian Coates–Wiles weight.
The original Gaussian residue definitions, their permutation and weight law
below come from @ysanatomic's merged even Tunnell proof #8960,
https://github.com/lefttosolve2/open-math-agents/pull/8960,
from the proof of
CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.
The sign-reversing multiplier for all odd squarefree n>1 is proved below.
-/
namespace BSDOddCMSource
namespace TunnellGaussian
open GaussianInt
def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1
lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega
lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]
lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring
end TunnellGaussian
namespace TunnellCMLSeries
open TunnellGaussian
noncomputable def twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0
lemma twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)
abbrev Residues (n : ℕ) := ZMod (4*n) × ZMod (4*n)
def residue (n : ℕ) (z : GaussianInt) : Residues n := (z.re, z.im)
def liftResidue {n : ℕ} (r : Residues n) : GaussianInt := ⟨r.1.val,r.2.val⟩
lemma residue_lift {n : ℕ} (hn : 0<n) (r : Residues n) : residue n (liftResidue r) = r := by
  letI : NeZero (4*n) := ⟨by omega⟩
  simp [liftResidue,residue]
noncomputable def charWeight (n : ℕ) (z : GaussianInt) : ℤ := by
  classical exact if Primary z then twistSign n z.norm.natAbs else 0
lemma twistSign_mod (n m : ℕ) : twistSign n (m % (4*n)) = twistSign n m := by
  have he : Even (4*n) := Even.mul_right (by decide) _
  have h : Odd (m % (4*n)) ↔ Odd m := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ he.two_dvd]
  by_cases hm : Odd m
  · simpa [twistSign, h, hm] using (jacobiSym.mod_right' n hm).symm
  · simp [twistSign, h, hm]
theorem charWeight_residue (n : ℕ) {z w : GaussianInt} (h : residue n z = residue n w) :
    charWeight n z = charWeight n w := by
  have ha := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h)
  have hb := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h)
  change z.re ≡ w.re [ZMOD ↑(4*n)] at ha
  change z.im ≡ w.im [ZMOD ↑(4*n)] at hb
  have h2 : (2:ℤ) ∣ (↑(4*n) : ℤ) := by exact_mod_cast (dvd_mul_of_dvd_left (by decide : 2∣4) n)
  have h4 : (4:ℤ) ∣ (↑(4*n) : ℤ) := by exact_mod_cast dvd_mul_right 4 n
  have hpr : Primary z ↔ Primary w := by
    rw [primary_iff,primary_iff,(hb.of_dvd h2).eq,((ha.add hb).of_dvd h4).eq]
  have hnorm : (z.norm.natAbs : ℕ) ≡ w.norm.natAbs [MOD 4*n] := by
    apply Int.natCast_modEq_iff.mp
    rw [GaussianInt.natCast_natAbs_norm,GaussianInt.natCast_natAbs_norm,norm_sq,norm_sq]
    exact (ha.pow 2).add (hb.pow 2)
  classical
  simp only [charWeight,hpr]
  have he := (twistSign_mod n z.norm.natAbs).symm.trans ((congrArg (twistSign n) hnorm).trans (twistSign_mod n w.norm.natAbs))
  rw [he]
end TunnellCMLSeries
namespace TunnellCMTraceDistribution
open TunnellGaussian TunnellCMLSeries
noncomputable section
noncomputable def weight (n : ℕ) (r : Residues n) := charWeight n (liftResidue r)
theorem inverse_scalar {f : ℕ} (q : GaussianInt) (h : q.norm.natAbs.Coprime f) :
    ∃ b : GaussianInt, ∃ k : ℤ, (q : ℂ) * (b : ℂ) = 1 + (k : ℂ) * (f : ℂ) := by
  let p := q.norm.natAbs
  let A := Nat.gcdA p f
  let B := Nat.gcdB p f
  have he : (1 : ℤ) = (p : ℤ) * A + (f : ℤ) * B := by
    simpa only [A,B,p,h.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab p f
  have qq : q * star q = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj,GaussianInt.natCast_natAbs_norm]
  refine ⟨(A : GaussianInt) * star q,-B,?_⟩
  have e : (q : ℂ) * ((star q : GaussianInt) : ℂ) = (p : ℂ) := by
    simpa using congrArg (fun x : GaussianInt => (x : ℂ)) qq
  have eb : (q : ℂ) * (((A : GaussianInt) * star q : GaussianInt) : ℂ) = (p : ℂ) * (A : ℂ) := by
    rw [GaussianInt.toComplex_mul,mul_left_comm, e]
    simp [mul_comm]
  rw [eb, Int.cast_neg]
  have hh := congrArg (fun x : ℤ => (x : ℂ)) he
  push_cast at hh
  linear_combination -hh
variable (n : ℕ) (hn : 0 < n)
def forward (c : GaussianInt) (r : Residues n) : Residues n :=
  (c.re*r.1-c.im*r.2,c.im*r.1+c.re*r.2)
lemma forward_residue (c z : GaussianInt) : forward n c (residue n z) = residue n (c*z) := by
  ext <;> simp [forward,residue] <;> ring
lemma forward_mul (b c : GaussianInt) (r : Residues n) :
    forward n b (forward n c r) = forward n (b*c) r := by
  ext <;> simp [forward] <;> ring
lemma forward_inv (q b : GaussianInt) (k : ℤ)
    (hb : (q : ℂ)*(b : ℂ)=1+(k : ℂ)*((4*n : ℕ) : ℂ)) (r : Residues n) :
    forward n (q*b) r = r := by
  have he : q*b = 1+(k : GaussianInt)*((4*n : ℕ) : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    simpa only [map_mul,map_add,map_natCast,map_intCast,map_one] using hb
  rw [he]
  have e : (4 : ZMod (4*n)) * n = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (4*n)
  ext <;> simp [forward,e]
def perm (q : GaussianInt) (h : q.norm.natAbs.Coprime (4*n)) : Equiv.Perm (Residues n) := by
  let b := (inverse_scalar q h).choose
  let k := (inverse_scalar q h).choose_spec.choose
  have hk := (inverse_scalar q h).choose_spec.choose_spec
  exact ⟨forward n q,forward n b,
    fun r => by rw [forward_mul,mul_comm b q]; exact forward_inv n q b k hk r,
    fun r => by rw [forward_mul]; exact forward_inv n q b k hk r⟩
lemma perm_apply (q : GaussianInt) (h : q.norm.natAbs.Coprime (4*n)) (r : Residues n) :
    perm n q h r = forward n q r := rfl
include hn in
lemma weight_forward (q : GaussianInt) (hq : Primary q) (r : Residues n) :
    weight n (forward n q r) = twistSign n q.norm.natAbs * weight n r := by
  unfold weight
  rw [charWeight_residue n (z := liftResidue (forward n q r)) (w := q*liftResidue r)
    (by rw [residue_lift hn,← forward_residue,residue_lift hn])]
  classical
  simp only [charWeight,primary_mul_iff hq,Zsqrtd.norm_mul,Int.natAbs_mul,twistSign_mul]
  split_ifs <;> ring
end
end TunnellCMTraceDistribution
end BSDOddCMSource

namespace BSDOddCMWeights
open BSDOddCMSource.TunnellGaussian BSDOddCMSource.TunnellCMLSeries
open BSDOddCMSource.TunnellCMTraceDistribution

/-- A primary Gaussian unit modulo 4n whose quadratic twist sign is −1. -/
theorem exists_reversing (n:ℕ) (hs:Squarefree n) (ho:Odd n) (hn:1<n) :
    ∃ z:GaussianInt, Primary z ∧ z.norm.natAbs.Coprime (4*n) ∧ twistSign n z.norm.natAbs = -1 := by
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  letI : Fact p.Prime := ⟨hp⟩
  have hk : k≠0 := by rintro rfl; simp at hn
  have hp2 : p≠2 := ho.ne_two_of_dvd_nat (dvd_mul_right p k)
  have hp4 : p.Coprime 4 := (hp.odd_of_ne_two hp2).coprime_two_right.pow_right 2
  have hcop := hp4.mul_right (Nat.coprime_of_squarefree_mul hs)
  obtain ⟨r,hr⟩ := quadraticChar_exists_neg_one (F:=ZMod p) ((ZMod.ringChar_zmod_n p).trans_ne hp2)
  obtain ⟨a,b,hab⟩ := ZMod.sq_add_sq p r
  obtain ⟨A,hAp,hAk⟩ := Nat.chineseRemainder hcop a.val 1
  obtain ⟨B,hBp,hBk⟩ := Nat.chineseRemainder hcop b.val 0
  let N:=A^2+B^2
  have hA : (A:ZMod p)=a := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hAp
  have hB : (B:ZMod p)=b := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hBp
  have hNp : (N:ZMod p)=r := by simpa [N,hA,hB] using hab
  have hN : N≡1 [MOD 4*k] := by simpa [N] using (hAk.pow 2).add (hBk.pow 2)
  have h4 : N%4=1 := hN.of_dvd (dvd_mul_right 4 k)
  have hnodd : Odd N := Nat.odd_iff.mpr (by omega)
  have hjp : jacobiSym N p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]; simpa only [Int.cast_natCast,hNp] using hr
  have hjk : jacobiSym N k=1 := by
    have hmod := Int.natCast_modEq_iff.mpr (hN.of_dvd (dvd_mul_left k 4))
    exact (jacobiSym.mod_left' hmod.eq).trans (jacobiSym.one_left k)
  have hJn : jacobiSym N (p*k) = -1 := by rw [jacobiSym.mul_right' _ hp.ne_zero hk,hjp,hjk,mul_one]
  have hc : N.Coprime (p*k) := by
    by_contra hh
    have hn' : (N:ℤ).gcd ((p*k:ℕ):ℤ)≠1 := by rw [Int.gcd_natCast_natCast]; exact hh
    have he : jacobiSym N (p*k)=0 := jacobiSym.eq_zero_iff.mpr ⟨Nat.mul_ne_zero hp.ne_zero hk,hn'⟩
    omega
  let z:GaussianInt:=⟨A,B⟩
  have hz : z.norm.natAbs=N := by
    apply Int.natCast_inj.mp
    rw [GaussianInt.natCast_natAbs_norm,norm_sq]; dsimp [z,N]
  refine ⟨z,?_,?_,?_⟩
  · apply (primary_iff z).mpr
    have eA : A%4=1 := hAk.of_dvd (dvd_mul_right 4 k)
    have eB : B%4=0 := hBk.of_dvd (dvd_mul_right 4 k)
    change (B:ℤ)%2=0 ∧ ((A:ℤ)+(B:ℤ))%4=1
    omega
  · rw [hz]
    exact (hnodd.coprime_two_right.pow_right 2).mul_right hc
  · rw [hz,twistSign,if_pos hnodd,jacobiSym.quadratic_reciprocity_one_mod_four' ho h4,hJn]

/-- Every rational prime can be avoided by some prime dividing 4n,
since 4n contains both 2 and an odd prime divisor of n. -/
theorem exists_divisor (n l:ℕ) (ho:Odd n) (hn:1<n) :
    ∃ q:ℕ, q.Prime ∧ q∣4*n ∧ q≠l := by
  by_cases h : 2=l
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
    exact ⟨p,hp,dvd_mul_of_dvd_right hd 4,h ▸ ho.ne_two_of_dvd_nat hd⟩
  · exact ⟨2,Nat.prime_two,dvd_mul_of_dvd_left (by decide : 2∣4) n,h⟩

/-- Cancellation of the complete primary Gaussian residue weights for every
nontrivial odd squarefree parameter. -/
theorem weight_sum_zero (n:ℕ) (hs:Squarefree n) (ho:Odd n) (hn:1<n) :
    letI : NeZero (4*n) := ⟨by omega⟩
    ∑ r:Residues n,charWeight n (liftResidue r) = 0 := by
  letI : NeZero (4*n) := ⟨by omega⟩
  obtain ⟨z,hz,hc,hneg⟩ := exists_reversing n hs ho hn
  let P:=perm n z hc
  let w (r:Residues n) := charWeight n (liftResidue r)
  have he (r:Residues n) : w (P r) = -w r := by
    have h:=weight_forward n (by omega) z hz r
    rw [hneg,neg_one_mul] at h
    exact h
  have h:=Equiv.sum_comp P w
  simp only [he,Finset.sum_neg_distrib] at h
  change (∑ r:Residues n,w r)=0
  omega

/-- The trivial twist is the unique odd squarefree exception to cancellation.
Its two primary classes modulo four are 1 and 3+2i. -/
theorem weight_sum_one :
    ∑ r:Residues 1,charWeight 1 (liftResidue r)=2 := by
  let w (r:Residues 1) : ℤ := if r.2.val%2=0 ∧ (r.1.val+r.2.val)%4=1 then 1 else 0
  have he (r:Residues 1) : charWeight 1 (liftResidue r)=w r := by
    obtain ⟨a,b⟩ := r
    let z:GaussianInt := ⟨a.val,b.val⟩
    have hp : Primary z ↔ b.val%2=0 ∧ (a.val+b.val)%4=1 := by
      rw [primary_iff]; change ((b.val:ℤ)%2=0 ∧ ((a.val:ℤ)+b.val)%4=1) ↔ _; omega
    have hn : z.norm.natAbs = a.val^2+b.val^2 := by
      apply Int.natCast_inj.mp; rw [GaussianInt.natCast_natAbs_norm,norm_sq]; dsimp [z]
    change charWeight 1 z=_
    rw [charWeight]
    by_cases hc : b.val%2=0 ∧ (a.val+b.val)%4=1
    · have ha : Odd a.val := Nat.odd_iff.mpr (by omega)
      have hb : Even b.val := Nat.even_iff.mpr hc.1
      have hod : Odd (a.val^2+b.val^2) := (ha.pow).add_even (hb.pow_of_ne_zero (by decide))
      simp [w,hc,hp.mpr hc,twistSign,hn,hod]
    · have hnpr : ¬Primary z := fun h ↦ hc (hp.mp h)
      simp [w,hc,hnpr]
  rw [Finset.sum_congr rfl (fun r _ ↦ he r)]
  decide +kernel

end BSDOddCMWeights

/-!
# Distribution of the odd-twist elliptic units
The ensuing archived analytic construction and original norm calculation are by
@ysanatomic in merged #8960, Git blob bfac834f6f1b7bd5d9eb92d2a9e68a3c60a61c2d.
The upstream license is retained below.
-/

namespace TunnellActualFirstPlace
end TunnellActualFirstPlace
namespace TunnellCMDivisionExtension
end TunnellCMDivisionExtension
namespace TunnellCMFirstValues
end TunnellCMFirstValues
namespace TunnellCMGlobalNormJet
end TunnellCMGlobalNormJet
namespace TunnellCMGoodDescent
end TunnellCMGoodDescent
namespace TunnellCMLocalUnit
end TunnellCMLocalUnit
namespace TunnellCMRegularized
end TunnellCMRegularized
namespace TunnellCMUnitCriterion
end TunnellCMUnitCriterion
/-
Portions adapted from EllipticCurves and LSG. LSG copyright (c) 2026. All rights reserved. Both libraries are licensed under the Apache License, Version 2.0.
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

/- EllipticCurves.Mathlib.Basic -/
section
section Group
variable {G H : Type*} [Group G] [Group H]
end Group
section Units
variable {α : Type*} [Monoid α]
end Units
section modPow
namespace Units.modPow
variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}
open QuotientGroup
end Units.modPow
end modPow
section Ideal
end Ideal
section LinearAlgebra
end LinearAlgebra
section Valuation
open Polynomial
variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)
  {t a b : L}
end Valuation
section DedekindDomain
open IsDedekindDomain
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]
namespace IsDiscreteValuationRing
variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable {A}
end IsDiscreteValuationRing
namespace IsDedekindDomain.HeightOneSpectrum
variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
 

def comapOfNeBot (ψ : B →+* C) (w : HeightOneSpectrum C) (hne : w.asIdeal.comap ψ ≠ ⊥) :
    HeightOneSpectrum B where
  asIdeal := w.asIdeal.comap ψ
  isPrime := w.isPrime.comap ψ
  ne_bot := hne
variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]
 

theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']
end IsDedekindDomain.HeightOneSpectrum
end DedekindDomain
namespace Polynomial
variable {R : Type*} [CommRing R] {g : R[X]}
section
variable [Nontrivial R] {q : R[X]} {n : ℕ}
end
section Sylvester
open Module LinearMap LinearEquiv
variable [Nontrivial R] {p : R[X]} {n : ℕ}
end Sylvester
end Polynomial
open Polynomial LinearMap LinearEquiv
namespace AdjoinRoot
variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}
section Map
variable {S : Type*} [CommRing S] (σ : R →+* S)
end Map
end AdjoinRoot
section EtaleDecomposition
open Polynomial UniqueFactorizationMonoid
namespace Polynomial
variable {K : Type*} [Field K] {f : K[X]}
namespace Factors
end Factors
end Polynomial
namespace AdjoinRoot
variable {K : Type*} [Field K] {f : K[X]}
end AdjoinRoot
end EtaleDecomposition
section NumberField
open NumberField
variable (K L : Type*) [Field K] [Field L] [Algebra K L]
variable [NumberField K] [FiniteDimensional K L]
end NumberField
section Discriminant
open NumberField Module
variable {K : Type*} [Field K] [NumberField K]
end Discriminant
end

/- EllipticCurves.Mathlib.AdicCompletionExtension -/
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
 

theorem valuation_maximalIdeal_adicCompletionIntegers (x : v.adicCompletion K) :
    (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
      (v.adicCompletion K) x = Valued.v x := by
  
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := v.adicCompletionIntegers K) x
  rw [map_div₀, map_div₀]
  suffices h : ∀ y : v.adicCompletionIntegers K,
      (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers K)).valuation
        (v.adicCompletion K) (algebraMap _ _ y) = Valued.v (algebraMap _ _ y) by
    rw [h, h]
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hπ
  rw [valuation_of_algebraMap]
  
  have hu1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation (u : v.adicCompletionIntegers K) = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  have hu2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (u : v.adicCompletionIntegers K)) = 1 :=
    (Valuation.valuationSubring.integers (v := Valued.v)).valuation_unit u
  
  have hπ1 : (IsDiscreteValuationRing.maximalIdeal
      (v.adicCompletionIntegers K)).intValuation π = exp (-1) :=
    (IsDiscreteValuationRing.maximalIdeal _).intValuation_singleton hπ.ne_zero
      hπ.maximalIdeal_eq
  have hπ2 : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) =
      exp (-1) := v.valued_irreducible_adicCompletionIntegers hπ
  simp only [map_mul, map_pow]
  rw [hu1, hu2, hπ1, hπ2]
 

theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'
 

noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine (Ideal.Quotient.eq).mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    rw [show ((algebraMap R (v.adicCompletionIntegers K) a - x : v.adicCompletionIntegers K) :
      v.adicCompletion K) = algebraMap R (v.adicCompletion K) a - (x : v.adicCompletion K)
      from rfl, Valuation.map_sub_swap]
    exact ha
end IsDedekindDomain.HeightOneSpectrum
namespace IsDedekindDomain.HeightOneSpectrum
section Extension
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Module.IsTorsionFree R B]
  {L : Type*} [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower R B L]
  (v : HeightOneSpectrum R) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]
variable (K L)
 


noncomputable def adicCompletionExtension : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp <|
    (UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom
 

lemma toCompletion_adicCompletionExtension (x : v.adicCompletion K) :
    (adicCompletionExtension K L v w x).toCompletion =
      UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
        (uniformContinuous_algebraMap_liesOver (K := K) (L := L) v w).continuous x.toCompletion :=
  rfl
 
lemma adicCompletionExtension_coe (x : K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) =
      (algebraMap K L x : w.adicCompletion L) := by
  apply adicCompletion.ext
  rw [toCompletion_adicCompletionExtension, show (↑x : v.adicCompletion K).toCompletion
      = ((WithVal.equiv (v.valuation K)).symm x : (v.valuation K).Completion) from rfl,
    UniformSpace.Completion.mapRingHom_coe]
  rfl
open WithZeroTopology in
 


lemma valued_adicCompletionExtension (x : v.adicCompletion K) :
    Valued.v (adicCompletionExtension K L v w x) =
      Valued.v x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  rw [← adicCompletion.valued_toCompletion L w (adicCompletionExtension K L v w x),
    toCompletion_adicCompletionExtension, ← adicCompletion.valued_toCompletion K v x]
  have hsurjK : Function.Surjective (⇑(Valued.v : Valuation (v.valuation K).Completion ℤᵐ⁰)) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (v.valuation_surjective K)
  have hsurjL : Function.Surjective (⇑(Valued.v : Valuation (w.valuation L).Completion ℤᵐ⁰)) :=
    Valued.valuedCompletion_surjective_iff.mpr <| .of_comp (w.valuation_surjective L)
  generalize x.toCompletion = y
  revert y
  apply funext_iff.mp
  symm
  apply UniformSpace.Completion.ext
  · exact (Valued.continuous_valuation_of_surjective hsurjK).pow _
  · exact (Valued.continuous_valuation_of_surjective hsurjL).comp
      UniformSpace.Completion.continuous_map
  intro a
  rw [UniformSpace.Completion.mapRingHom_coe, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply]
  exact valuation_liesOver (K := K) L v w (WithVal.equiv (v.valuation K) a)
lemma adicCompletionExtension_mem_adicCompletionIntegers (x : v.adicCompletionIntegers K) :
    adicCompletionExtension K L v w (x : v.adicCompletion K) ∈ w.adicCompletionIntegers L := by
  rw [mem_adicCompletionIntegers, valued_adicCompletionExtension]
  exact pow_le_one' x.2 _
 
noncomputable def adicCompletionIntegersExtension :
    v.adicCompletionIntegers K →+* w.adicCompletionIntegers L :=
  ((adicCompletionExtension K L v w).comp
    (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))).codRestrict
      (w.adicCompletionIntegers L).toSubring
      fun x ↦ adicCompletionExtension_mem_adicCompletionIntegers K L v w x
end Extension
end IsDedekindDomain.HeightOneSpectrum
end

/- EllipticCurves.VariableChange -/
section
namespace WeierstrassCurve.Affine
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
namespace Point
variable [W.IsElliptic]
lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl
variable [DecidableEq F]
 
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _
@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl
end Point
end WeierstrassCurve.Affine
end

/- LSG.LemniscateIndep.Integral -/
section
noncomputable section
open MeasureTheory Set Real
namespace LSG.LemniscateIndep
 
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * π))
 
def lemInt (t : ℝ) : ℝ := 1 / Real.sqrt (1 - t ^ 4)
 
def betaInt (u : ℝ) : ℝ := u ^ (-(3 / 4 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))
lemma image_pow_four_Ioo : (fun t : ℝ => t ^ 4) '' Ioo 0 1 = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨pow_pos ht.1 4, pow_lt_one₀ ht.1.le ht.2 (by norm_num)⟩
  · intro hu
    refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩, ?_⟩
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num
 
lemma setIntegral_betaInt :
    ∫ u in Ioo (0 : ℝ) 1, betaInt u = 4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
  have hinj : InjOn (fun t : ℝ => t ^ 4) (Ioo 0 1) := fun a ha b hb h =>
    (pow_left_inj₀ ha.1.le hb.1.le (by norm_num)).mp h
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hasDerivAt_pow 4 t).hasDerivWithinAt) hinj betaInt
  rw [image_pow_four_Ioo] at h
  rw [h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have h1 : 0 < 1 - t ^ 4 := sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 (by norm_num))
  have hpow : (t ^ 4) ^ (-(3 / 4 : ℝ)) = (t ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul ht0.le,
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hsq : (1 - t ^ 4) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - t ^ 4))⁻¹ := by
    rw [Real.rpow_neg h1.le, Real.sqrt_eq_rpow]
  simp only [betaInt, smul_eq_mul, hpow, hsq, lemInt]
  rw [abs_of_pos (by positivity)]
  have : (t ^ 3) ≠ 0 := by positivity
  field_simp
  ring
 
lemma betaIntegral_quarter_half' :
    Complex.betaIntegral (1 / 4) (1 / 2) = ((∫ u in Ioo (0 : ℝ) 1, betaInt u : ℝ) : ℂ) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_ofReal, Complex.betaIntegral]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [betaInt, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2)]
  push_cast
  norm_num
 
theorem varpi_eq_integral : varpi = 2 * ∫ t in (0 : ℝ)..1, lemInt t := by
  
  have hBG := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := 1 / 4) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [betaIntegral_quarter_half', setIntegral_betaInt] at hBG
  have hc : ∀ x : ℝ, Complex.Gamma (x : ℂ) = (Real.Gamma x : ℂ) := Complex.Gamma_ofReal
  have hBG' : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) =
      Real.Gamma (3 / 4) * (4 * ∫ t in Ioo (0 : ℝ) 1, lemInt t) := by
    have e1 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : (1 / 4 + 1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e3, e1, e2, hc, hc, hc] at hBG
    exact_mod_cast hBG
  
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4) = π / 4 by ring,
    Real.sin_pi_div_four] at hrefl
  rw [Real.Gamma_one_half_eq] at hBG'
  have hI : ∫ t in (0 : ℝ)..1, lemInt t = ∫ t in Ioo (0 : ℝ) 1, lemInt t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  set J := ∫ t in Ioo (0 : ℝ) 1, lemInt t
  set g1 := Real.Gamma (1 / 4)
  set g3 := Real.Gamma (3 / 4)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hq : 0 < √2 := by positivity
  have hq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have hg3 : 0 < g3 := Real.Gamma_pos_of_pos (by norm_num)
  unfold varpi
  rw [hI, h2π]
  have hrefl' : g1 * g3 * √2 = 2 * π := by
    rw [hrefl]; field_simp
  rw [← hs2] at hrefl'
  have key : 2 * J * (2 * √2 * √π) * g3 = g1 ^ 2 * g3 := by
    have h4 : 4 * g3 * J = g1 * √π := by linarith [hBG']
    have hL : 2 * J * (2 * √2 * √π) * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = (4 * g3 * J) * √π * √2 ^ 2 := by ring
        _ = _ := by rw [h4, hq2]; ring
    have hR : g1 ^ 2 * g3 * √2 = 2 * g1 * √π ^ 2 := by
      calc _ = g1 * (g1 * g3 * √2) := by ring
        _ = _ := by rw [hrefl']; ring
    exact mul_right_cancel₀ hq.ne' (hL.trans hR.symm)
  have hJ : 2 * J * (2 * √2 * √π) = g1 ^ 2 := mul_right_cancel₀ hg3.ne' key
  field_simp
  linarith [hJ]
lemma varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity
 
lemma intervalIntegrable_lemInt : IntervalIntegrable lemInt volume 0 1 := by
  by_contra h
  have h0 := intervalIntegral.integral_undef h
  have := varpi_eq_integral
  rw [h0] at this
  linarith [varpi_pos]
 
def lemF (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, lemInt t
lemma lemF_zero : lemF 0 = 0 := by simp [lemF]
lemma lemF_one : lemF 1 = varpi / 2 := by
  rw [lemF, varpi_eq_integral]; ring
lemma continuousOn_lemF : ContinuousOn lemF (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval' intervalIntegrable_lemInt
    (left_mem_uIcc (a := (0 : ℝ)) (b := 1))
  rwa [uIcc_of_le zero_le_one] at this
lemma continuousOn_lemInt : ContinuousOn lemInt (Ioo 0 1) := by
  refine continuousOn_const.div (by fun_prop) (fun t ht => ?_)
  have : t ^ 4 < 1 := pow_lt_one₀ ht.1.le ht.2 (by norm_num)
  exact (Real.sqrt_pos.2 (by linarith)).ne'
lemma hasDerivAt_lemF {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt lemF (lemInt x) x := by
  have hint : IntervalIntegrable lemInt volume 0 x :=
    intervalIntegrable_lemInt.mono_set (by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2.le)
  exact intervalIntegral.integral_hasDerivAt_right hint
    (continuousOn_lemInt.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (continuousOn_lemInt.continuousAt (isOpen_Ioo.mem_nhds hx))
end LSG.LemniscateIndep
end
end

/- LSG.Weierstrass.ZetaDef -/
section
open Module Filter
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 

def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2
lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring
 
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr
 
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z
lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h
lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum
lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable
lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl
lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    simpa only [one_div] using! h1.inv hxl
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring
lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.2)
lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt
lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv
 
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)
lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]
 
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm
 
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaDef -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
 
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)
@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]
@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]
lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]
lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop
 
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)
lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring
 
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr
variable (L : PeriodPair)
 
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le
lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)
 
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp
lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl
 
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)
 
def sigma (z : ℂ) : ℂ := z * sigmaProd L z
lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key
 
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
 
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)
lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.2)
lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this
lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩
@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]
 
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]
lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)
@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]
lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.2
lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq]
  congr 1 with l
  simp [neg_div, div_neg]
 
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]
 
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  simpa only [mul_one,one_mul,zero_mul,add_zero,sigmaProd_zero] using! this
lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv
lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h
lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp
lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]
lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.2)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl
lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl
 
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  rw [show sigma L = (fun z => id z * sigmaProd L z) from rfl, this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring
 
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaQuasiPeriod -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this
 
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)
lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)
 
lemma eq_of_hasDerivAt_zero {g : ℂ → ℂ} (hg : ∀ z ∉ L.lattice, HasDerivAt g 0 z) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) : g z = g w :=
  (isOpen_compl_coe_lattice L).is_const_of_deriv_eq_zero
    (isConnected_compl_lattice L).isPreconnected
    (fun x hx ↦ (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hg x hx).deriv)
    hz hw
 

def eta (ω : ℂ) : ℂ := zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2)
lemma hasDerivAt_zeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) 0 z := by
  have h1 := (hasDerivAt_zeta L (add_notMem_lattice L hz hω)).comp_add_const z ω
  have h2 : HasDerivAt (fun z ↦ zeta L (z + ω) - zeta L z) (-℘[L] (z + ω) - -℘[L] z) z :=
    h1.sub (hasDerivAt_zeta L hz)
  have hp : ℘[L] (z + ω) = ℘[L] z := L.weierstrassP_add_coe z ⟨ω, hω⟩
  rwa [hp, sub_self] at h2
 
lemma zeta_add_eta {ω : ℂ} (hω : ω ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  have : zeta L (z + ω) - zeta L z = zeta L (L.ω₁ / 2 + ω) - zeta L (L.ω₁ / 2) :=
    eq_of_hasDerivAt_zero L (g := fun z ↦ zeta L (z + ω) - zeta L z)
      (fun x hx ↦ hasDerivAt_zeta_add_sub L hω hx) hz L.ω₁_div_two_notMem_lattice
  rw [eta]
  linear_combination this
@[simp] lemma eta_zero : eta L 0 = 0 := by simp [eta]
 
lemma eta_add {ω ω' : ℂ} (hω : ω ∈ L.lattice) (hω' : ω' ∈ L.lattice) :
    eta L (ω + ω') = eta L ω + eta L ω' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 := zeta_add_eta L (add_mem hω hω') h0
  have h2 := zeta_add_eta L hω' (add_notMem_lattice L h0 hω)
  have h3 := zeta_add_eta L hω h0
  rw [← add_assoc, h2, h3] at h1
  linear_combination -h1
lemma hasDerivAt_sigma (z : ℂ) : HasDerivAt (sigma L) (deriv (sigma L) z) z :=
  (differentiable_sigma L z).hasDerivAt
 
lemma exists_sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) :
    ∃ c : ℂ, ∀ z, sigma L (z + ω) = c * exp (eta L ω * z) * sigma L z := by
  let G : ℂ → ℂ := fun z ↦ sigma L (z + ω) * exp (-(eta L ω * z)) / sigma L z
  have hG : ∀ z ∉ L.lattice, HasDerivAt G 0 z := by
    intro z hz
    have hz' := add_notMem_lattice L hz hω
    have h1 := (hasDerivAt_sigma L (z + ω)).comp_add_const z ω
    have h2 : HasDerivAt (fun z ↦ exp (-(eta L ω * z))) (exp (-(eta L ω * z)) * -(eta L ω * 1))
        z := ((hasDerivAt_id' z).const_mul (eta L ω)).neg.cexp
    have h3 := (h1.mul h2).div (hasDerivAt_sigma L z) (sigma_ne_zero L hz)
    refine h3.congr_deriv ?_
    rw [deriv_sigma L hz', deriv_sigma L hz, zeta_add_eta L hω hz]
    simp only [Pi.mul_apply]
    ring
  refine ⟨G (L.ω₁ / 2), fun z ↦ ?_⟩
  by_cases hz : z ∈ L.lattice
  · rw [sigma_coe L ⟨z, hz⟩, sigma_coe L ⟨z + ω, add_mem hz hω⟩, mul_zero]
  · have := eq_of_hasDerivAt_zero L hG hz L.ω₁_div_two_notMem_lattice
    have h1 := sigma_ne_zero L hz
    have h2 : exp (-(eta L ω * z)) * exp (eta L ω * z) = 1 := by rw [← exp_add]; simp
    have h3 : sigma L (z + ω) * exp (-(eta L ω * z)) = G (L.ω₁ / 2) * sigma L z := by
      rw [← this]; simp only [G]; rw [div_mul_cancel₀ _ h1]
    calc sigma L (z + ω) = sigma L (z + ω) * (exp (-(eta L ω * z)) * exp (eta L ω * z)) := by
          rw [h2, mul_one]
      _ = (sigma L (z + ω) * exp (-(eta L ω * z))) * exp (eta L ω * z) := by ring
      _ = _ := by rw [h3]; ring
 
lemma sigma_add_of_half_notMem {ω : ℂ} (hω : ω ∈ L.lattice) (hω2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    sigma L (z + ω) = -exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨c, hc⟩ := exists_sigma_add L hω
  set e := eta L ω
  have hs := sigma_ne_zero L hω2
  have h := hc (-(ω / 2))
  rw [show -(ω / 2) + ω = ω / 2 by ring, sigma_neg] at h
  have he : exp (e * -(ω / 2)) * exp (e * (ω / 2)) = 1 := by rw [← exp_add]; ring_nf; simp
  have hce : c * exp (e * -(ω / 2)) = -1 := by
    have : sigma L (ω / 2) * (c * exp (e * -(ω / 2)) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hs
    · linear_combination h'
  have hc' : c = -exp (e * (ω / 2)) := by linear_combination exp (e * (ω / 2)) * hce - c * he
  rw [hc z, hc', mul_add, exp_add]
  ring
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.ZetaQuasiPeriod -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
def zetaExcept (l₀ : L.lattice) (z : ℂ) : ℂ :=
  ∑' l : L.lattice, if l = l₀ then 0 else zetaSummand l z
lemma hasSumLocallyUniformly_zetaExcept (l₀ : L.lattice) :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ if l = l₀ then 0 else zetaSummand l z)
      (zetaExcept L l₀) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    _ (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · rw [norm_zero]; positivity
  · exact zetaSummand_bound r hr s hs l h
lemma zeta_eq_zetaExcept_add (l₀ : L.lattice) (z : ℂ) :
    zeta L z = zetaExcept L l₀ z + zetaSummand l₀ z := by
  have h := ((hasSumLocallyUniformly_zetaExcept L l₀).hasSum (x := z)).add
    (hasSum_ite_eq l₀ (zetaSummand l₀ z))
  refine (hasSum_zeta L z).unique ?_
  convert h using 1
  funext l
  by_cases hl : l = l₀
  · simp [hl]
  · simp [hl]
lemma continuousAt_zetaExcept (l₀ : L.lattice) : ContinuousAt (zetaExcept L l₀) l₀ := by
  have hU : IsOpen (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := L.isOpen_compl_lattice_sdiff
  have hd : DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
    refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) hU
    intro x hx
    split_ifs with hl
    · exact differentiableWithinAt_const _
    · have hxl : x - l ≠ 0 := by
        intro e
        have hxe : x = l := sub_eq_zero.mp e
        apply hx
        refine ⟨hxe ▸ l.2, ?_⟩
        rw [Set.mem_singleton_iff, hxe]
        exact fun h' ↦ hl (Subtype.ext h')
      exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
  exact ((hd _ (by simp)).differentiableAt (hU.mem_nhds (by simp))).continuousAt
 

theorem zeta_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    zeta L (z + ω) = zeta L z + eta L ω := by
  by_cases hz : z ∉ L.lattice
  · exact zeta_add_eta L hω hz
  replace hz := not_not.mp hz
  set l₀ : L.lattice := ⟨z, hz⟩
  set l₁ : L.lattice := ⟨z + ω, add_mem hz hω⟩
  let G : ℂ → ℂ := fun w ↦ zetaExcept L l₁ (w + ω) - zetaExcept L l₀ w +
    (1 / (z + ω) + (w + ω) / (z + ω) ^ 2 - 1 / z - w / z ^ 2) - eta L ω
  have hG : ∀ w, zeta L (w + ω) - zeta L w - eta L ω = G w := by
    intro w
    rw [zeta_eq_zetaExcept_add L l₁ (w + ω), zeta_eq_zetaExcept_add L l₀ w]
    simp only [G, zetaSummand, l₀, l₁]
    rw [show w + ω - (z + ω) = w - z by ring]
    ring
  have hc : ContinuousAt G z := by
    have h1 : ContinuousAt (fun w ↦ zetaExcept L l₁ (w + ω)) z :=
      (continuousAt_zetaExcept L l₁).comp (f := fun w ↦ w + ω) (continuousAt_id.add_const ω)
    have h2 : ContinuousAt (zetaExcept L l₀) z := continuousAt_zetaExcept L l₀
    exact ((h1.sub h2).add (by fun_prop)).sub continuousAt_const
  have hev : G =ᶠ[𝓝[≠] z] fun _ ↦ 0 := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds z
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w hw hwz
    have hw' : w ∉ L.lattice := fun h ↦ hw ⟨h, hwz⟩
    rw [← hG, zeta_add_eta L hω hw']
    ring
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 (G z)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : G z = 0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have := hG z
  rw [h0] at this
  linear_combination this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.RectInv -/
section
open Complex MeasureTheory intervalIntegral Set
open scoped Real ComplexConjugate Interval
noncomputable section
namespace LSG.Weierstrass
 

def rectIntegral (F : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, F (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, F (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, F (w.re + y * I)) - I • (∫ y : ℝ in z.im..w.im, F (z.re + y * I))
 
lemma rectIntegral_eq_zero {F : ℂ → ℂ} {z w : ℂ}
    (H : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral F z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w H
lemma intervalIntegrable_comp {F : ℂ → ℂ} {s t : ℝ} {g : ℝ → ℂ} (hg : Continuous g)
    (hF : ∀ x ∈ [[s, t]], ContinuousAt F (g x)) :
    IntervalIntegrable (fun x => F (g x)) volume s t :=
  ContinuousOn.intervalIntegrable fun x hx => ((hF x hx).comp hg.continuousAt).continuousWithinAt
 
lemma rectIntegral_add {F₁ F₂ : ℂ → ℂ} {z w : ℂ}
    (h₁ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₁ p)
    (h₂ : ∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F₂ p) :
    rectIntegral (fun p => F₁ p + F₂ p) z w = rectIntegral F₁ z w + rectIntegral F₂ z w := by
  have hz : z.im ∈ [[z.im, w.im]] := left_mem_uIcc
  have hw : w.im ∈ [[z.im, w.im]] := right_mem_uIcc
  have hz' : z.re ∈ [[z.re, w.re]] := left_mem_uIcc
  have hw' : w.re ∈ [[z.re, w.re]] := right_mem_uIcc
  have hor : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.im, w.im} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume z.re w.re := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop) ?_
    intro x hx
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hx, hz]) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hx, hw]) (by simp)
  have ver : ∀ (F : ℂ → ℂ), (∀ p ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]],
      (p.re = z.re ∨ p.re = w.re ∨ p.im = z.im ∨ p.im = w.im) → ContinuousAt F p) →
      ∀ c ∈ ({z.re, w.re} : Set ℝ),
      IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume z.im w.im := by
    intro F hF c hc
    refine intervalIntegrable_comp (g := fun y : ℝ => (c : ℂ) + y * I) (by fun_prop) ?_
    intro y hy
    rcases hc with rfl | rfl
    · exact hF _ (by simp [mem_reProdIm, hy, hz']) (by simp)
    · exact hF _ (by simp [mem_reProdIm, hy, hw']) (by simp)
  unfold rectIntegral
  rw [integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (hor F₁ h₁ _ (by simp)) (hor F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp)),
    integral_add (ver F₁ h₁ _ (by simp)) (ver F₂ h₂ _ (by simp))]
  simp only [smul_add]
  ring
lemma hasDerivAt_log_line {c d : ℂ} {x : ℝ} (h : c + x * d ∈ slitPlane) :
    HasDerivAt (fun t : ℝ => log (c + t * d)) ((c + x * d)⁻¹ * d) x := by
  have h1 : HasDerivAt (fun w : ℂ => log (c + w * d)) ((c + x * d)⁻¹ * d) (x : ℂ) := by
    have := (hasDerivAt_log h).comp (x : ℂ) (((hasDerivAt_id (x : ℂ)).mul_const d).const_add c)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal
lemma integral_inv_line {c d : ℂ} {s t : ℝ} (hd : d ≠ 0)
    (h : ∀ x ∈ [[s, t]], c + x * d ∈ slitPlane) :
    ∫ x : ℝ in s..t, (c + x * d)⁻¹ = d⁻¹ * (log (c + t * d) - log (c + s * d)) := by
  have hcont : ∀ x ∈ [[s, t]], c + x * d ≠ 0 := fun x hx => slitPlane_ne_zero (h x hx)
  have := integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_log_line (h x hx))
    (ContinuousOn.intervalIntegrable (u := fun x : ℝ => (c + x * d)⁻¹ * d) (by
      refine ContinuousOn.mul ?_ continuousOn_const
      exact ContinuousOn.inv₀ (by fun_prop) hcont))
  rw [intervalIntegral.integral_mul_const] at this
  rw [← this, mul_comm _ d, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
 
theorem rectIntegral_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rectIntegral (fun z => z⁻¹) ⟨-a, -b⟩ ⟨a, b⟩ = 2 * π * I := by
  unfold rectIntegral
  simp only
  
  have hB : ∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      log (((-b : ℝ) : ℂ) * I + a) - log (((-b : ℝ) : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := ((-b : ℝ) : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hT : ∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      log ((b : ℂ) * I + a) - log ((b : ℂ) * I + (-a : ℝ)) := by
    have := integral_inv_line (c := (b : ℂ) * I) (d := 1) (s := -a) (t := a) one_ne_zero
      (fun x _ => by rw [mem_slitPlane_iff]; right; simp; linarith)
    simpa [add_comm] using this
  have hR : ∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + b * I) - log ((a : ℂ) + (-b : ℝ) * I)) :=
    integral_inv_line I_ne_zero (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
  have hL : ∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      I⁻¹ * (log ((a : ℂ) + (-b : ℝ) * I) - log ((a : ℂ) + b * I)) := by
    have := integral_inv_line (c := (a : ℂ)) (d := -I) (s := -b) (t := b) (neg_ne_zero.mpr I_ne_zero)
      (fun x _ => by rw [mem_slitPlane_iff]; left; simpa using ha)
    have e : ∀ y : ℝ, (((-a : ℝ) : ℂ) + y * I)⁻¹ = -((a : ℂ) + y * -I)⁻¹ := by
      intro y; rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [e, intervalIntegral.integral_neg, this]
    push_cast
    rw [inv_neg]
    ring_nf
  rw [hB, hT, hR, hL]
  
  set p : ℂ := (a : ℂ) + b * I with hp
  have hpre : p.re = a := by simp [hp]
  have hpim : p.im = b := by simp [hp]
  have e1 : ((-b : ℝ) : ℂ) * I + a = conj p := by
    apply Complex.ext <;> simp [hp]
  have e2 : ((-b : ℝ) : ℂ) * I + (-a : ℝ) = -p := by
    apply Complex.ext <;> simp [hp]
  have e3 : (b : ℂ) * I + a = p := by rw [hp]; ring
  have e4 : (b : ℂ) * I + (-a : ℝ) = -conj p := by
    apply Complex.ext <;> simp [hp]
  have e5 : (a : ℂ) + (-b : ℝ) * I = conj p := by
    apply Complex.ext <;> simp [hp]
  rw [e1, e2, e3, e4, e5]
  have hargp : arg p ≠ π := by
    intro h
    have := Complex.arg_eq_pi_iff.mp h
    linarith [this.2, hpim]
  have harg1 : arg (conj p) = -arg p := by rw [arg_conj, ite_eq_right_iff.mpr (fun h => absurd h hargp)]
  have harg2 : arg (-p) = arg p - π := arg_neg_eq_arg_sub_pi_of_im_pos (by rw [hpim]; exact hb)
  have harg3 : arg (-conj p) = -arg p + π := by
    rw [arg_neg_eq_arg_add_pi_of_im_neg (by simp [hpim, hb]), harg1]
  have hn1 : ‖conj p‖ = ‖p‖ := Complex.norm_conj p
  have hn2 : ‖-p‖ = ‖p‖ := norm_neg p
  have hn3 : ‖-conj p‖ = ‖p‖ := by rw [norm_neg, hn1]
  have key : log (-conj p) - log (-p) + log p - log (conj p) = 2 * π * I := by
    apply Complex.ext
    · simp only [sub_re, add_re, log_re, hn1, hn2, hn3]
      simp
    · simp only [sub_im, add_im, log_im, harg1, harg2, harg3]
      simp
      ring
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ I_ne_zero, one_mul]
  linear_combination key
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Basic -/
section
open Complex Filter Topology PeriodPair Real
namespace LSG.Weierstrass
variable (L : PeriodPair)
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
 
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2
lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this
lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
 
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith
lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this
lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
 
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM
 
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd
 
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2
 
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this
section AlgIndep
variable {K : Type*} [Field K] [Algebra K ℂ]
end AlgIndep
end LSG.Weierstrass
end

/- LSG.Weierstrass.Legendre -/
section
open Module Filter Complex MeasureTheory intervalIntegral Set
open scoped Topology Real Interval
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma differentiableOn_zetaExcept (l₀ : L.lattice) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {(l₀ : ℂ)} : Set ℂ)ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  intro x hx
  split_ifs with hl
  · exact differentiableWithinAt_const _
  · have hxl : x - l ≠ 0 := by
      intro e
      have hxe : x = l := sub_eq_zero.mp e
      apply hx
      refine ⟨hxe ▸ l.2, ?_⟩
      rw [Set.mem_singleton_iff, hxe]
      exact fun h' ↦ hl (Subtype.ext h')
    exact (hasDerivAt_zetaSummand l x hxl).differentiableAt.differentiableWithinAt
lemma differentiableAt_zetaExcept_zero {w : ℂ} (hw : w ∉ L.lattice ∨ w = 0) :
    DifferentiableAt ℂ (zetaExcept L 0) w := by
  refine (differentiableOn_zetaExcept L 0 w ?_).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds ?_) <;>
  · rintro ⟨h1, h2⟩
    rcases hw with hw | hw
    · exact hw h1
    · exact h2 (by simp [hw])
 
lemma zeta_eq_zetaExcept_zero_add (w : ℂ) : zeta L w = zetaExcept L 0 w + w⁻¹ := by
  rw [zeta_eq_zetaExcept_add L 0 w]
  simp [zetaSummand]
 
theorem legendre_of_basis {α β : ℂ} (hα : α ∈ L.lattice) (hβ : β ∈ L.lattice)
    (hspan : ∀ l ∈ L.lattice, ∃ m n : ℤ, l = m * α + n * β) (him : 0 < (β / α).im) :
    eta L α * β - eta L β * α = 2 * π * I := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at him
  set τ := β / α with hτ
  set b := τ.im / 2 with hb_def
  have hb : 0 < b := by positivity
  have hατ : α * τ = β := by rw [hτ]; field_simp
  set c := α * eta L β - eta L α * β with hc
  set f : ℂ → ℂ := fun z => α * zeta L (α * z) - α * eta L α * z with hf
  set G : ℂ → ℂ := fun z => α * zetaExcept L 0 (α * z) - α * eta L α * z with hG
  have hfG : f = fun z => G z + z⁻¹ := by
    funext z
    simp only [hf, hG]
    rw [zeta_eq_zetaExcept_zero_add, mul_inv, mul_add, mul_inv_cancel_left₀ hα0]
    ring
  have hf1 : ∀ z, f (z + 1) = f z := by
    intro z
    simp only [hf]
    rw [mul_add, mul_one, zeta_add L hα]
    ring
  have hfτ : ∀ z, f (z + τ) = f z + c := by
    intro z
    simp only [hf, hc]
    rw [mul_add, hατ, zeta_add L hβ, mul_add (α * eta L α), ← hατ]
    ring
  
  have hmem : ∀ z : ℂ, α * z ∈ L.lattice → ∃ m n : ℤ, z = m + n * τ := by
    intro z hz
    obtain ⟨m, n, hmn⟩ := hspan _ hz
    refine ⟨m, n, ?_⟩
    rw [hτ]
    field_simp
    linear_combination hmn
  have hpole : ∀ z : ℂ, z.re ∈ Icc (-1/2 : ℝ) (1/2) → z.im ∈ Icc (-b) b →
      α * z ∈ L.lattice → z = 0 := by
    intro z hre him' hz
    obtain ⟨m, n, rfl⟩ := hmem z hz
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at him'
    have hn : n = 0 := by
      have h1 : (n : ℝ) * (2 * b) ≤ b := him'.2
      have h2 : -b ≤ (n : ℝ) * (2 * b) := him'.1
      have h3 : (n : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast h3
      have : -1 < n := by exact_mod_cast h4
      omega
    subst hn
    have hr : ((m : ℂ) + ((0 : ℤ) : ℂ) * τ).re = m := by simp
    rw [hr] at hre
    have hm : m = 0 := by
      have h3 : (m : ℝ) < 1 := by linarith [hre.2]
      have h4 : (-1 : ℝ) < m := by linarith [hre.1]
      have : m < 1 := by exact_mod_cast h3
      have : -1 < m := by exact_mod_cast h4
      omega
    subst hm
    simp
  
  have hline : ∀ z : ℂ, (z.im = -b ∨ z.im = b) → α * z ∉ L.lattice := by
    intro z hz hzm
    obtain ⟨m, n, rfl⟩ := hmem z hzm
    have hi : ((m : ℂ) + n * τ).im = n * (2 * b) := by
      simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add]
      rw [hb_def]; ring
    rw [hi] at hz
    rcases hz with hz | hz
    · have : (n : ℝ) * 2 = -1 := by nlinarith
      have : n * 2 = -1 := by exact_mod_cast this
      omega
    · have : (n : ℝ) * 2 = 1 := by nlinarith
      have : n * 2 = 1 := by exact_mod_cast this
      omega
  have hfcont : ∀ z : ℂ, α * z ∉ L.lattice → ContinuousAt f z := by
    intro z hz
    have h1 : DifferentiableAt ℂ (zeta L) (α * z) :=
      (differentiableOn_zeta L _ hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
    have : DifferentiableAt ℂ f z := by
      simp only [hf]
      fun_prop
    exact this.continuousAt
  
  set z₀ : ℂ := ⟨-1/2, -b⟩
  set w₀ : ℂ := ⟨1/2, b⟩
  have hrect : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      p.re ∈ Icc (-1/2 : ℝ) (1/2) ∧ p.im ∈ Icc (-b) b := by
    intro p hp
    rw [mem_reProdIm] at hp
    simp only [z₀, w₀] at hp
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hp
    exact hp
  have hGd : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]], DifferentiableAt ℂ G p := by
    intro p hp
    obtain ⟨h1, h2⟩ := hrect p hp
    have hz : α * p ∉ L.lattice ∨ α * p = 0 := by
      by_cases h : α * p ∈ L.lattice
      · right; rw [hpole p h1 h2 h, mul_zero]
      · left; exact h
    have := differentiableAt_zetaExcept_zero L hz
    simp only [hG]
    fun_prop
  have hGzero : rectIntegral G z₀ w₀ = 0 :=
    rectIntegral_eq_zero fun p hp => (hGd p hp).differentiableWithinAt
  
  have hinv : rectIntegral (fun z => z⁻¹) z₀ w₀ = 2 * π * I := by
    have := rectIntegral_inv (a := 1/2) (b := b) (by norm_num) hb
    convert this using 2
    simp [z₀]
    norm_num
  have hbd_ne : ∀ p ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]],
      (p.re = z₀.re ∨ p.re = w₀.re ∨ p.im = z₀.im ∨ p.im = w₀.im) → p ≠ 0 := by
    rintro p - h rfl
    simp only [zero_re, zero_im, z₀, w₀] at h
    rcases h with h | h | h | h <;> linarith
  have hsplit : rectIntegral f z₀ w₀ = 2 * π * I := by
    rw [hfG, rectIntegral_add (fun p hp _ => (hGd p hp).continuousAt)
      (fun p hp hb' => continuousAt_inv₀ (hbd_ne p hp hb')), hGzero, hinv, zero_add]
  
  have hver : (∫ y : ℝ in z₀.im..w₀.im, f (w₀.re + y * I)) =
      ∫ y : ℝ in z₀.im..w₀.im, f (z₀.re + y * I) := by
    refine integral_congr fun y _ => ?_
    rw [← hf1 ((z₀.re : ℂ) + y * I)]
    congr 1
    simp only [z₀, w₀]
    push_cast
    ring
  set g : ℝ → ℂ := fun x => f (x + z₀.im * I) with hg
  have hgper : Function.Periodic g 1 := by
    intro x
    simp only [hg]
    rw [← hf1 ((x : ℂ) + z₀.im * I)]
    congr 1
    push_cast
    ring
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have : ContinuousAt f ((x : ℂ) + z₀.im * I) :=
      hfcont _ (hline _ (Or.inl (by simp [z₀])))
    exact this.comp (g := f) (f := fun x : ℝ => (x : ℂ) + z₀.im * I) (by fun_prop)
  have htop : (∫ x : ℝ in z₀.re..w₀.re, f (x + w₀.im * I)) =
      (∫ x : ℝ in z₀.re..w₀.re, f (x + z₀.im * I)) + c := by
    have e : ∀ x : ℝ, f (x + w₀.im * I) = g (x - τ.re) + c := by
      intro x
      simp only [hg]
      rw [← hfτ]
      congr 1
      apply Complex.ext
      · simp [z₀, w₀, hb_def]
      · simp [z₀, w₀, hb_def]
        ring
    simp_rw [e]
    have hint : IntervalIntegrable (fun x => g (x - τ.re)) volume z₀.re w₀.re :=
      (hgcont.comp (continuous_sub_right τ.re)).intervalIntegrable _ _
    rw [integral_add hint _root_.intervalIntegrable_const, integral_comp_sub_right, intervalIntegral.integral_const]
    have hw : w₀.re - τ.re = (z₀.re - τ.re) + 1 := by simp [z₀, w₀]; ring
    have hw' : w₀.re = z₀.re + 1 := by simp [z₀, w₀]; norm_num
    rw [hw, hgper.intervalIntegral_add_eq (z₀.re - τ.re) z₀.re, ← hw']
    have h1 : w₀.re - z₀.re = 1 := by simp [z₀, w₀]; norm_num
    rw [h1, one_smul]
  have hper : rectIntegral f z₀ w₀ = -c := by
    unfold rectIntegral
    rw [hver, htop]
    ring
  rw [hper] at hsplit
  rw [hc] at hsplit
  linear_combination hsplit
lemma im_div_ne_zero : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have h1 := ω₁_ne_zero L
  set t := (L.ω₂ / L.ω₁).re
  have ht : L.ω₂ / L.ω₁ = (t : ℂ) := Complex.ext (by simp [t]) (by simp [h])
  have hω : L.ω₂ = t * L.ω₁ := by rw [← ht]; field_simp
  have := LinearIndependent.pair_iff.mp L.indep t (-1) (by
    simp only [Complex.real_smul, hω]; push_cast; ring)
  norm_num at this
 
theorem legendre_of_im_pos (h : 0 < (L.ω₂ / L.ω₁).im) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = 2 * π * I :=
  legendre_of_basis L L.ω₁_mem_lattice L.ω₂_mem_lattice
    (fun l hl => by obtain ⟨m, n, h⟩ := mem_lattice.mp hl; exact ⟨m, n, h.symm⟩) h
 
theorem legendre_of_im_neg (h : (L.ω₂ / L.ω₁).im < 0) :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ = -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    have : L.ω₁ / L.ω₂ = (L.ω₂ / L.ω₁)⁻¹ := by rw [inv_div]
    rw [this, inv_im, neg_div]
    apply neg_pos.mpr
    apply div_neg_of_neg_of_pos h
    rw [normSq_pos]
    intro h0
    rw [h0] at h
    simp at h
  have := legendre_of_basis L L.ω₂_mem_lattice L.ω₁_mem_lattice
    (fun l hl => by
      obtain ⟨m, n, h⟩ := mem_lattice.mp hl
      exact ⟨n, m, by rw [← h]; ring⟩) h'
  linear_combination -this
 
theorem legendre :
    eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ =
      2 * π * I * (if 0 < (L.ω₂ / L.ω₁).im then 1 else -1) := by
  split_ifs with h
  · rw [mul_one]; exact legendre_of_im_pos L h
  · rw [legendre_of_im_neg L (lt_of_le_of_ne (not_lt.mp h) (im_div_ne_zero L))]
    ring
lemma legendre_ne_zero : eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁ ≠ 0 := by
  rw [legendre]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  split_ifs <;> simp [hπ, I_ne_zero]
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Residue -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
 
def LocBdd (f : ℂ → ℂ) (s : ℂ) : Prop := ∃ M : ℝ, ∀ᶠ u in 𝓝[≠] s, ‖f u‖ ≤ M
 
def Discr (S : Set ℂ) : Prop := ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ S
section LocBdd
variable {f g : ℂ → ℂ} {s : ℂ}
lemma LocBdd.of_continuousAt (h : ContinuousAt f s) : LocBdd f s := by
  refine ⟨‖f s‖ + 1, nhdsWithin_le_nhds ?_⟩
  exact (h.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun u hu => le_of_lt hu
lemma LocBdd.congr (h : LocBdd f s) (hfg : ∀ᶠ u in 𝓝[≠] s, f u = g u) : LocBdd g s := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, (hM.and hfg).mono fun u hu => hu.2 ▸ hu.1⟩
lemma LocBdd.sub (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u - g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨M + N, (hM.and hN).mono fun u hu => (norm_sub_le _ _).trans (add_le_add hu.1 hu.2)⟩
lemma LocBdd.mul (hf : LocBdd f s) (hg : LocBdd g s) : LocBdd (fun u => f u * g u) s := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M 0 * max N 0, (hM.and hN).mono fun u hu => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hu.1.trans (le_max_left _ _)) (hu.2.trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)
lemma tendsto_sub_nhdsNE (s ω : ℂ) : Tendsto (fun u => u - ω) (𝓝[≠] (s + ω)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (continuous_sub_right ω).tendsto (s + ω)
    simp only [add_sub_cancel_right] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma tendsto_neg_nhdsNE (s : ℂ) : Tendsto (fun u => -u) (𝓝[≠] (-s)) (𝓝[≠] s) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := continuous_neg.tendsto (-s)
    simp only [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine eventually_nhdsWithin_of_forall fun u hu => ?_
    simp only [mem_compl_iff, mem_singleton_iff] at hu ⊢
    intro h
    exact hu (by rw [← h]; ring)
lemma LocBdd.of_periodic {ω : ℂ} (hper : ∀ u, f (u + ω) = f u) (h : LocBdd f s) :
    LocBdd f (s + ω) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_sub_nhdsNE s ω).eventually hM).mono fun u hu => ?_⟩
  have := hper (u - ω)
  rw [sub_add_cancel] at this
  rw [this]; exact hu
lemma LocBdd.of_even (heven : ∀ u, f (-u) = f u) (h : LocBdd f s) : LocBdd f (-s) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ((tendsto_neg_nhdsNE s).eventually hM).mono fun u hu => ?_⟩
  have := heven u
  rwa [this] at hu
end LocBdd
 
lemma eq_of_eventuallyEq_nhdsNE {F₁ F₂ : ℂ → ℂ} {u : ℂ} (h₁ : ContinuousAt F₁ u)
    (h₂ : ContinuousAt F₂ u) (h : ∀ᶠ v in 𝓝[≠] u, F₁ v = F₂ v) : F₁ u = F₂ u :=
  tendsto_nhds_unique ((h₁.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)
section Discr
variable (L : PeriodPair)
lemma Discr.union {S T : Set ℂ} (hS : Discr S) (hT : Discr T) : Discr (S ∪ T) := fun x =>
  ((hS x).and (hT x)).mono fun _ hy h => h.elim hy.1 hy.2
lemma Discr.eventually_nhds {S : Set ℂ} (hS : Discr S) {x : ℂ} (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, y ∉ S := by
  have := hS x
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with y hy
  by_cases h : y = x
  · rw [h]; exact hx
  · exact hy h
lemma Discr.exists_notMem {S : Set ℂ} (hS : Discr S) : ∃ u, u ∉ S := (hS 0).exists
 
lemma discr_affine {c : ℂ} (hc : c ≠ 0) (d : ℂ) : Discr {u | c * u + d ∈ L.lattice} := by
  intro x
  have h1 := L.compl_lattice_sdiff_singleton_mem_nhds (c * x + d)
  have h2 : Tendsto (fun u => c * u + d) (𝓝 x) (𝓝 (c * x + d)) :=
    ((continuous_const.mul continuous_id).add continuous_const).tendsto x
  filter_upwards [nhdsWithin_le_nhds (h2.eventually h1), self_mem_nhdsWithin] with u hu hux
  intro hmem
  apply hu
  refine ⟨hmem, fun h => hux ?_⟩
  simp only [mem_singleton_iff, add_left_inj] at h ⊢
  exact mul_left_cancel₀ hc h
lemma discr_sub (a : ℂ) : Discr {u | u - a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero (-a)
  simpa [sub_eq_add_neg] using this
lemma discr_add (a : ℂ) : Discr {u | u + a ∈ L.lattice} := by
  have := discr_affine L one_ne_zero a
  simpa using this
end Discr
 

theorem exists_differentiable_extension {f : ℂ → ℂ} {S : Set ℂ} (hS : Discr S)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x) (hb : ∀ s ∈ S, LocBdd f s) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ x ∉ S, F x = f x := by
  classical
  set F : ℂ → ℂ := fun x => if x ∈ S then limUnder (𝓝[≠] x) f else f x with hF
  refine ⟨F, fun x => ?_, fun x hx => by simp [hF, hx]⟩
  by_cases hx : x ∈ S
  · obtain ⟨M, hM⟩ := hb x hx
    have h := (hS x).and hM
    rw [eventually_nhdsWithin_iff] at h
    set U := {y | y ≠ x → y ∉ S ∧ ‖f y‖ ≤ M}
    have hU : U ∈ 𝓝 x := h
    have hdU : DifferentiableOn ℂ f (U \ {x}) := fun y hy =>
      (hd y (hy.1 hy.2).1).differentiableWithinAt
    have hbU : BddAbove (norm ∘ f '' (U \ {x})) :=
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
    have hD := (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hU] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [hF, hx]
    · simp [hF, (hy hyx).1, Function.update_of_ne hyx]
  · refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [hS.eventually_nhds hx] with y hy
    simp [hF, hy]
variable (L : PeriodPair)
 
theorem eq_linear_of_add_sub_const {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ ω ∈ L.lattice, ∃ c, ∀ u, F (u + ω) = F u + c) :
    ∃ α β : ℂ, ∀ u, F u = α * u + β := by
  have hd : Differentiable ℂ (deriv F) := hF.deriv
  have hper : ∀ u ω, ω ∈ L.lattice → deriv F (u + ω) = deriv F u := by
    intro u ω hω
    obtain ⟨c, hc⟩ := h ω hω
    have e : (fun v => F (v + ω)) = fun v => F v + c := funext hc
    have h1 : deriv (fun v => F (v + ω)) u = deriv F (u + ω) := deriv_comp_add_const F ω u
    rw [← h1, e, deriv_add_const]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous
    (fun z w hw => hper z w hw)
  set α := deriv F 0
  have hconst : ∀ u, deriv F u = α := fun u => hd.apply_eq_apply_of_bounded hc.isBounded u 0
  refine ⟨α, F 0, fun u => ?_⟩
  have hG : Differentiable ℂ (fun v => F v - α * v) := hF.sub (differentiable_id.const_mul α)
  have hG' : ∀ v, deriv (fun v => F v - α * v) v = 0 := by
    intro v
    have : HasDerivAt (fun v => F v - α * v) (deriv F v - α * 1) v :=
      (hF v).hasDerivAt.sub ((hasDerivAt_id' v).const_mul α)
    rw [this.deriv, hconst v]
    ring
  have := is_const_of_deriv_eq_zero hG hG' u 0
  simp only [mul_zero, sub_zero] at this
  linear_combination this
 

theorem eq_const_of_simple_pole {f : ℂ → ℂ} {S : Set ℂ} (a : ℂ) (hS : Discr S)
    (hSinv : ∀ u ∈ S, ∀ ω ∈ L.lattice, u + ω ∈ S)
    (hper : ∀ u ∉ S, ∀ ω ∈ L.lattice, f (u + ω) = f u)
    (hd : ∀ x ∉ S, DifferentiableAt ℂ f x)
    (hb : ∀ s ∈ S, s - a ∉ L.lattice → LocBdd f s)
    (ha : LocBdd (fun u => (u - a) * f u) a) :
    ∃ C, ∀ u ∉ S, f u = C := by
  set A : Set ℂ := {u | u - a ∈ L.lattice} with hA_def
  set S' := S ∪ A with hS'_def
  have hS' : Discr S' := hS.union (discr_sub L a)
  have hS'inv : ∀ u ∉ S', ∀ ω ∈ L.lattice, u + ω ∉ S' := by
    intro u hu ω hω h
    apply hu
    rcases h with h | h
    · left
      have := hSinv _ h (-ω) (neg_mem hω)
      rwa [add_neg_cancel_right] at this
    · right
      change u + ω - a ∈ L.lattice at h
      change u - a ∈ L.lattice
      have := sub_mem h hω
      rwa [show u + ω - a - ω = u - a by ring] at this
  
  set h : ℂ → ℂ := fun u => (u - a) * f u with hh_def
  obtain ⟨M, hM⟩ := ha
  have hh := (hS a).and hM
  rw [eventually_nhdsWithin_iff] at hh
  set U := {y | y ≠ a → y ∉ S ∧ ‖h y‖ ≤ M}
  have hU : U ∈ 𝓝 a := hh
  have hdU : DifferentiableOn ℂ h (U \ {a}) := fun y hy =>
    ((differentiableAt_id.sub_const a).mul (hd y (hy.1 hy.2).1)).differentiableWithinAt
  have hbU : BddAbove (norm ∘ h '' (U \ {a})) :=
    ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact (hy.1 hy.2).2⟩
  set r := limUnder (𝓝[≠] a) h
  set H := Function.update h a r with hH_def
  have hH : DifferentiableAt ℂ H a :=
    (Complex.differentiableOn_update_limUnder_of_bddAbove hU hdU hbU).differentiableAt hU
  have hdsl : ContinuousAt (dslope H a) a := continuousAt_dslope_same.mpr hH
  have hloc : ∀ u, u ≠ a → f u - r * (u - a)⁻¹ = dslope H a u := by
    intro u hu
    have hu' : u - a ≠ 0 := sub_ne_zero.mpr hu
    rw [dslope_of_ne _ hu, slope_def_field]
    simp only [hH_def, Function.update_of_ne hu, Function.update_self, hh_def]
    field_simp
  
  set g : ℂ → ℂ := fun u => f u - r * zeta L (u - a) with hg_def
  have hzc : ∀ x, x - a ∉ L.lattice → DifferentiableAt ℂ (fun u => zeta L (u - a)) x := by
    intro x hx
    have := (differentiableOn_zeta L _ hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx)
    exact this.comp x (differentiableAt_id.sub_const a)
  have hgd : ∀ x ∉ S', DifferentiableAt ℂ g x := by
    intro x hx
    have h1 : x ∉ S := fun h => hx (Or.inl h)
    have h2 : x - a ∉ L.lattice := fun h => hx (Or.inr h)
    exact (hd x h1).sub ((hzc x h2).const_mul r)
  have hgper : ∀ u ∉ S', ∀ ω ∈ L.lattice, g (u + ω) = g u + -(r * eta L ω) := by
    intro u hu ω hω
    have h1 : u ∉ S := fun h => hu (Or.inl h)
    simp only [hg_def]
    rw [hper u h1 ω hω, show u + ω - a = (u - a) + ω by ring, zeta_add L hω]
    ring
  have hga : LocBdd g a := by
    have hc : ContinuousAt (fun u => dslope H a u - r * zetaExcept L 0 (u - a)) a := by
      have h1 : ContinuousAt (fun u => zetaExcept L 0 (u - a)) a := by
        have := (differentiableAt_zetaExcept_zero L (w := a - a) (Or.inr (sub_self a))).continuousAt
        exact this.comp (f := fun u => u - a) (continuousAt_id.sub continuousAt_const)
      exact hdsl.sub (continuousAt_const.mul h1)
    refine (LocBdd.of_continuousAt hc).congr ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [← hloc u hu]
    simp only [hg_def]
    rw [zeta_eq_zetaExcept_zero_add]
    ring
  have hgb : ∀ s ∈ S', LocBdd g s := by
    intro s hs
    by_cases hsa : s - a ∈ L.lattice
    · obtain ⟨M', hM'⟩ := hga
      refine ⟨M' + ‖r * eta L (s - a)‖, ?_⟩
      have h1 := (tendsto_sub_nhdsNE a (s - a)).eventually (hM'.and (hS' a))
      rw [show a + (s - a) = s by ring] at h1
      filter_upwards [h1] with u hu
      have := hgper (u - (s - a)) hu.2 (s - a) hsa
      rw [sub_add_cancel] at this
      rw [this]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith [hu.1])
    · have hsS : s ∈ S := hs.resolve_right hsa
      exact (hb s hsS hsa).sub
        (LocBdd.of_continuousAt (continuousAt_const.mul (hzc s hsa).continuousAt))
  obtain ⟨G, hGd, hGg⟩ := exists_differentiable_extension hS' hgd hgb
  have hGper : ∀ ω ∈ L.lattice, ∃ c, ∀ u, G (u + ω) = G u + c := by
    intro ω hω
    refine ⟨-(r * eta L ω), fun u => ?_⟩
    refine eq_of_eventuallyEq_nhdsNE (F₁ := fun u => G (u + ω)) (F₂ := fun u => G u + -(r * eta L ω))
      ((hGd _).continuousAt.comp (continuousAt_id.add continuousAt_const))
      ((hGd u).continuousAt.add continuousAt_const) ?_
    filter_upwards [hS' u] with v hv
    rw [hGg _ (hS'inv v hv ω hω), hGg v hv, hgper v hv ω hω]
  obtain ⟨α, β, hαβ⟩ := eq_linear_of_add_sub_const L hGd hGper
  obtain ⟨u₀, hu₀⟩ := hS'.exists_notMem
  have hαω : ∀ ω ∈ L.lattice, α * ω = -(r * eta L ω) := by
    intro ω hω
    have h1 := hgper u₀ hu₀ ω hω
    rw [← hGg _ (hS'inv u₀ hu₀ ω hω), ← hGg u₀ hu₀, hαβ, hαβ] at h1
    linear_combination h1
  have hr : r = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    have h2 := hαω _ L.ω₂_mem_lattice
    have hl := legendre_ne_zero L
    have : r * (eta L L.ω₁ * L.ω₂ - eta L L.ω₂ * L.ω₁) = 0 := by
      linear_combination L.ω₂ * h1 - L.ω₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hl
  have hα : α = 0 := by
    have h1 := hαω _ L.ω₁_mem_lattice
    rw [hr, zero_mul, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (ω₁_ne_zero L)
  have hfG : ∀ v ∉ S', f v = β := by
    intro v hv
    have := hGg v hv
    rw [hαβ, hα, zero_mul, zero_add] at this
    simp only [hg_def, hr, zero_mul, sub_zero] at this
    exact this.symm
  refine ⟨β, fun u hu => ?_⟩
  by_cases hua : u - a ∈ L.lattice
  · refine eq_of_eventuallyEq_nhdsNE (F₂ := fun _ => β) (hd u hu).continuousAt continuousAt_const ?_
    filter_upwards [hS' u] with v hv
    exact hfG v hv
  · exact hfG u (fun h => h.elim hu hua)
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.SigmaSign -/
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
open scoped Classical in
 
def sigmaSign (ω : ℂ) : ℂ := if ω / 2 ∈ L.lattice then 1 else -1
lemma sigmaSign_sq (ω : ℂ) : sigmaSign L ω ^ 2 = 1 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_ne_zero (ω : ℂ) : sigmaSign L ω ≠ 0 := by
  unfold sigmaSign; split_ifs <;> norm_num
lemma sigmaSign_of_half_notMem {ω : ℂ} (h : ω / 2 ∉ L.lattice) : sigmaSign L ω = -1 := by
  simp [sigmaSign, h]
lemma sigmaSign_of_half_mem {ω : ℂ} (h : ω / 2 ∈ L.lattice) : sigmaSign L ω = 1 := by
  simp [sigmaSign, h]
 
lemma sigma_add_two_mul {ω' : ℂ} (hω' : ω' ∈ L.lattice)
    (ih : ∀ z, sigma L (z + ω') = sigmaSign L ω' * exp (eta L ω' * (z + ω' / 2)) * sigma L z)
    (z : ℂ) :
    sigma L (z + 2 * ω') = sigmaSign L (2 * ω') * exp (eta L (2 * ω') * (z + 2 * ω' / 2)) *
      sigma L z := by
  have h2 : (2 * ω') / 2 ∈ L.lattice := by simpa using hω'
  rw [sigmaSign_of_half_mem L h2, two_mul ω', eta_add L hω' hω',
    show z + (ω' + ω') = (z + ω') + ω' by ring, ih, ih]
  have hs := sigmaSign_sq L ω'
  have e : exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) =
      exp ((eta L ω' + eta L ω') * (z + (ω' + ω') / 2)) := by
    rw [← exp_add]; ring_nf
  linear_combination (exp (eta L ω' * (z + ω' + ω' / 2)) * exp (eta L ω' * (z + ω' / 2)) *
    sigma L z) * hs + sigma L z * e
 

theorem sigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (z : ℂ) :
    sigma L (z + ω) = sigmaSign L ω * exp (eta L ω * (z + ω / 2)) * sigma L z := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hω
  revert z
  induction h : m.natAbs + n.natAbs using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
  intro z
  by_cases h2 : ((m : ℂ) * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice
  · obtain ⟨m', n', hmn⟩ := mem_lattice.mp h2
    
    have hind := LinearIndependent.pair_iff.mp L.indep ((2 * m' - m : ℤ) : ℝ)
      ((2 * n' - n : ℤ) : ℝ) (by
        simp only [Complex.real_smul]
        push_cast
        linear_combination 2 * hmn)
    have hm : 2 * m' = m := by have := Int.cast_eq_zero.mp hind.1; omega
    have hn : 2 * n' = n := by have := Int.cast_eq_zero.mp hind.2; omega
    by_cases h0 : N = 0
    · have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0 hn0
      simp [sigmaSign]
    · have hlt : m'.natAbs + n'.natAbs < N := by omega
      have ih' := ih _ hlt m' n' (by rw [hmn]; exact h2) rfl
      have e : (m : ℂ) * L.ω₁ + n * L.ω₂ = 2 * ((m' : ℂ) * L.ω₁ + n' * L.ω₂) := by
        rw [← hm, ← hn]; push_cast; ring
      rw [e]
      exact sigma_add_two_mul L (by rw [hmn]; exact h2) ih' z
  · rw [sigmaSign_of_half_notMem L h2, sigma_add_of_half_notMem L hω h2 z]
    ring
 
lemma deriv_sigma_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) :
    deriv (sigma L) ω = sigmaSign L ω * exp (eta L ω * (ω / 2)) := by
  have h1 : HasDerivAt (fun z ↦ sigma L (z + ω)) (deriv (sigma L) (0 + ω)) 0 :=
    (differentiable_sigma L (0 + ω)).hasDerivAt.comp_add_const 0 ω
  have hE : HasDerivAt (fun z ↦ exp (eta L ω * (z + ω / 2)))
      (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).add_const (ω / 2)).const_mul (eta L ω)).cexp
  have h2 := ((hasDerivAt_const (0 : ℂ) (sigmaSign L ω)).mul hE).mul (hasDerivAt_sigma_zero L)
  have h3 : HasDerivAt (fun z ↦ sigma L (z + ω)) (((0 * exp (eta L ω * (0 + ω / 2)) +
      sigmaSign L ω * (exp (eta L ω * (0 + ω / 2)) * (eta L ω * 1))) * sigma L 0 +
      sigmaSign L ω * exp (eta L ω * (0 + ω / 2)) * 1)) 0 := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact sigma_add L hω z
  have := h1.unique h3
  rw [zero_add] at this
  rw [this, sigma_zero, zero_add]
  ring
 
lemma deriv_sigma_ne_zero_of_mem {ω : ℂ} (hω : ω ∈ L.lattice) : deriv (sigma L) ω ≠ 0 := by
  rw [deriv_sigma_of_mem L hω]
  exact mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero _)
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Degree -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma sigma_eq_mul_sigmaProd (u : ℂ) : sigma L u = u * sigmaProd L u := rfl
lemma continuous_sigma : Continuous (sigma L) := (differentiable_sigma L).continuous
lemma continuous_sigmaProd : Continuous (sigmaProd L) := (differentiable_sigmaProd L).continuous
lemma differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘[L] z :=
  L.differentiableOn_weierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
lemma continuousAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘[L] z :=
  (differentiableAt_weierstrassP L hz).continuousAt
lemma continuousAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) : ContinuousAt ℘'[L] z :=
  (differentiableAt_derivWeierstrassP L hz).continuousAt
lemma weierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : ℘[L] (u + ω) = ℘[L] u :=
  L.weierstrassP_add_coe u ⟨ω, hω⟩
lemma derivWeierstrassP_add_mem (u : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    ℘'[L] (u + ω) = ℘'[L] u :=
  L.derivWeierstrassP_add_coe u ⟨ω, hω⟩
 
lemma weierstrassP_eq_except_zero (u : ℂ) : ℘[L] u = L.weierstrassPExcept 0 u + 1 / u ^ 2 := by
  have := L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero, div_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  rw [← this]
 
lemma derivWeierstrassP_eq_except_zero (u : ℂ) : ℘'[L] u = L.derivWeierstrassPExcept 0 u - 2 / u ^ 3 := by
  have := L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ u
  simp only [sub_zero] at this
  rw [this]
  ring
lemma continuousAt_weierstrassPExcept_zero : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  (L.analyticAt_weierstrassPExcept 0).continuousAt
lemma continuousAt_derivWeierstrassPExcept_zero : ContinuousAt (L.derivWeierstrassPExcept 0) 0 :=
  (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
 
lemma sigma_add' {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    sigma L (u + ω) = (sigmaSign L ω * exp (eta L ω * (u + ω / 2))) * sigma L u :=
  sigma_add L hω u
lemma sigmaSign_mul_exp_ne_zero (ω v : ℂ) : sigmaSign L ω * exp v ≠ 0 :=
  mul_ne_zero (sigmaSign_ne_zero L ω) (exp_ne_zero v)
lemma exp_mul_exp_eq {e a b c : ℂ} (h : a + b = 2 * c) :
    exp (e * a) * exp (e * b) = exp (e * c) * exp (e * c) := by
  rw [← exp_add, ← exp_add]
  congr 1
  linear_combination e * h
 
lemma dslope_eq_div {f : ℂ → ℂ} {a u : ℂ} (hu : u ≠ a) :
    dslope f a u = (f u - f a) / (u - a) := by
  rw [dslope_of_ne _ hu, slope_def_field]
 
def degF (z u : ℂ) : ℂ :=
  (℘[L] u - ℘[L] z) * sigma L u ^ 2 / (sigma L (u - z) * sigma L (u + z))
lemma degF_add (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) (u : ℂ) :
    degF L z (u + ω) = degF L z u := by
  unfold degF
  rw [weierstrassP_add_mem L u hω, sigma_add' L hω u, show u + ω - z = (u - z) + ω by ring,
    sigma_add' L hω (u - z), show u + ω + z = (u + z) + ω by ring, sigma_add' L hω (u + z)]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE := exp_mul_exp_eq (e := e) (a := u - z + ω / 2) (b := u + z + ω / 2) (c := u + ω / 2)
    (by ring)
  have hK : s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  rw [show s * exp (e * (u - z + ω / 2)) * sigma L (u - z) *
      (s * exp (e * (u + z + ω / 2)) * sigma L (u + z)) =
      sigma L (u - z) * sigma L (u + z) *
        (s * s * (exp (e * (u - z + ω / 2)) * exp (e * (u + z + ω / 2)))) by ring, hE,
    show (℘[L] u - ℘[L] z) * (s * exp (e * (u + ω / 2)) * sigma L u) ^ 2 =
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 *
        (s * s * (exp (e * (u + ω / 2)) * exp (e * (u + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]
lemma degF_neg (z u : ℂ) : degF L z (-u) = degF L z u := by
  unfold degF
  rw [weierstrassP_neg, sigma_neg, show -u - z = -(u + z) by ring, sigma_neg,
    show -u + z = -(u - z) by ring, sigma_neg]
  ring
 
def degS (z : ℂ) : Set ℂ := {u | u ∈ L.lattice ∨ u - z ∈ L.lattice ∨ u + z ∈ L.lattice}
lemma discr_degS (z : ℂ) : Discr (degS L z) := by
  have h := ((discr_add L 0).union (discr_sub L z)).union (discr_add L z)
  convert h using 1
  ext u
  simp [degS, or_assoc]
lemma degS_add {z u ω : ℂ} (hu : u ∈ degS L z) (hω : ω ∈ L.lattice) : u + ω ∈ degS L z := by
  rcases hu with h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left
    rw [show u + ω - z = (u - z) + ω by ring]; exact add_mem h hω
  · right; right
    rw [show u + ω + z = (u + z) + ω by ring]; exact add_mem h hω
lemma differentiableAt_degF {z x : ℂ} (hx : x ∉ degS L z) : DifferentiableAt ℂ (degF L z) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x + z ∉ L.lattice := fun h => hx (Or.inr (Or.inr h))
  have hP := differentiableAt_weierstrassP L h0
  have hs := differentiable_sigma L
  unfold degF
  refine DifferentiableAt.div ?_ ?_ (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
  · exact (hP.sub_const _).mul ((hs x).pow 2)
  · exact ((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.add_const z))
 
lemma locBdd_degF_zero {z : ℂ} (hz : z ∉ L.lattice) : LocBdd (degF L z) 0 := by
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun u => (1 + u ^ 2 * L.weierstrassPExcept 0 u - u ^ 2 * ℘[L] z) * sigmaProd L u ^ 2 /
    (sigma L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (continuousAt_weierstrassPExcept_zero L))).sub ((continuousAt_id.pow 2).mul
        continuousAt_const)).mul ((continuous_sigmaProd L).continuousAt.pow 2)
    · exact ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hz)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  simp only [g, degF, sigma_eq_mul_sigmaProd L u, weierstrassP_eq_except_zero L u]
  congr 1
  field_simp
  ring
 
lemma locBdd_degF_self {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    LocBdd (degF L z) z := by
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) * sigma L (u + z))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      exact sigma_ne_zero L (by rwa [← two_mul])
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  simp only [g, degF, dslope_eq_div hu, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp
 
lemma locBdd_mul_degF_self_of_two_mul_mem {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    LocBdd (fun u => (u - z) * degF L z u) z := by
  set s := sigmaSign L (2 * z)
  set e := eta L (2 * z)
  set g : ℂ → ℂ := fun u => dslope ℘[L] z u * sigma L u ^ 2 /
    (sigmaProd L (u - z) ^ 2 * (s * exp (e * u)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)).mul
        ((continuous_sigma L).continuousAt.pow 2)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).pow 2).mul (by fun_prop)
    · simp only [sub_self, sigmaProd_zero, one_pow, one_mul]
      exact sigmaSign_mul_exp_ne_zero L _ _
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hσ : sigma L (u + z) = s * exp (e * u) * sigma L (u - z) := by
    have := sigma_add L h2 (u - z)
    rw [show u - z + 2 * z = u + z by ring, show u - z + 2 * z / 2 = u by ring] at this
    exact this
  have hne := sigmaSign_mul_exp_ne_zero L (2 * z) (e * u)
  simp only [g, degF, dslope_eq_div hu, hσ, sigma_eq_mul_sigmaProd L (u - z)]
  field_simp
 

theorem sigma_identity {z : ℂ} (hz : z ∉ L.lattice) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
  have hb : ∀ s ∈ degS L z, s - z ∉ L.lattice → LocBdd (degF L z) s := by
    intro s hs hsz
    rcases hs with h | h | h
    · have := (locBdd_degF_zero L hz).of_periodic (ω := s) (fun u => degF_add L z h u)
      rwa [zero_add] at this
    · exact absurd h hsz
    · have h2 : 2 * z ∉ L.lattice := by
        intro h2
        apply hsz
        have := sub_mem h h2
        rwa [show s + z - 2 * z = s - z by ring] at this
      have h1 := ((locBdd_degF_self L hz h2).of_even (degF_neg L z)).of_periodic (ω := s + z)
        (fun u => degF_add L z h u)
      rwa [show -z + (s + z) = s by ring] at h1
  have ha : LocBdd (fun u => (u - z) * degF L z u) z := by
    by_cases h2 : 2 * z ∈ L.lattice
    · exact locBdd_mul_degF_self_of_two_mul_mem L hz h2
    · exact (LocBdd.of_continuousAt (f := fun u => u - z) (by fun_prop)).mul
        (locBdd_degF_self L hz h2)
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L z (discr_degS L z)
    (fun u hu ω hω => degS_add L hu hω) (fun u _ ω hω => degF_add L z hω u)
    (fun x hx => differentiableAt_degF L hx) hb ha
  have key : ∀ u ∉ L.lattice,
      (℘[L] u - ℘[L] z) * sigma L u ^ 2 = C * (sigma L (u - z) * sigma L (u + z)) := by
    intro u hu
    by_cases hS : u ∈ degS L z
    · rcases hS with h | h | h
      · exact absurd h hu
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L z h
          rwa [show z + (u - z) = u by ring] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
      · have hP : ℘[L] u = ℘[L] z := by
          have := weierstrassP_add_mem L (-z) h
          rwa [show -z + (u + z) = u by ring, weierstrassP_neg] at this
        rw [hP, (sigma_eq_zero_iff L).mpr h]
        ring
    · have h1 : u - z ∉ L.lattice := fun h => hS (Or.inr (Or.inl h))
      have h2 : u + z ∉ L.lattice := fun h => hS (Or.inr (Or.inr h))
      have := hC u hS
      unfold degF at this
      rw [div_eq_iff (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))] at this
      exact this
  refine ⟨C, fun hC0 => ?_, key⟩
  obtain ⟨u, hu, hM⟩ := exists_norm_weierstrassP_gt L ‖℘[L] z‖
  have := key u hu
  rw [hC0, zero_mul, mul_eq_zero] at this
  rcases this with h | h
  · rw [sub_eq_zero.mp h] at hM
    exact lt_irrefl _ hM
  · exact sigma_ne_zero L hu (pow_eq_zero_iff (by norm_num) |>.mp h)
 
theorem weierstrassP_eq_iff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    ℘[L] w = ℘[L] z ↔ w - z ∈ L.lattice ∨ w + z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have := key w hw
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at this
    rcases this with h0 | h0 | h0
    · exact absurd h0 hC
    · exact Or.inl ((sigma_eq_zero_iff L).mp h0)
    · exact Or.inr ((sigma_eq_zero_iff L).mp h0)
  · rintro (h | h)
    · have := weierstrassP_add_mem L z h
      rwa [show z + (w - z) = w by ring] at this
    · have := weierstrassP_add_mem L (-z) h
      rwa [show -z + (w + z) = w by ring, weierstrassP_neg] at this
 
theorem derivWeierstrassP_eq_zero_iff {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ 2 * z ∈ L.lattice := by
  constructor
  · intro h
    obtain ⟨C, hC, key⟩ := sigma_identity L hz
    have hs := differentiable_sigma L
    have hL : HasDerivAt (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2)
        (℘'[L] z * sigma L z ^ 2 + (℘[L] z - ℘[L] z) * (2 * sigma L z ^ 1 * deriv (sigma L) z))
        z := by
      have := ((hasDerivAt_weierstrassP L hz).sub_const (℘[L] z)).mul ((hs z).hasDerivAt.pow 2)
      simpa only [Pi.pow_apply, Pi.mul_apply, sub_self, zero_mul, add_zero] using! this
    have hR : HasDerivAt (fun u => C * (sigma L (u - z) * sigma L (u + z)))
        (C * (deriv (sigma L) (z - z) * 1 * sigma L (z + z) +
          sigma L (z - z) * (deriv (sigma L) (z + z) * 1))) z := by
      have h1 : HasDerivAt (fun u => sigma L (u - z)) (deriv (sigma L) (z - z) * 1) z :=
        (hs (z - z)).hasDerivAt.comp (h := fun u => u - z) z ((hasDerivAt_id' z).sub_const z)
      have h2 : HasDerivAt (fun u => sigma L (u + z)) (deriv (sigma L) (z + z) * 1) z :=
        (hs (z + z)).hasDerivAt.comp (h := fun u => u + z) z ((hasDerivAt_id' z).add_const z)
      exact (h1.mul h2).const_mul C
    have heq : (fun u => (℘[L] u - ℘[L] z) * sigma L u ^ 2) =ᶠ[𝓝 z]
        fun u => C * (sigma L (u - z) * sigma L (u + z)) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      exact key u hu
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    rw [h, sub_self, sub_self, deriv_sigma_zero, sigma_zero] at this
    simp only [zero_mul, add_zero, mul_one, one_mul] at this
    have h0 : sigma L (z + z) = 0 := by
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hC
      · exact h'
    rw [← two_mul] at h0
    exact (sigma_eq_zero_iff L).mp h0
  · intro h
    have := derivWeierstrassP_half L h
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
end LSG.Weierstrass
end
end

/- LSG.Weierstrass.Addition -/
section
open Module Filter Complex Set
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
lemma vieta_three {a b c x₁ x₂ x₃ : ℂ} (h₁ : 4 * x₁ ^ 3 + a * x₁ ^ 2 + b * x₁ + c = 0)
    (h₂ : 4 * x₂ ^ 3 + a * x₂ ^ 2 + b * x₂ + c = 0) (h₃ : 4 * x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ + c = 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : x₁ + x₂ + x₃ = -a / 4 := by
  have q12 : 4 * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) + a * (x₁ + x₂) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h12)
    linear_combination h₁ - h₂
  have q13 : 4 * (x₁ ^ 2 + x₁ * x₃ + x₃ ^ 2) + a * (x₁ + x₃) + b = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h13)
    linear_combination h₁ - h₃
  have : 4 * (x₁ + x₂ + x₃) + a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h23)
    linear_combination q12 - q13
  linear_combination this / 4
section Generic
variable {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
  (hd : z - w ∉ L.lattice) (h1 : 2 * z + w ∉ L.lattice) (h2 : z + 2 * w ∉ L.lattice)
 
def chordSlope (z w : ℂ) : ℂ := (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w)
 
def chordFun (z w t : ℂ) : ℂ :=
  ℘'[L] t - chordSlope L z w * ℘[L] t - (℘'[L] z - chordSlope L z w * ℘[L] z)
 
def addF (z w t : ℂ) : ℂ :=
  chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
 
def addS (z w : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ t - z ∈ L.lattice ∨ t - w ∈ L.lattice ∨ t + (z + w) ∈ L.lattice}
lemma discr_addS (z w : ℂ) : Discr (addS L z w) := by
  have h := (((discr_add L 0).union (discr_sub L z)).union (discr_sub L w)).union
    (discr_add L (z + w))
  convert h using 1
  ext u
  simp [addS, or_assoc]
lemma addS_add {t ω : ℂ} (ht : t ∈ addS L z w) (hω : ω ∈ L.lattice) : t + ω ∈ addS L z w := by
  rcases ht with h | h | h | h
  · exact Or.inl (add_mem h hω)
  · right; left; rw [show t + ω - z = (t - z) + ω by ring]; exact add_mem h hω
  · right; right; left; rw [show t + ω - w = (t - w) + ω by ring]; exact add_mem h hω
  · right; right; right; rw [show t + ω + (z + w) = (t + (z + w)) + ω by ring]; exact add_mem h hω
lemma chordFun_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) :
    chordFun L z w (t + ω) = chordFun L z w t := by
  unfold chordFun
  rw [weierstrassP_add_mem L t hω, derivWeierstrassP_add_mem L t hω]
lemma addF_add (z w t : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : addF L z w (t + ω) = addF L z w t := by
  unfold addF
  rw [chordFun_add L z w t hω, sigma_add' L hω t, show t + ω - z = (t - z) + ω by ring,
    sigma_add' L hω (t - z), show t + ω - w = (t - w) + ω by ring, sigma_add' L hω (t - w),
    show t + ω + (z + w) = (t + (z + w)) + ω by ring, sigma_add' L hω (t + (z + w))]
  set s := sigmaSign L ω
  set e := eta L ω
  have hE : exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
      exp (e * (t + (z + w) + ω / 2)) =
      exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) := by
    simp only [← exp_add]
    congr 1
    ring
  have hK : s * s * s * (exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)) *
      exp (e * (t + ω / 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sigmaSign_ne_zero L ω) (sigmaSign_ne_zero L ω))
      (sigmaSign_ne_zero L ω)) (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
      (exp_ne_zero _))
  rw [show s * exp (e * (t - z + ω / 2)) * sigma L (t - z) *
      (s * exp (e * (t - w + ω / 2)) * sigma L (t - w)) *
      (s * exp (e * (t + (z + w) + ω / 2)) * sigma L (t + (z + w))) =
      sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)) *
        (s * s * s * (exp (e * (t - z + ω / 2)) * exp (e * (t - w + ω / 2)) *
          exp (e * (t + (z + w) + ω / 2)))) by ring, hE,
    show chordFun L z w t * (s * exp (e * (t + ω / 2)) * sigma L t) ^ 3 =
      chordFun L z w t * sigma L t ^ 3 * (s * s * s * (exp (e * (t + ω / 2)) *
        exp (e * (t + ω / 2)) * exp (e * (t + ω / 2)))) by ring,
    mul_div_mul_right _ _ hK]
lemma differentiableAt_chordFun {t : ℂ} (ht : t ∉ L.lattice) :
    DifferentiableAt ℂ (chordFun L z w) t := by
  unfold chordFun
  exact ((differentiableAt_derivWeierstrassP L ht).sub
    ((differentiableAt_weierstrassP L ht).const_mul _)).sub_const _
lemma differentiableAt_addF {x : ℂ} (hx : x ∉ addS L z w) : DifferentiableAt ℂ (addF L z w) x := by
  have h0 : x ∉ L.lattice := fun h => hx (Or.inl h)
  have h1 : x - z ∉ L.lattice := fun h => hx (Or.inr (Or.inl h))
  have h2 : x - w ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inl h)))
  have h3 : x + (z + w) ∉ L.lattice := fun h => hx (Or.inr (Or.inr (Or.inr h)))
  have hs := differentiable_sigma L
  unfold addF
  refine DifferentiableAt.div ?_ ?_
    (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2)) (sigma_ne_zero L h3))
  · exact (differentiableAt_chordFun L h0).mul ((hs x).pow 3)
  · exact (((hs _).comp x (differentiableAt_id.sub_const z)).mul
      ((hs _).comp x (differentiableAt_id.sub_const w))).mul
      ((hs _).comp x (differentiableAt_id.add_const (z + w)))
include hz hw hzw hd in
lemma pdiff_ne : ℘[L] z - ℘[L] w ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_comm] at h
  rcases (weierstrassP_eq_iff L hz hw).mp h with h' | h'
  · exact hd (by simpa using neg_mem h')
  · exact hzw (by rwa [add_comm] at h')
lemma chordFun_self : chordFun L z w z = 0 := by unfold chordFun; ring
include hz hw hzw hd in
lemma chordFun_right : chordFun L z w w = 0 := by
  have := pdiff_ne L hz hw hzw hd
  unfold chordFun chordSlope
  field_simp
  ring
include hz hw hzw in
lemma locBdd_addF_zero : LocBdd (addF L z w) 0 := by
  set m := chordSlope L z w
  set ν := ℘'[L] z - m * ℘[L] z
  have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
  have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => (t ^ 3 * L.derivWeierstrassPExcept 0 t - 2 -
      m * (t ^ 3 * L.weierstrassPExcept 0 t + t) - ν * t ^ 3) * sigmaProd L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g 0 := by
    refine ContinuousAt.div ?_ ?_ ?_
    · refine ContinuousAt.mul ?_ ((continuous_sigmaProd L).continuousAt.pow 3)
      exact ((((continuousAt_id.pow 3).mul (continuousAt_derivWeierstrassPExcept_zero L)).sub
        continuousAt_const).sub (continuousAt_const.mul (((continuousAt_id.pow 3).mul
        (continuousAt_weierstrassPExcept_zero L)).add continuousAt_id))).sub
        (continuousAt_const.mul (continuousAt_id.pow 3))
    · exact (((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [zero_sub, zero_add]
      exact mul_ne_zero (mul_ne_zero (sigma_ne_zero L hz') (sigma_ne_zero L hw'))
        (sigma_ne_zero L hzw)
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [g, addF, chordFun, sigma_eq_mul_sigmaProd L t, weierstrassP_eq_except_zero L t,
    derivWeierstrassP_eq_except_zero L t]
  congr 1
  field_simp
  ring
include hz hd h1 in
lemma locBdd_addF_left : LocBdd (addF L z w) z := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) z t * sigma L t ^ 3 /
    (sigmaProd L (t - z) * sigma L (t - w) * sigma L (t + (z + w)))
  have hc : ContinuousAt g z := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hz)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigmaProd L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, one_mul]
      refine mul_ne_zero (sigma_ne_zero L hd) (sigma_ne_zero L ?_)
      rwa [show z + (z + w) = 2 * z + w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - z ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_self, sub_zero, sigma_eq_mul_sigmaProd L (t - z)]
  field_simp
include hz hw hzw hd h2 in
lemma locBdd_addF_right : LocBdd (addF L z w) w := by
  set g : ℂ → ℂ := fun t => dslope (chordFun L z w) w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigmaProd L (t - w) * sigma L (t + (z + w)))
  have hd' : w - z ∉ L.lattice := fun h => hd (by simpa using neg_mem h)
  have hc : ContinuousAt g w := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (continuousAt_dslope_same.mpr (differentiableAt_chordFun L hw)).mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [sub_self, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L hd') (sigma_ne_zero L ?_)
      rwa [show w + (z + w) = z + 2 * w by ring]
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t - w ≠ 0 := sub_ne_zero.mpr ht
  simp only [g, addF, dslope_eq_div ht, chordFun_right L hz hw hzw hd, sub_zero,
    sigma_eq_mul_sigmaProd L (t - w)]
  field_simp
include hzw h1 h2 in
lemma locBdd_mul_addF_pole : LocBdd (fun t => (t - -(z + w)) * addF L z w t) (-(z + w)) := by
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  set g : ℂ → ℂ := fun t => chordFun L z w t * sigma L t ^ 3 /
    (sigma L (t - z) * sigma L (t - w) * sigmaProd L (t + (z + w)))
  have hc : ContinuousAt g (-(z + w)) := by
    refine ContinuousAt.div ?_ ?_ ?_
    · exact (differentiableAt_chordFun L ha).continuousAt.mul
        ((continuous_sigma L).continuousAt.pow 3)
    · exact (((continuous_sigma L).continuousAt.comp
        (continuousAt_id.sub continuousAt_const)).mul
        ((continuous_sigma L).continuousAt.comp (continuousAt_id.sub continuousAt_const))).mul
        ((continuous_sigmaProd L).continuousAt.comp (continuousAt_id.add continuousAt_const))
    · simp only [neg_add_cancel, sigmaProd_zero, mul_one]
      refine mul_ne_zero (sigma_ne_zero L ?_) (sigma_ne_zero L ?_)
      · intro h; apply h1; have := neg_mem h; rwa [show -(-(z + w) - z) = 2 * z + w by ring] at this
      · intro h; apply h2; have := neg_mem h; rwa [show -(-(z + w) - w) = z + 2 * w by ring] at this
  refine (LocBdd.of_continuousAt hc).congr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t + (z + w) ≠ 0 := by
    intro h; apply ht; simp only [mem_singleton_iff]; linear_combination h
  simp only [g, addF, sub_neg_eq_add, sigma_eq_mul_sigmaProd L (t + (z + w))]
  field_simp
include hz hw hzw hd h1 h2 in
 
lemma chordFun_neg_add : chordFun L z w (-(z + w)) = 0 := by
  have hb : ∀ s ∈ addS L z w, s - -(z + w) ∉ L.lattice → LocBdd (addF L z w) s := by
    intro s hs hsa
    rcases hs with h | h | h | h
    · have := (locBdd_addF_zero L hz hw hzw).of_periodic (ω := s) (fun t => addF_add L z w t h)
      rwa [zero_add] at this
    · have := (locBdd_addF_left L hz hd h1).of_periodic (ω := s - z)
        (fun t => addF_add L z w t h)
      rwa [show z + (s - z) = s by ring] at this
    · have := (locBdd_addF_right L hz hw hzw hd h2).of_periodic (ω := s - w)
        (fun t => addF_add L z w t h)
      rwa [show w + (s - w) = s by ring] at this
    · exact absurd (by rwa [sub_neg_eq_add]) hsa
  obtain ⟨C, hC⟩ := eq_const_of_simple_pole L (-(z + w)) (discr_addS L z w)
    (fun u hu ω hω => addS_add L hu hω) (fun u _ ω hω => addF_add L z w u hω)
    (fun x hx => differentiableAt_addF L hx) hb (locBdd_mul_addF_pole L hzw h1 h2)
  have ha : -(z + w) ∉ L.lattice := fun h => hzw (by simpa using neg_mem h)
  have hs := continuous_sigma L
  have key := eq_of_eventuallyEq_nhdsNE
    (F₁ := fun t => C * (sigma L (t - z) * sigma L (t - w) * sigma L (t + (z + w))))
    (F₂ := fun t => chordFun L z w t * sigma L t ^ 3) (u := -(z + w)) (by fun_prop)
    ((differentiableAt_chordFun L ha).continuousAt.mul (hs.continuousAt.pow 3)) (by
      filter_upwards [discr_addS L z w (-(z + w))] with t ht
      have h1 : t - z ∉ L.lattice := fun h => ht (Or.inr (Or.inl h))
      have h2 : t - w ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have h3 : t + (z + w) ∉ L.lattice := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      have := hC t ht
      unfold addF at this
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero (sigma_ne_zero L h1) (sigma_ne_zero L h2))
        (sigma_ne_zero L h3))] at this
      exact this.symm)
  simp only [neg_add_cancel, sigma_zero, mul_zero] at key
  rcases mul_eq_zero.mp key.symm with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) (sigma_ne_zero L ha)
include hz hw hzw hd h1 h2 in
 
lemma addition_generic :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 ∧
      ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  have hφ := chordFun_neg_add L hz hw hzw hd h1 h2
  have hne := pdiff_ne L hz hw hzw hd
  set m := chordSlope L z w with hm
  set ν := ℘'[L] z - m * ℘[L] z with hν
  unfold chordFun at hφ
  rw [L.derivWeierstrassP_neg, L.weierstrassP_neg] at hφ
  rw [← hm] at hφ
  set x₁ := ℘[L] z
  set x₂ := ℘[L] w
  set x₃ := ℘[L] (z + w)
  have hy₃ : ℘'[L] (z + w) = -(m * x₃ + ν) := by linear_combination -hφ
  have hy₂ : ℘'[L] w = m * x₂ + ν := by
    have : m * (x₁ - x₂) = ℘'[L] z - ℘'[L] w := by
      rw [hm]
      show (℘'[L] z - ℘'[L] w) / (℘[L] z - ℘[L] w) * (℘[L] z - ℘[L] w) = _
      exact div_mul_cancel₀ _ hne
    linear_combination this
  have c₁ := L.derivWeierstrassP_sq z hz
  have c₂ := L.derivWeierstrassP_sq w hw
  have c₃ := L.derivWeierstrassP_sq (z + w) hzw
  have e₁ : 4 * x₁ ^ 3 + (-m ^ 2) * x₁ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₁ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₁
  have e₂ : 4 * x₂ ^ 3 + (-m ^ 2) * x₂ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₂ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₂ + (℘'[L] w + m * x₂ + ν) * hy₂
  have e₃ : 4 * x₃ ^ 3 + (-m ^ 2) * x₃ ^ 2 + (-(L.g₂ + 2 * m * ν)) * x₃ + (-(L.g₃ + ν ^ 2)) = 0 := by
    linear_combination -c₃ + (℘'[L] (z + w) - m * x₃ - ν) * hy₃
  have d₁₂ : x₁ ≠ x₂ := sub_ne_zero.mp hne
  have d₁₃ : x₁ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hz hzw).mp h.symm with h' | h'
    · exact hw (by rwa [show z + w - z = w by ring] at h')
    · exact h1 (by rwa [show z + w + z = 2 * z + w by ring] at h')
  have d₂₃ : x₂ ≠ x₃ := by
    intro h
    rcases (weierstrassP_eq_iff L hw hzw).mp h.symm with h' | h'
    · exact hz (by rwa [show z + w - w = z by ring] at h')
    · exact h2 (by rwa [show z + w + w = z + 2 * w by ring] at h')
  have hsum := vieta_three e₁ e₂ e₃ d₁₂ d₁₃ d₂₃
  refine ⟨by linear_combination hsum, ?_⟩
  rw [hy₃, hν]
  ring
end Generic
 
lemma eventually_generic (z w₀ : ℂ) :
    ∀ᶠ w in 𝓝[≠] w₀, w ∉ L.lattice ∧ z + w ∉ L.lattice ∧ z - w ∉ L.lattice ∧
      2 * z + w ∉ L.lattice ∧ z + 2 * w ∉ L.lattice := by
  filter_upwards [discr_affine L one_ne_zero 0 w₀, discr_affine L one_ne_zero z w₀,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z w₀, discr_affine L one_ne_zero (2 * z) w₀,
    discr_affine L two_ne_zero z w₀] with w h₁ h₂ h₃ h₄ h₅
  simp only [one_mul, add_zero, neg_mul] at h₁ h₂ h₃ h₄ h₅
  refine ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, by rwa [add_comm],
    by rwa [add_comm]⟩
lemma continuousAt_chordSlope {z w : ℂ} (hw : w ∉ L.lattice) (hne : ℘[L] z - ℘[L] w ≠ 0) :
    ContinuousAt (fun v => chordSlope L z v) w := by
  unfold chordSlope
  exact (continuousAt_const.sub (continuousAt_derivWeierstrassP L hw)).div
    (continuousAt_const.sub (continuousAt_weierstrassP L hw)) hne
 
theorem weierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘[L] (z + w) = -℘[L] z - ℘[L] w + chordSlope L z w ^ 2 / 4 := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + chordSlope L z v ^ 2 / 4)
    ((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hw)).add
      (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).pow 2).div_const _)) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).1
 
theorem derivWeierstrassP_add {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hzw : z + w ∉ L.lattice) (hd : z - w ∉ L.lattice) :
    ℘'[L] (z + w) = -chordSlope L z w * (℘[L] (z + w) - ℘[L] z) - ℘'[L] z := by
  refine eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -chordSlope L z v * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    ((continuousAt_derivWeierstrassP L hzw).comp (continuousAt_const.add continuousAt_id))
    (((continuousAt_chordSlope L hw (pdiff_ne L hz hw hzw hd)).neg.mul
      (((continuousAt_weierstrassP L hzw).comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const)).sub continuousAt_const) ?_
  filter_upwards [eventually_generic L z w] with v ⟨h₁, h₂, h₃, h₄, h₅⟩
  exact (addition_generic L hz h₁ h₂ h₃ h₄ h₅).2
 
def tangentSlope (z : ℂ) : ℂ := (6 * ℘[L] z ^ 2 - L.g₂ / 2) / ℘'[L] z
lemma notMem_of_two_mul_notMem {z : ℂ} (h2 : 2 * z ∉ L.lattice) : z ∉ L.lattice :=
  fun h => h2 (by simpa [two_mul] using add_mem h h)
lemma derivWeierstrassP_ne_zero {z : ℂ} (h2 : 2 * z ∉ L.lattice) : ℘'[L] z ≠ 0 := by
  rw [Ne, derivWeierstrassP_eq_zero_iff L (notMem_of_two_mul_notMem L h2)]
  exact h2
 
lemma chordSlope_eq_dslope {z v : ℂ} (hv : v ≠ z) (hne : ℘[L] z - ℘[L] v ≠ 0) :
    chordSlope L z v = dslope ℘'[L] z v / dslope ℘[L] z v := by
  rw [dslope_eq_div hv, dslope_eq_div hv]
  have hv' : v - z ≠ 0 := sub_ne_zero.mpr hv
  have hne' : ℘[L] v - ℘[L] z ≠ 0 := by
    intro h; apply hne; linear_combination -h
  unfold chordSlope
  field_simp
  ring
lemma continuousAt_slope_quot {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ContinuousAt (fun v => dslope ℘'[L] z v / dslope ℘[L] z v) z := by
  have hz := notMem_of_two_mul_notMem L h2
  refine ContinuousAt.div (continuousAt_dslope_same.mpr (differentiableAt_derivWeierstrassP L hz))
    (continuousAt_dslope_same.mpr (differentiableAt_weierstrassP L hz)) ?_
  rw [dslope_same, L.deriv_weierstrassP]
  exact derivWeierstrassP_ne_zero L h2
lemma slope_quot_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    dslope ℘'[L] z z / dslope ℘[L] z z = tangentSlope L z := by
  have hz := notMem_of_two_mul_notMem L h2
  rw [dslope_same, dslope_same, L.deriv_weierstrassP, (hasDerivAt_derivWeierstrassP L hz).deriv]
  rfl
 
lemma eventually_near_self {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ∀ᶠ v in 𝓝[≠] z, v ∉ L.lattice ∧ z + v ∉ L.lattice ∧ z - v ∉ L.lattice ∧ v ≠ z := by
  have hz := notMem_of_two_mul_notMem L h2
  have e1 : ∀ᶠ v in 𝓝 z, v ∉ L.lattice := (isOpen_compl_lattice L).mem_nhds hz
  have e2 : ∀ᶠ v in 𝓝 z, v ∉ {u | 1 * u + z ∈ L.lattice} :=
    (discr_affine L one_ne_zero z).eventually_nhds (by simpa [two_mul] using h2)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
    discr_affine L (neg_ne_zero.mpr one_ne_zero) z z, self_mem_nhdsWithin] with v h₁ h₂ h₃ h₄
  simp only [one_mul, neg_mul] at h₂ h₃
  exact ⟨h₁, by rwa [add_comm], by rwa [neg_add_eq_sub] at h₃, h₄⟩
 
theorem weierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘[L] (2 * z) = -2 * ℘[L] z + tangentSlope L z ^ 2 / 4 := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘[L] (z + v))
    (F₂ := fun v => -℘[L] z - ℘[L] v + (dslope ℘'[L] z v / dslope ℘[L] z v) ^ 2 / 4) (u := z)
    ((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((continuousAt_const.sub (continuousAt_weierstrassP L hz)).add
      (((continuousAt_slope_quot L h2).pow 2).div_const _)) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [weierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]
  ring
 
theorem derivWeierstrassP_two_mul {z : ℂ} (h2 : 2 * z ∉ L.lattice) :
    ℘'[L] (2 * z) = -tangentSlope L z * (℘[L] (2 * z) - ℘[L] z) - ℘'[L] z := by
  have hz := notMem_of_two_mul_notMem L h2
  have h2' : z + z ∉ L.lattice := by rwa [← two_mul]
  have key := eq_of_eventuallyEq_nhdsNE (F₁ := fun v => ℘'[L] (z + v))
    (F₂ := fun v => -(dslope ℘'[L] z v / dslope ℘[L] z v) * (℘[L] (z + v) - ℘[L] z) - ℘'[L] z)
    (u := z)
    ((continuousAt_derivWeierstrassP L h2').comp (continuousAt_const.add continuousAt_id))
    ((((continuousAt_slope_quot L h2).neg.mul
      (((continuousAt_weierstrassP L h2').comp (continuousAt_const.add continuousAt_id)).sub
      continuousAt_const))).sub continuousAt_const) (by
      filter_upwards [eventually_near_self L h2] with v ⟨h₁, h₂, h₃, h₄⟩
      have hne := pdiff_ne L hz h₁ h₂ h₃
      rw [derivWeierstrassP_add L hz h₁ h₂ h₃, chordSlope_eq_dslope L h₄ hne])
  simp only [slope_quot_self L h2] at key
  rw [two_mul, key]
end LSG.Weierstrass
end
end

/- LSG.LemniscateIndep.Symm -/
section
noncomputable section
open Complex PeriodPair
namespace LSG.LemniscateIndep
variable {L : PeriodPair} {a : ℝ}
lemma mem_lattice_sq (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} :
    z ∈ L.lattice ↔ ∃ m n : ℤ, (m : ℂ) * a + n * (I * a) = z := by
  rw [PeriodPair.mem_lattice, h₁, h₂]
lemma I_mul_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    I * z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨-n, m, ?_⟩
  push_cast
  linear_combination (-(n : ℂ) * a) * I_sq
lemma conj_mem (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {z : ℂ} (hz : z ∈ L.lattice) :
    (starRingEnd ℂ) z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := (mem_lattice_sq h₁ h₂).1 hz
  refine (mem_lattice_sq h₁ h₂).2 ⟨m, -n, ?_⟩
  simp only [map_add, map_mul, map_intCast, conj_ofReal, conj_I]
  push_cast
  ring
 
def mulIEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨I * l, I_mul_mem h₁ h₂ l.2⟩
  invFun l := ⟨I * (I * (I * l)), I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ (I_mul_mem h₁ h₂ l.2))⟩
  left_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
  right_inv l := by
    ext; simp only
    linear_combination (I ^ 2 - 1) * (l : ℂ) * I_sq
 
def conjEquiv (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.lattice ≃ L.lattice where
  toFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.2⟩
  invFun l := ⟨(starRingEnd ℂ) l, conj_mem h₁ h₂ l.2⟩
  left_inv l := by ext; simp
  right_inv l := by ext; simp
lemma tsum_mulI (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f (I * l) = ∑' l : L.lattice, f l :=
  (mulIEquiv h₁ h₂).tsum_eq (fun l => f l)
lemma tsum_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (f : ℂ → ℂ) :
    ∑' l : L.lattice, f ((starRingEnd ℂ) l) = ∑' l : L.lattice, f l :=
  (conjEquiv h₁ h₂).tsum_eq (fun l => f l)
 
lemma G_six_eq_zero (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.G 6 = 0 := by
  have h := tsum_mulI h₁ h₂ (fun z => (z ^ 6)⁻¹)
  have hI6 : I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
  simp only [mul_pow, hI6, neg_one_mul, inv_neg, tsum_neg] at h
  have : L.G 6 = -L.G 6 := by rw [PeriodPair.G]; exact h.symm
  linear_combination this / 2
theorem g₃_eq_zero_of_square (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) : L.g₃ = 0 := by
  rw [PeriodPair.g₃, G_six_eq_zero h₁ h₂, mul_zero]
 
lemma weierstrassP_I_mul (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] (I * z) = -℘[L] z := by
  have h := tsum_mulI h₁ h₂ (fun w => 1 / (I * z - w) ^ 2 - 1 / w ^ 2)
  have hpt : ∀ w : ℂ, 1 / (I * z - I * w) ^ 2 - 1 / (I * w) ^ 2 =
      -(1 / (z - w) ^ 2 - 1 / w ^ 2) := by
    intro w
    rw [← mul_sub, mul_pow, mul_pow, I_sq]
    simp only [neg_one_mul, one_div, inv_neg]
    ring
  simp only [hpt, tsum_neg] at h
  change ℘[L] (I * z) = -(∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [h]
  rfl
 
lemma weierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 1 / ((starRingEnd ℂ) z - w) ^ 2 - 1 / w ^ 2)
  change _ = (starRingEnd ℂ) (∑' l : L.lattice, (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
  rw [Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_one, map_pow] at h ⊢
  rw [h]
  rfl
 
lemma derivWeierstrassP_conj (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (z : ℂ) :
    ℘'[L] ((starRingEnd ℂ) z) = (starRingEnd ℂ) (℘'[L] z) := by
  have h := tsum_conj h₁ h₂ (fun w => 2 / ((starRingEnd ℂ) z - w) ^ 3)
  change _ = (starRingEnd ℂ) (-∑' l : L.lattice, 2 / (z - l) ^ 3)
  rw [map_neg, Complex.conj_tsum]
  simp only [map_sub, map_div₀, map_ofNat, map_pow] at h ⊢
  rw [h]
  rfl
 
lemma weierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘[L] (t : ℂ) = ((℘[L] (t : ℂ)).re : ℂ) := by
  have h := weierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
 
lemma derivWeierstrassP_ofReal (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) (t : ℝ) :
    ℘'[L] (t : ℂ) = ((℘'[L] (t : ℂ)).re : ℂ) := by
  have h := derivWeierstrassP_conj h₁ h₂ (t : ℂ)
  rw [conj_ofReal] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm
 
lemma ofReal_notMem (ha : 0 < a) (h₁ : L.ω₁ = a) (h₂ : L.ω₂ = I * a) {t : ℝ} (ht0 : 0 < t)
    (hta : t < a) : (t : ℂ) ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, h⟩ := (mem_lattice_sq h₁ h₂).1 hm
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero,
    I_re, zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, add_im, mul_eq_zero,
    Int.cast_eq_zero] at hre him
  rcases him with hn | hn
  · subst hn
    have h1 : (0 : ℝ) < m := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h2 : (m : ℝ) < 1 := by
      by_contra hc; rw [not_lt] at hc; nlinarith
    have h1' : (0 : ℤ) < m := by exact_mod_cast h1
    have h2' : m < (1 : ℤ) := by exact_mod_cast h2
    omega
  · exact absurd hn ha.ne'
end LSG.LemniscateIndep
end
end

/- LSG.LemniscateIndep.RealLine -/
section
noncomputable section
open Complex PeriodPair Filter Topology Set LSG.Weierstrass
namespace LSG.LemniscateIndep
 
structure Sq (L : PeriodPair) (a : ℝ) : Prop where
  pos : 0 < a
  h₁ : L.ω₁ = a
  h₂ : L.ω₂ = I * a
 
def rP (L : PeriodPair) (t : ℝ) : ℝ := (℘[L] (t : ℂ)).re
 
def rQ (L : PeriodPair) (t : ℝ) : ℝ := (℘'[L] (t : ℂ)).re
 
def rPhi (L : PeriodPair) (t : ℝ) : ℝ := t ^ 2 * (L.weierstrassPExcept 0 (t : ℂ)).re + 1
 
def tau (L : PeriodPair) (a t : ℝ) : ℝ := Real.sqrt (rP L (a / 2)) * t / Real.sqrt (rPhi L t)
variable {L : PeriodPair} {a : ℝ}
namespace Sq
variable (S : Sq L a)
include S
lemma notMem {t : ℝ} (ht0 : 0 < t) (hta : t < a) : (t : ℂ) ∉ L.lattice :=
  ofReal_notMem S.pos S.h₁ S.h₂ ht0 hta
lemma P_ofReal (t : ℝ) : ℘[L] (t : ℂ) = (rP L t : ℂ) := weierstrassP_ofReal S.h₁ S.h₂ t
lemma Q_ofReal (t : ℝ) : ℘'[L] (t : ℂ) = (rQ L t : ℂ) := derivWeierstrassP_ofReal S.h₁ S.h₂ t
lemma hasDerivAt_rP {t : ℝ} (ht0 : 0 < t) (hta : t < a) : HasDerivAt (rP L) (rQ L t) t :=
  (hasDerivAt_weierstrassP L (S.notMem ht0 hta)).real_of_complex
lemma half_eq : L.ω₁ / 2 = ((a / 2 : ℝ) : ℂ) := by rw [S.h₁]; push_cast; ring
lemma rP_half_ne_zero : rP L (a / 2) ≠ 0 := by
  intro he
  have hP : ℘[L] (L.ω₁ / 2) = 0 := by rw [S.half_eq, S.P_ofReal, he, ofReal_zero]
  have hI : ℘[L] (L.ω₂ / 2) = 0 := by
    rw [show L.ω₂ / 2 = I * (L.ω₁ / 2) by rw [S.h₁, S.h₂]; ring, weierstrassP_I_mul S.h₁ S.h₂,
      hP, neg_zero]
  rcases (weierstrassP_eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1
    (hI.trans hP.symm) with h | h
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := -1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h using 1; push_cast; ring)
    exact absurd this.1 (by norm_num)
 
lemma g₂_eq : L.g₂ = 4 * (rP L (a / 2) : ℂ) ^ 2 := by
  have hc := weierstrassP_half_cubic L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  rw [g₃_eq_zero_of_square S.h₁ S.h₂, S.half_eq, S.P_ofReal] at hc
  have h0 : (rP L (a / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 S.rP_half_ne_zero
  have : (rP L (a / 2) : ℂ) * (4 * (rP L (a / 2) : ℂ) ^ 2 - L.g₂) = 0 := by
    linear_combination hc
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)).symm
lemma relation {t : ℝ} (ht0 : 0 < t) (hta : t < a) :
    rQ L t ^ 2 = 4 * rP L t ^ 3 - 4 * rP L (a / 2) ^ 2 * rP L t := by
  have h := L.derivWeierstrassP_sq (t : ℂ) (S.notMem ht0 hta)
  rw [S.P_ofReal, S.Q_ofReal, S.g₂_eq, g₃_eq_zero_of_square S.h₁ S.h₂, sub_zero] at h
  exact_mod_cast h
lemma rQ_ne_zero {t : ℝ} (ht0 : 0 < t) (hta : t < a / 2) : rQ L t ≠ 0 := by
  have h := derivWeierstrassP_ne_zero L (z := (t : ℂ)) (by
    rw [show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring]
    exact S.notMem (by linarith) (by linarith))
  rw [S.Q_ofReal] at h
  exact_mod_cast h
end Sq
lemma rPhi_eq {t : ℝ} (ht : t ≠ 0) : rPhi L t = t ^ 2 * rP L t := by
  have h := congrArg Complex.re (weierstrassP_eq_except_zero L (t : ℂ))
  rw [show (1 : ℂ) / (t : ℂ) ^ 2 = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; ring, add_re,
    ofReal_re] at h
  rw [rPhi, rP, h]
  field_simp
lemma continuousAt_rPhi {t : ℝ} (h : (t : ℂ) ∉ (L.lattice : Set ℂ) \ {0}) :
    ContinuousAt (rPhi L) t := by
  have hw : ContinuousAt (fun s : ℝ => L.weierstrassPExcept 0 (s : ℂ)) t :=
    (L.analyticOnNhd_weierstrassPExcept 0 _ h).continuousAt.comp continuous_ofReal.continuousAt
  exact ((continuousAt_id.pow 2).mul (continuous_re.continuousAt.comp hw)).add continuousAt_const
namespace Sq
variable (S : Sq L a)
include S
lemma exists_large : ∃ t₀ ∈ Ioo 0 (a / 2), |rP L (a / 2)| < rP L t₀ := by
  have h0 : rPhi L 0 = 1 := by simp [rPhi]
  have hφ : Tendsto (rPhi L) (𝓝[>] 0) (𝓝 1) := by
    have := (continuousAt_rPhi (L := L) (t := 0) (by simp)).tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ => (t⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hprod := hφ.pos_mul_atTop one_pos hinv
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (a / 2) := Ioo_mem_nhdsGT (half_pos S.pos)
  obtain ⟨t, ht, hgt⟩ := (hev1.and (hprod.eventually_gt_atTop |rP L (a / 2)|)).exists
  refine ⟨t, ht, ?_⟩
  rw [rPhi_eq ht.1.ne'] at hgt
  have : t ^ 2 * rP L t * (t⁻¹) ^ 2 = rP L t := by
    have := ht.1.ne'; field_simp
  linarith
lemma abs_lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : |rP L (a / 2)| < rP L t := by
  obtain ⟨t₀, ht₀, hgt⟩ := S.exists_large
  by_contra hle
  rw [not_lt] at hle
  have hsub : uIcc t t₀ ⊆ Ioo 0 (a / 2) := ordConnected_Ioo.uIcc_subset ht ht₀
  have hcont : ContinuousOn (rP L) (uIcc t t₀) := fun x hx =>
    (S.hasDerivAt_rP (hsub hx).1 (by linarith [(hsub hx).2, S.pos])).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hPc⟩ := intermediate_value_uIcc hcont (mem_uIcc.2 (Or.inl ⟨hle, hgt.le⟩))
  have hrel := S.relation (hsub hc).1 (by linarith [(hsub hc).2, S.pos])
  rw [hPc] at hrel
  have h3 : |rP L (a / 2)| ^ 3 = |rP L (a / 2)| ^ 2 * |rP L (a / 2)| := pow_succ _ 2
  have : rQ L c ^ 2 = 0 := by rw [hrel, h3, sq_abs]; ring
  exact S.rQ_ne_zero (hsub hc).1 (hsub hc).2 (pow_eq_zero_iff two_ne_zero |>.1 this)
lemma rP_half_pos : 0 < rP L (a / 2) := by
  have hcont : ContinuousAt (rP L) (a / 2) :=
    (S.hasDerivAt_rP (half_pos S.pos) (half_lt_self S.pos)).continuousAt
  have hle : |rP L (a / 2)| ≤ rP L (a / 2) := by
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (a / 2)))) ?_
    filter_upwards [Ioo_mem_nhdsLT (half_pos S.pos)] with t ht using (S.abs_lt_rP ht).le
  exact lt_of_le_of_ne ((abs_nonneg _).trans hle) (Ne.symm S.rP_half_ne_zero)
lemma lt_rP {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : rP L (a / 2) < rP L t :=
  (le_abs_self _).trans_lt (S.abs_lt_rP ht)
lemma le_rP {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) : rP L (a / 2) ≤ rP L t := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · rw [h]
  · exact (S.lt_rP ⟨ht.1, h⟩).le
lemma rPhi_pos {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : 0 < rPhi L t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp [rPhi]
  · rw [rPhi_eq h.ne']
    exact mul_pos (pow_pos h 2) (S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩))
lemma tau_eq {t : ℝ} (ht : t ∈ Ioc 0 (a / 2)) :
    tau L a t = Real.sqrt (rP L (a / 2)) / Real.sqrt (rP L t) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ht)
  rw [tau, rPhi_eq ht.1.ne', Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1.le]
  have := Real.sqrt_pos.2 hP
  have := ht.1.ne'
  field_simp
omit S in
lemma tau_zero : tau L a 0 = 0 := by simp [tau]
lemma tau_half : tau L a (a / 2) = 1 := by
  rw [S.tau_eq ⟨half_pos S.pos, le_rfl⟩]
  exact div_self (Real.sqrt_pos.2 S.rP_half_pos).ne'
lemma tau_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 (a / 2)) : tau L a t ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; rw [tau_zero]; exact ⟨le_rfl, zero_le_one⟩
  · rw [S.tau_eq ⟨h, ht.2⟩]
    have hP : 0 < rP L t := S.rP_half_pos.trans_le (S.le_rP ⟨h, ht.2⟩)
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (Real.sqrt_pos.2 hP)]
    exact Real.sqrt_le_sqrt (S.le_rP ⟨h, ht.2⟩)
lemma tau_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : tau L a t ∈ Ioo 0 1 := by
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩]
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  refine ⟨div_pos (Real.sqrt_pos.2 S.rP_half_pos) (Real.sqrt_pos.2 hP), ?_⟩
  rw [div_lt_one (Real.sqrt_pos.2 hP)]
  exact Real.sqrt_lt_sqrt S.rP_half_pos.le (S.lt_rP ht)
lemma continuousOn_tau : ContinuousOn (tau L a) (Icc 0 (a / 2)) := by
  have hφ : ContinuousOn (rPhi L) (Icc 0 (a / 2)) := by
    intro t ht
    refine (continuousAt_rPhi ?_).continuousWithinAt
    rintro ⟨hm, hne⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact hne (by simp)
    · exact S.notMem h (by linarith [ht.2, S.pos]) hm
  exact (continuousOn_const.mul continuousOn_id).div hφ.sqrt
    (fun t ht => (Real.sqrt_pos.2 (S.rPhi_pos ht)).ne')
 
def dtau (L : PeriodPair) (a t : ℝ) : ℝ :=
  (0 * Real.sqrt (rP L t) - Real.sqrt (rP L (a / 2)) * (rQ L t / (2 * Real.sqrt (rP L t)))) /
    Real.sqrt (rP L t) ^ 2
lemma hasDerivAt_tau {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) : HasDerivAt (tau L a) (dtau L a t) t := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hs := (S.hasDerivAt_rP ht.1 (by linarith [ht.2, S.pos])).sqrt hP.ne'
  have hd := (hasDerivAt_const t (Real.sqrt (rP L (a / 2)))).div hs (Real.sqrt_pos.2 hP).ne'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using S.tau_eq ⟨hs.1, hs.2.le⟩
lemma deriv_sq {t : ℝ} (ht : t ∈ Ioo 0 (a / 2)) :
    (lemInt (tau L a t) * dtau L a t) ^ 2 = rP L (a / 2) := by
  have hP : 0 < rP L t := S.rP_half_pos.trans (S.lt_rP ht)
  have hτ := S.tau_mem_Ioo ht
  have hrel := S.relation ht.1 (by linarith [ht.2, S.pos])
  rw [S.tau_eq ⟨ht.1, ht.2.le⟩] at hτ ⊢
  set r := Real.sqrt (rP L (a / 2)) with hr
  set s := Real.sqrt (rP L t) with hs
  have hr0 : 0 < r := Real.sqrt_pos.2 S.rP_half_pos
  have hs0 : 0 < s := Real.sqrt_pos.2 hP
  have hr2 : r ^ 2 = rP L (a / 2) := Real.sq_sqrt S.rP_half_pos.le
  have hs2 : s ^ 2 = rP L t := Real.sq_sqrt hP.le
  have h4 : (r / s) ^ 4 < 1 := pow_lt_one₀ hτ.1.le hτ.2 (by norm_num)
  set u := Real.sqrt (1 - (r / s) ^ 4) with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hu2 : u ^ 2 = 1 - (r / s) ^ 4 := Real.sq_sqrt (by linarith)
  have hQ : rQ L t ^ 2 = 4 * s ^ 6 - 4 * r ^ 4 * s ^ 2 := by
    rw [hrel, ← hs2, ← hr2]; ring
  have hX : (dtau L a t) ^ 2 = r ^ 2 * u ^ 2 := by
    rw [dtau, ← hr, ← hs, hu2, div_pow]
    field_simp
    linear_combination r ^ 2 * hQ
  rw [lemInt, ← hu, mul_pow, hX, ← hr2]
  field_simp
 
theorem rP_half_eq : rP L (a / 2) = (varpi / a) ^ 2 := by
  have ha := S.pos
  have hGc : ContinuousOn (fun t => lemF (tau L a t)) (Icc 0 (a / 2)) :=
    continuousOn_lemF.comp S.continuousOn_tau (fun t ht => S.tau_mem_Icc ht)
  have hGd : ∀ x ∈ Ioo 0 (a / 2),
      HasDerivAt (fun t => lemF (tau L a t)) (lemInt (tau L a x) * dtau L a x) x :=
    fun x hx => (hasDerivAt_lemF (S.tau_mem_Ioo hx)).comp x (S.hasDerivAt_tau hx)
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos ha) hGc hGd
  rw [S.tau_half, tau_zero, lemF_one, lemF_zero] at hcd
  have hsl : (varpi / 2 - 0) / (a / 2 - 0) = varpi / a := by
    rw [sub_zero, sub_zero]; field_simp
  rw [← S.deriv_sq hc, hcd, hsl]
 
theorem g₂_eq_of_square : L.g₂ = 4 * ((varpi / a : ℝ) : ℂ) ^ 4 := by
  rw [S.g₂_eq, S.rP_half_eq]; push_cast; ring
end Sq
end LSG.LemniscateIndep
end
end

/- LSG.Weierstrass.Dictionary -/
section
open Module Filter Complex Set WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
 
def curve : WeierstrassCurve ℂ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -L.g₂ / 4, a₆ := -L.g₃ / 4 }
 
abbrev curveA : WeierstrassCurve.Affine ℂ := (curve L).toAffine
lemma curve_Δ : (curve L).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, curve]
  ring
lemma half_comb_notMem {a b : ℤ} (h : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)) :
    ((a : ℂ) * L.ω₁ + b * L.ω₂) / 2 ∉ L.lattice := by
  intro hm
  obtain ⟨m, n, hmn⟩ := mem_lattice.mp hm
  have := int_coords_eq L (a := 2 * m) (b := 2 * n) (c := a) (d := b)
    (by push_cast; linear_combination 2 * hmn)
  exact h ⟨⟨m, by omega⟩, ⟨n, by omega⟩⟩
 
theorem discr_ne_zero : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  have hn : ∀ a b : ℤ, ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) →
      ((a : ℂ) * L.ω₁ + b * L.ω₂) / 2 ∉ L.lattice := fun a b h => half_comb_notMem L h
  have h1 : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have h2 : L.ω₂ / 2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have h3 : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
    have := hn 1 1 (by omega); push_cast at this; simpa using this
  set e₁ := ℘[L] (L.ω₁ / 2)
  set e₂ := ℘[L] (L.ω₂ / 2)
  set e₃ := ℘[L] ((L.ω₁ + L.ω₂) / 2)
  have c₁ := weierstrassP_half_cubic L L.ω₁_mem_lattice h1
  have c₂ := weierstrassP_half_cubic L L.ω₂_mem_lattice h2
  have c₃ := weierstrassP_half_cubic L (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice) h3
  have d₁₂ : e₁ ≠ e₂ := by
    intro h
    rcases (weierstrassP_eq_iff L h2 h1).mp h with h' | h'
    · exact hn 1 (-1) (by omega) (by push_cast; rw [show (1 * L.ω₁ + -1 * L.ω₂) / 2 =
        L.ω₁ / 2 - L.ω₂ / 2 by ring]; exact h')
    · exact hn 1 1 (by omega) (by push_cast; rw [show (1 * L.ω₁ + 1 * L.ω₂) / 2 =
        L.ω₁ / 2 + L.ω₂ / 2 by ring]; exact h')
  have d₁₃ : e₁ ≠ e₃ := by
    intro h
    rcases (weierstrassP_eq_iff L h3 h1).mp h with h' | h'
    · exact hn 0 (-1) (by omega) (by push_cast; rw [show (0 * L.ω₁ + -1 * L.ω₂) / 2 =
        L.ω₁ / 2 - (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
    · exact hn 2 1 (by omega) (by push_cast; rw [show (2 * L.ω₁ + 1 * L.ω₂) / 2 =
        L.ω₁ / 2 + (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
  have d₂₃ : e₂ ≠ e₃ := by
    intro h
    rcases (weierstrassP_eq_iff L h3 h2).mp h with h' | h'
    · exact hn (-1) 0 (by omega) (by push_cast; rw [show (-1 * L.ω₁ + 0 * L.ω₂) / 2 =
        L.ω₂ / 2 - (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
    · exact hn 1 2 (by omega) (by push_cast; rw [show (1 * L.ω₁ + 2 * L.ω₂) / 2 =
        L.ω₂ / 2 + (L.ω₁ + L.ω₂) / 2 by ring]; exact h')
  have hs := vieta_three (a := 0) (b := -L.g₂) (c := -L.g₃) (by linear_combination c₁)
    (by linear_combination c₂) (by linear_combination c₃) d₁₂ d₁₃ d₂₃
  have hg₂ : L.g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - L.g₂) = 0 := by
      linear_combination c₁ - c₂
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) d₁₂
    · linear_combination -h
  have hg₃ : L.g₃ = 4 * e₁ ^ 3 - L.g₂ * e₁ := by linear_combination -c₁
  have he₃ : e₃ = -e₁ - e₂ := by linear_combination hs
  have key : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 =
      16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
    rw [hg₃, hg₂, he₃]
    ring
  rw [key]
  have : (e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr d₁₂) (sub_ne_zero.mpr d₁₃)) (sub_ne_zero.mpr d₂₃)
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
lemma curve_Δ_ne_zero : (curveA L).Δ ≠ 0 := by
  rw [show (curveA L).Δ = (curve L).Δ from rfl, curve_Δ]
  exact discr_ne_zero L
lemma equation_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    (curveA L).Equation (℘[L] z) (℘'[L] z / 2) := by
  rw [equation_iff]
  have := L.derivWeierstrassP_sq z hz
  simp only [curveA, curve]
  linear_combination this / 4
lemma nonsingular_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    (curveA L).Nonsingular (℘[L] z) (℘'[L] z / 2) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne_zero L)).mp (equation_weierstrassP L hz)
open Classical in
 
def expE (z : ℂ) : (curveA L).Point :=
  if h : z ∈ L.lattice then 0 else .some _ _ (nonsingular_weierstrassP L h)
lemma expE_of_mem {z : ℂ} (h : z ∈ L.lattice) : expE L z = 0 := by
  simp [expE, h]
lemma expE_of_notMem {z : ℂ} (h : z ∉ L.lattice) :
    expE L z = .some _ _ (nonsingular_weierstrassP L h) := by
  simp [expE, h]
lemma some_eq_some {x y x' y' : ℂ} {h : (curveA L).Nonsingular x y}
    {h' : (curveA L).Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy; rfl
lemma expE_zero : expE L 0 = 0 := expE_of_mem L L.lattice.zero_mem
 
lemma expE_add_mem (z : ℂ) {ω : ℂ} (hω : ω ∈ L.lattice) : expE L (z + ω) = expE L z := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, expE_of_mem L (add_mem hz hω)]
  · have hz' : z + ω ∉ L.lattice := add_notMem_lattice L hz hω
    rw [expE_of_notMem L hz, expE_of_notMem L hz']
    exact some_eq_some L (weierstrassP_add_mem L z hω) (by rw [derivWeierstrassP_add_mem L z hω])
lemma expE_neg (z : ℂ) : expE L (-z) = -expE L z := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, expE_of_mem L (neg_mem hz), Point.neg_zero]
  · have hz' : -z ∉ L.lattice := fun h => hz (by simpa using neg_mem h)
    rw [expE_of_notMem L hz, expE_of_notMem L hz', Point.neg_some]
    refine some_eq_some L (L.weierstrassP_neg z) ?_
    rw [L.derivWeierstrassP_neg, negY]
    simp [curveA, curve]
    ring
 
theorem expE_add (z w : ℂ) : expE L (z + w) = expE L z + expE L w := by
  by_cases hz : z ∈ L.lattice
  · rw [expE_of_mem L hz, zero_add, add_comm, expE_add_mem L w hz]
  by_cases hw : w ∈ L.lattice
  · rw [expE_of_mem L hw, add_zero, expE_add_mem L z hw]
  rw [expE_of_notMem L hz, expE_of_notMem L hw]
  by_cases hzw : z + w ∈ L.lattice
  · 
    rw [expE_of_mem L hzw]
    have hP : ℘[L] z = ℘[L] w := (weierstrassP_eq_iff L hw hz).mpr (Or.inr hzw)
    have hP' : ℘'[L] z = -℘'[L] w := by
      have := derivWeierstrassP_add_mem L (-w) hzw
      rw [show -w + (z + w) = z by ring, L.derivWeierstrassP_neg] at this
      exact this
    refine (Point.add_of_Y_eq hP ?_).symm
    rw [negY, hP']
    simp [curveA, curve]
    ring
  rw [expE_of_notMem L hzw]
  by_cases hd : z - w ∈ L.lattice
  · 
    have hP : ℘[L] z = ℘[L] w := (weierstrassP_eq_iff L hw hz).mpr (Or.inl hd)
    have hP' : ℘'[L] z = ℘'[L] w := by
      have := derivWeierstrassP_add_mem L w hd
      rwa [show w + (z - w) = z by ring] at this
    have h2 : 2 * z ∉ L.lattice := by
      intro h
      apply hzw
      have := sub_mem h hd
      rwa [show 2 * z - (z - w) = z + w by ring] at this
    have hne := derivWeierstrassP_ne_zero L h2
    have hy : ℘'[L] z / 2 ≠ (curveA L).negY (℘[L] w) (℘'[L] w / 2) := by
      rw [negY, ← hP']
      simp only [curveA, curve, zero_mul, sub_zero]
      intro h
      apply hne
      linear_combination h
    rw [Point.add_of_Y_ne hy]
    have hzw' : z + w = 2 * z + (w - z) := by ring
    have hwz : w - z ∈ L.lattice := by simpa using neg_mem hd
    have hsl : (curveA L).slope (℘[L] z) (℘[L] w) (℘'[L] z / 2) (℘'[L] w / 2) =
        tangentSlope L z / 2 := by
      rw [slope_of_Y_ne hP hy, negY]
      simp only [curveA, curve, zero_mul, sub_zero, mul_zero, add_zero]
      unfold tangentSlope
      field_simp
      ring
    have hx : ℘[L] (z + w) = ℘[L] (2 * z) := by rw [hzw', weierstrassP_add_mem L _ hwz]
    have hy' : ℘'[L] (z + w) = ℘'[L] (2 * z) := by rw [hzw', derivWeierstrassP_add_mem L _ hwz]
    have hdx := weierstrassP_two_mul L h2
    have hdy := derivWeierstrassP_two_mul L h2
    refine some_eq_some L ?_ ?_
    · rw [addX, hsl, hx, hdx, ← hP]
      simp only [curveA, curve]
      ring
    · rw [addY, negAddY, addX, negY, hsl, hy', hdy, hdx, ← hP]
      simp only [curveA, curve]
      ring
  · 
    have hdw : z - w ∉ L.lattice := hd
    have hne := pdiff_ne L hz hw hzw hdw
    have hx : ℘[L] z ≠ ℘[L] w := sub_ne_zero.mp hne
    rw [Point.add_of_X_ne hx]
    have hsl : (curveA L).slope (℘[L] z) (℘[L] w) (℘'[L] z / 2) (℘'[L] w / 2) =
        chordSlope L z w / 2 := by
      rw [slope_of_X_ne hx]
      unfold chordSlope
      field_simp
    have hax := weierstrassP_add L hz hw hzw hdw
    have hay := derivWeierstrassP_add L hz hw hzw hdw
    refine some_eq_some L ?_ ?_
    · rw [addX, hsl, hax]
      simp only [curveA, curve]
      ring
    · rw [addY, negAddY, addX, negY, hsl, hay, hax]
      simp only [curveA, curve]
      ring
 
def expHom : ℂ →+ (curveA L).Point where
  toFun := expE L
  map_zero' := expE_zero L
  map_add' := expE_add L
@[simp] lemma expHom_apply (z : ℂ) : expHom L z = expE L z := rfl
lemma expE_intCast_mul (n : ℤ) (z : ℂ) : expE L (n * z) = n • expE L z := by
  rw [← expHom_apply, ← zsmul_eq_mul, map_zsmul, expHom_apply]
section Rational
variable (K : Subfield ℂ) (h₂ : L.g₂ ∈ K)
end Rational
end LSG.Weierstrass
end
end

/- TunnellCMModelUnit -/
section
namespace TunnellCMModelUnit
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsLocalRing NumberField TunnellCMLocalUnit TunnellCMUnitCriterion
open scoped NumberField
variable {F : Type*} [Field F] {W : WeierstrassCurve F}
def X : W.toAffine.Point → F
  | .zero => 0
  | .some x _ _ => x
def Y : W.toAffine.Point → F
  | .zero => 0
  | .some _ y _ => y
theorem nonsingular (P : W.toAffine.Point) (h : P ≠ 0) : W.toAffine.Nonsingular (X P) (Y P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hp => exact hp
theorem coords (P : W.toAffine.Point) (h : P ≠ 0) :
    Point.some (X P) (Y P) (nonsingular P h) = P := by
  cases P with
  | zero => exact (h rfl).elim
  | some => rfl
variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [CharZero K]
  [Algebra R K] [IsFractionRing R K] {v : HeightOneSpectrum R}
end TunnellCMModelUnit
end

/- TunnellCMGlobalModelUnit -/
section
namespace TunnellCMGlobalModelUnit
open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open IsLocalRing NumberField TunnellCMModelUnit TunnellCMUnitCriterion
open scoped NumberField
variable {F : Type*} [Field F] (W : WeierstrassCurve F) (L : Type*) [Field L] [Algebra F L]
  [DecidableEq F] [DecidableEq L]
theorem base_self : W.baseChange F = W := by
  change W.map (algebraMap F F) = W
  rw [Algebra.algebraMap_self,W.map_id]
noncomputable def pointMap : W.toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  (Point.map (W' := W.toAffine) (Algebra.ofId F L)).comp
    (Point.equivOfEq (base_self W).symm).toAddMonoidHom
theorem pointMap_inj : Function.Injective (pointMap W L) :=
  (Point.map_injective _).comp (Point.equivOfEq _).injective
theorem x_map (P : W.toAffine.Point) :
    X (pointMap W L P) = algebraMap F L (X P) := by
  cases P with
  | zero => change X (pointMap W L 0) = algebraMap F L 0; rw [map_zero,map_zero]; rfl
  | some x y h =>
    simp only [pointMap,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Point.equivOfEq_some,Point.map_some]
    rfl
variable {K : Type*} [Field K] [NumberField K]
end TunnellCMGlobalModelUnit
end

/- TunnellCoates -/
section
namespace TunnellCoates
open WeierstrassCurve WeierstrassCurve.Affine
def E {K : Type*} [CommRing K] (n : K) : WeierstrassCurve K := ⟨0,0,0,-n^2,0⟩

/-- The affine equation used in @ysanatomic's merged base-coefficients proof #1485. -/
lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (E n).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff, E, sub_eq_add_neg]

end TunnellCoates
end

/- TunnellCMAbsoluteUnit -/
section
namespace TunnellCMAbsoluteUnit
open WeierstrassCurve WeierstrassCurve.Affine NumberField TunnellCoates
open TunnellCMModelUnit TunnellCMGlobalModelUnit TunnellCMGoodDescent
open scoped NumberField
noncomputable section
variable (F B : Type*) [Field F] [Field B] [Algebra F B] [DecidableEq F] [DecidableEq B]
lemma eq_E (n : ℕ) : (E (n:F)).baseChange B = E (n:B) := by
  ext <;> simp [WeierstrassCurve.baseChange,E]
def mapPoint (n : ℕ) : (E (n:F)).toAffine.Point →+ (E (n:B)).toAffine.Point :=
  (Point.equivOfEq (eq_E F B n)).toAddMonoidHom.comp (pointMap (E (n:F)) B)
lemma mapPoint_injective (n : ℕ) : Function.Injective (mapPoint F B n) :=
  (Point.equivOfEq _).injective.comp (pointMap_inj _ B)
lemma x_equality {W W' : WeierstrassCurve B} (h : W=W') (P : W.toAffine.Point) :
    X (Point.equivOfEq h P) = X P := by subst W'; rfl
lemma x_point (n : ℕ) (P : (E (n:F)).toAffine.Point) :
    X (mapPoint F B n P) = algebraMap F B (X P) := by
  exact (x_equality B _ _).trans (x_map _ B P)
variable {B} [CharZero B] (K : IntermediateField ℚ B) [DecidableEq K]
lemma lift_point (n : ℕ) (P : (E (n:B)).toAffine.Point) (hx : X P ∈ K) (hy : Y P ∈ K) :
    ∃ P' : (E (n:K)).toAffine.Point, mapPoint K B n P'=P := by
  cases P with
  | zero => exact ⟨0,map_zero _⟩
  | some x y hh =>
    let u : K := ⟨x,hx⟩
    let v : K := ⟨y,hy⟩
    have he := eq_E K B n
    have h : (E (n:K)).toAffine.Nonsingular u v := by
      apply ((E (n:K)).toAffine.map_nonsingular (f := algebraMap K B) (algebraMap K B).injective u v).mp
      change ((E (n:K)).baseChange B).toAffine.Nonsingular x y
      rw [he]; exact hh
    refine ⟨.some u v h,?_⟩
    simp only [mapPoint,pointMap,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      Point.equivOfEq_some,Point.map_some]
    rfl
def coordinateSet {B : Type*} [Field B] [DecidableEq B] {W : WeierstrassCurve B} {ι : Type*}
    [Fintype ι] (P : ι → W.toAffine.Point) : Finset B :=
  Finset.univ.image (fun i => X (P i)) ∪ Finset.univ.image (fun i => Y (P i))
end
end TunnellCMAbsoluteUnit
end

/- TunnellGaussian -/
section
namespace TunnellGaussian
open GaussianInt
def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1
lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega
lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]
lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring
lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide
lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, Primary w ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, Primary w ∧ Associated w v := by
    by_cases hs : (v.re + v.im) % 4 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hi,hs⟩, Associated.refl _⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · change (-v.im)%2 = 0 ∧ (-v.re + -v.im)%4 = 1
        omega
      · simpa using associated_mul_unit_left v (-1) (isUnit_neg.mpr isUnit_one)
  by_cases he : z.im % 2 = 0
  · exact orient _ he (by omega)
  · let i : GaussianInt := ⟨0,1⟩
    have hu : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) i).mp (by decide)
    obtain ⟨w,hw,hwz⟩ := orient (z*i)
      (by change (z.re * 1 + z.im * 0)%2 = 0; omega)
      (by change (z.re * 0 + -1*z.im*1)%2 = 1; omega)
    exact ⟨w,hw,hwz.trans (associated_mul_unit_left z i hu)⟩
end TunnellGaussian
end

/- TunnellGaussianHecke -/
section
namespace TunnellGaussian
open GaussianInt Finset
lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm
lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))
end TunnellGaussian
end

/- TunnellCMLComplete -/
section
namespace TunnellSplit
open Finset
open scoped ComplexConjugate
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
end TunnellSplit
namespace TunnellInert
open Finset Polynomial
end TunnellInert
namespace TunnellSplitMass
open Finset TunnellGaussian
end TunnellSplitMass
namespace TunnellJacobiFiniteBridge
open Polynomial Finset
end TunnellJacobiFiniteBridge
namespace TunnellEtaLattice
open Finset TunnellGaussian
end TunnellEtaLattice
namespace TunnellQBin
open Polynomial Finset
variable {R : Type*} [CommRing R]
end TunnellQBin
namespace TunnellBalanced
open Finset
variable {K : Type*} [Field K]
end TunnellBalanced
namespace TunnellCubicFinite
open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C
end TunnellCubicFinite
namespace TunnellCubicFinite
open Polynomial Finset TunnellQBin
end TunnellCubicFinite
namespace TunnellTruncated
open TunnellQBin Polynomial Finset
variable {R : Type*} [CommRing R]
end TunnellTruncated
namespace TunnellArithmetic
open Polynomial Finset TunnellGaussian TunnellEtaLattice
end TunnellArithmetic
namespace TunnellCMLSeries
open Finset TunnellGaussian
noncomputable def twistSign (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0
end TunnellCMLSeries
namespace TunnellCMLSeries
open TunnellGaussian Finset
lemma twistSign_mul (n a b : ℕ) : twistSign n (a*b) = twistSign n a * twistSign n b := by
  by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [twistSign, Nat.odd_mul, ha, hb]
  exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)
lemma twistSign_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    twistSign n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
  have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
  dsimp only [twistSign]
  rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
  simp
end TunnellCMLSeries
end

/- TunnellCMResidues -/
section
namespace TunnellCMLSeries
open TunnellGaussian Finset
abbrev Residues (n : ℕ) := ZMod (4*n) × ZMod (4*n)
def residue (n : ℕ) (z : GaussianInt) : Residues n := (z.re, z.im)
def liftResidue {n : ℕ} (r : Residues n) : GaussianInt := ⟨r.1.val,r.2.val⟩
lemma residue_lift {n : ℕ} (hn : 0<n) (r : Residues n) : residue n (liftResidue r) = r := by
  letI : NeZero (4*n) := ⟨by omega⟩
  simp [liftResidue,residue]
noncomputable def charWeight (n : ℕ) (z : GaussianInt) : ℤ := by
  classical exact if Primary z then twistSign n z.norm.natAbs else 0
lemma twistSign_mod (n m : ℕ) : twistSign n (m % (4*n)) = twistSign n m := by
  have he : Even (4*n) := Even.mul_right (by decide) _
  have h : Odd (m % (4*n)) ↔ Odd m := by
    simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ he.two_dvd]
  by_cases hm : Odd m
  · simpa [twistSign, h, hm] using (jacobiSym.mod_right' n hm).symm
  · simp [twistSign, h, hm]
theorem charWeight_residue (n : ℕ) {z w : GaussianInt} (h : residue n z = residue n w) :
    charWeight n z = charWeight n w := by
  have ha := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst h)
  have hb := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd h)
  change z.re ≡ w.re [ZMOD ↑(4*n)] at ha
  change z.im ≡ w.im [ZMOD ↑(4*n)] at hb
  have h2 : (2:ℤ) ∣ (↑(4*n) : ℤ) := by exact_mod_cast (dvd_mul_of_dvd_left (by decide : 2∣4) n)
  have h4 : (4:ℤ) ∣ (↑(4*n) : ℤ) := by exact_mod_cast dvd_mul_right 4 n
  have hpr : Primary z ↔ Primary w := by
    rw [primary_iff,primary_iff,(hb.of_dvd h2).eq,((ha.add hb).of_dvd h4).eq]
  have hnorm : (z.norm.natAbs : ℕ) ≡ w.norm.natAbs [MOD 4*n] := by
    apply Int.natCast_modEq_iff.mp
    rw [GaussianInt.natCast_natAbs_norm,GaussianInt.natCast_natAbs_norm,norm_sq,norm_sq]
    exact (ha.pow 2).add (hb.pow 2)
  classical
  simp only [charWeight,hpr]
  have he := (twistSign_mod n z.norm.natAbs).symm.trans ((congrArg (twistSign n) hnorm).trans (twistSign_mod n w.norm.natAbs))
  rw [he]
end TunnellCMLSeries
end

/- TunnellCMEllipticZeta -/
section
namespace TunnellEllipticZeta
open Complex Filter Set
open scoped Topology PeriodPair
noncomputable def summand (w z : ℂ) := (z-w)⁻¹ + w⁻¹ + z/w^2
noncomputable def zeta (L : PeriodPair) (z : ℂ) := ∑' w : L.lattice, summand w z
lemma bound (r : ℝ) (hr : 0<r) (w z : ℂ) (hz : ‖z‖<r) (hw : 2*r≤‖w‖) :
    ‖summand w z‖ ≤ 2*r^2*‖w‖^(-3:ℝ) := by
  have hp : 0<‖w‖ := by linarith
  have hw0 := norm_pos_iff.mp hp
  have hzw : z-w≠0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; linarith)
  have hdist : ‖w‖/2 ≤ ‖z-w‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le w z]
  have e : summand w z = z^2/(w^2*(z-w)) := by
    unfold summand
    field_simp
    ring
  rw [e,norm_div,norm_pow,norm_mul,norm_pow]
  calc
    _ ≤ r^2/(‖w‖^2*(‖w‖/2)) := by gcongr
    _ = 2*r^2*‖w‖^(-3:ℝ) := by
      rw [Real.rpow_neg hp.le, Real.rpow_ofNat]
      field_simp
theorem locally_uniform (L : PeriodPair) :
    HasSumLocallyUniformly (fun (w : L.lattice) z => summand w z) (zeta L) := by
  refine L.hasSumLocallyUniformly_aux _ (fun r w => 2*r^2*‖w‖^(-3:ℝ))
    (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) ?_
  intro r hr
  filter_upwards [eventually_ge_atTop (2*r)] with R hR
  rintro z hz w rfl
  exact bound r hr w z hz hR
lemma summand_deriv (w z : ℂ) (hz : z≠w) :
    HasDerivAt (summand w) (-(1/(z-w)^2-1/w^2)) z := by
  have h := ((((hasDerivAt_id z).sub_const w).inv (sub_ne_zero.mpr hz)).add_const w⁻¹).add
    ((hasDerivAt_id z).div_const (w^2))
  apply h.congr_deriv
  dsimp
  ring
theorem zeta_deriv (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (zeta L) (-L.weierstrassP z) z := by
  let U := (L.lattice : Set ℂ)ᶜ
  have ho : IsOpen U := L.isClosed_lattice.isOpen_compl
  have hdiff (s : Finset L.lattice) : DifferentiableOn ℂ (fun u => ∑ w ∈ s, summand w u) U := by
    apply DifferentiableOn.fun_sum
    intro w _
    exact fun u hu => (summand_deriv w u (fun e => hu (e ▸ w.property))).differentiableAt.differentiableWithinAt
  have hfun := (locally_uniform L).tendstoLocallyUniformlyOn (s := U)
  have hd := (hfun.deriv (.of_forall hdiff) ho).tendsto_at hz
  have e : deriv (zeta L) z = -L.weierstrassP z := by
    apply tendsto_nhds_unique hd
    apply ((L.hasSum_weierstrassP z).neg).congr'
    apply Filter.Eventually.of_forall
    intro s
    simp only [Function.comp_def]
    rw [deriv_fun_sum (fun (w : L.lattice) _ => (summand_deriv w z (fun e => hz (e ▸ w.property))).differentiableAt)]
    apply Finset.sum_congr rfl
    intro w _
    exact (summand_deriv w z (fun e => hz (e ▸ w.property))).deriv.symm
  rw [← e]
  exact (hfun.differentiableOn (.of_forall hdiff) ho).differentiableAt (ho.mem_nhds hz) |>.hasDerivAt
lemma zeta_neg (L : PeriodPair) (z : ℂ) : zeta L (-z) = -zeta L z := by
  unfold zeta
  rw [← tsum_neg]
  convert (Equiv.neg L.lattice).tsum_eq (fun w : L.lattice => -summand w z) using 1
  apply tsum_congr
  intro w
  simp only [Equiv.neg_apply,Submodule.coe_neg,summand]
  rw [show -z-(w:ℂ) = -(z-(-w:ℂ)) by ring, inv_neg]
  simp only [inv_neg,neg_sq,neg_div]
  ring
lemma quasi_period (L : PeriodPair) (l : L.lattice) :
    ∃ A : ℂ, ∀ z ∉ L.lattice, zeta L (z+l)=zeta L z+A := by
  let U := (L.lattice : Set ℂ)ᶜ
  have hcnt : (L.lattice : Set ℂ).Countable := by
    let : Countable L.lattice := Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm
    exact to_countable _
  have hr : 1 < Module.rank ℝ ℂ := by simp
  have hc : IsPreconnected U := (hcnt.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
  have ho : IsOpen U := L.isClosed_lattice.isOpen_compl
  have hu {z : ℂ} (hz : z∈U) : z+(l:ℂ)∈U := fun e => hz (by
    simpa using sub_mem e l.property)
  have da {z : ℂ} (hz : z∈U) : HasDerivAt (fun w : ℂ => zeta L (w+l)) (-L.weierstrassP z) z := by
    simpa only [L.weierstrassP_add_coe,mul_one,Function.comp_def,id_eq] using! (zeta_deriv L _ (hu hz)).comp z ((hasDerivAt_id z).add_const (l:ℂ))
  obtain ⟨A,hA⟩ := ho.exists_eq_add_of_deriv_eq hc
    (fun z hz => (da hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (zeta_deriv L z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (da hz).deriv.trans (zeta_deriv L z hz).deriv.symm)
  exact ⟨A,fun z hz => hA hz⟩
private lemma translate_outside (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (l : L.lattice) : z+(l:ℂ) ∉ L.lattice := fun e => hz (by simpa using sub_mem e l.property)
noncomputable def increment (L : PeriodPair) (l : L.lattice) : ℂ :=
  zeta L (L.ω₁/2 + l) - zeta L (L.ω₁/2)
lemma zeta_shift (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    zeta L (z+l) = zeta L z + increment L l := by
  obtain ⟨A, hA⟩ := quasi_period L l
  rw [increment, hA _ L.ω₁_div_two_notMem_lattice, hA _ hz]
  ring
noncomputable def quasiPeriods (L : PeriodPair) : L.lattice →+ ℂ where
  toFun := increment L
  map_zero' := by simp [increment]
  map_add' l k := by
    change zeta L (L.ω₁/2 + ((l+k : L.lattice):ℂ)) - _ = _
    rw [Submodule.coe_add, ← add_assoc,
      zeta_shift L (translate_outside L L.ω₁_div_two_notMem_lattice l) k,
      zeta_shift L L.ω₁_div_two_notMem_lattice l]
    ring
 
noncomputable def multiplicationZeta (L : PeriodPair) (a : ℕ) (z : ℂ) : ℂ :=
  (a:ℂ) * zeta L ((a:ℂ)*z) - (a:ℂ)^2 * zeta L z
end TunnellEllipticZeta
end

/- TunnellCMCritical -/
section
namespace TunnellCMCritical
open Complex Filter Set TunnellCMRegularized TunnellCMLSeries
open scoped Topology ComplexConjugate
noncomputable def periods (n : ℕ) (hn : 0<n) : PeriodPair where
  ω₁ := (4*n:ℕ)
  ω₂ := ((4*n:ℕ):ℂ)*I
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    have hr := congrArg re he
    have hi := congrArg im he
    simp [Complex.mul_re,Complex.mul_im,hn.ne'] at hr hi
    exact ⟨hr,hi⟩
noncomputable def aux (n : ℕ) := 1+3*(4*n)
lemma aux_integral (n : ℕ) (hn : 0<n) (z : GaussianInt) :
    (((aux n:ℕ):ℂ)-1)*(z:ℂ) ∈ (periods n hn).lattice := by
  apply PeriodPair.mem_lattice.mpr
  refine ⟨3*z.re,3*z.im,?_⟩
  rw [GaussianInt.toComplex_def]
  simp [periods,aux]
  ring
lemma coe_sub_mem (n : ℕ) (hn : 0<n) {x y : GaussianInt} (he : residue n x=residue n y) :
    (x:ℂ)-(y:ℂ) ∈ (periods n hn).lattice := by
  have hx := (ZMod.intCast_eq_intCast_iff_dvd_sub y.re x.re (4*n)).mp (congrArg Prod.fst he.symm)
  have hy := (ZMod.intCast_eq_intCast_iff_dvd_sub y.im x.im (4*n)).mp (congrArg Prod.snd he.symm)
  obtain ⟨k,hk⟩ := hx
  obtain ⟨l,hl⟩ := hy
  refine PeriodPair.mem_lattice.mpr ⟨k,l,?_⟩
  have e₁ := congrArg (Int.cast : ℤ → ℂ) hk
  have e₂ := congrArg (Int.cast : ℤ → ℂ) hl
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at e₁ e₂
  change _ * (↑(4*n:ℕ):ℂ) + _ * ((↑(4*n:ℕ):ℂ)*I) = _
  rw [GaussianInt.toComplex_def,GaussianInt.toComplex_def]
  linear_combination -e₁-I*e₂
end TunnellCMCritical
end

/- TunnellCMDistribution -/
section
namespace TunnellCMDistribution
open Complex Filter Set
open scoped Topology PeriodPair
abbrev Grid (a : ℕ) := Fin a × Fin a
noncomputable def liftGrid (L : PeriodPair) {a : ℕ} (j : Grid a) : ℂ :=
  ((j.1.val:ℂ)*L.ω₁+(j.2.val:ℂ)*L.ω₂)/(a:ℂ)
noncomputable def gridEquiv (L : PeriodPair) (a : ℕ) [NeZero a] :
    Grid a × L.lattice ≃ L.lattice :=
  (Equiv.prodComm _ _).trans <|
  (L.latticeEquivProd.toEquiv.prodCongr (Equiv.refl _)).trans <|
  (Equiv.prodProdProdComm ℤ ℤ (Fin a) (Fin a)).trans <|
  ((Int.divModEquiv a).symm.prodCongr (Int.divModEquiv a).symm).trans L.latticeEquivProd.symm.toEquiv
lemma coe_gridEquiv (L : PeriodPair) (a : ℕ) [NeZero a] (j : Grid a) (w : L.lattice) :
    (gridEquiv L a (j,w):ℂ) = (a:ℂ)*((w:ℂ)+liftGrid L j) := by
  obtain ⟨v,rfl⟩ := L.latticeEquivProd.symm.surjective w
  change (L.latticeEquivProd.symm
      ((Int.divModEquiv a).symm ((L.latticeEquivProd (L.latticeEquivProd.symm v)).1,j.1),
       (Int.divModEquiv a).symm ((L.latticeEquivProd (L.latticeEquivProd.symm v)).2,j.2)):ℂ) = _
  rw [LinearEquiv.apply_symm_apply,L.latticeEquiv_symm_apply,L.latticeEquiv_symm_apply]
  simp only [Int.divModEquiv_symm_apply,Int.cast_add,Int.cast_mul,Int.cast_natCast,liftGrid]
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  field_simp
  <;> ring
theorem derivP_distribution (L : PeriodPair) (a : ℕ) [NeZero a] (z : ℂ) :
    (∑ j : Grid a, L.derivWeierstrassP (z-liftGrid L j)) =
      (a:ℂ)^3 * L.derivWeierstrassP ((a:ℂ)*z) := by
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  let term (p : Grid a × L.lattice) := -2/(z-liftGrid L p.1-(p.2:ℂ))^3
  have h0 := ((L.hasSum_derivWeierstrassP ((a:ℂ)*z)).mul_left ((a:ℂ)^3))
  have heq : (fun p : Grid a × L.lattice => (a:ℂ)^3 *
      (-2/((a:ℂ)*z-(gridEquiv L a p:ℂ))^3))=term := by
    funext ⟨j,w⟩
    change (a:ℂ)^3 * (-2/((a:ℂ)*z-(gridEquiv L a (j,w):ℂ))^3) = _
    rw [coe_gridEquiv,← mul_sub,mul_pow,div_mul_eq_div_div]
    dsimp [term]
    rw [show z-((w:ℂ)+liftGrid L j) = z-liftGrid L j-w by ring]
    field_simp
  have h : HasSum term ((a:ℂ)^3*L.derivWeierstrassP ((a:ℂ)*z)) := by
    rw [← heq]
    exact ((gridEquiv L a).hasSum_iff (f := fun w : L.lattice =>
      (a:ℂ)^3 * (-2/((a:ℂ)*z-(w:ℂ))^3))).mpr h0
  rw [← h.tsum_eq,h.summable.tsum_prod,tsum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  exact (L.hasSum_derivWeierstrassP (z-liftGrid L j)).tsum_eq.symm
def regular (L : PeriodPair) (a : ℕ) := {z : ℂ | (a:ℂ)*z ∉ L.lattice}
lemma regular_open (L : PeriodPair) (a : ℕ) : IsOpen (regular L a) :=
  L.isClosed_lattice.isOpen_compl.preimage (continuous_const.mul continuous_id)
lemma regular_connected (L : PeriodPair) (a : ℕ) [NeZero a] : IsPreconnected (regular L a) := by
  let : Countable L.lattice := Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm
  have count : (L.lattice : Set ℂ).Countable := to_countable _
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne a
  exact ((count.preimage (mul_right_injective₀ ha)).isPathConnected_compl_of_one_lt_rank
    (by simp : 1 < Module.rank ℝ ℂ)).isConnected.isPreconnected
lemma mul_lift (L : PeriodPair) {a : ℕ} [NeZero a] (j : Grid a) :
    (a:ℂ)*liftGrid L j ∈ L.lattice := by
  have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
  rw [liftGrid,← mul_div_assoc,mul_div_cancel_left₀ _ ha]
  exact PeriodPair.mem_lattice.mpr ⟨(j.1.val:ℤ),(j.2.val:ℤ),by simp⟩
lemma mul_mem (L : PeriodPair) (a : ℕ) {z : ℂ} (hz : z ∈ L.lattice) :
    (a:ℂ)*z ∈ L.lattice := by
  rw [← nsmul_eq_mul]
  exact L.lattice.nsmul_mem hz _
lemma sub_regular (L : PeriodPair) {a : ℕ} [NeZero a] {z : ℂ} (hz : z∈regular L a) (j : Grid a) :
    z-liftGrid L j ∉ L.lattice := fun h => hz (by simpa [mul_sub] using add_mem (mul_mem L a h) (mul_lift L j))
lemma add_regular (L : PeriodPair) {a : ℕ} [NeZero a] {z : ℂ} (hz : z∈regular L a) (j : Grid a) :
    z+liftGrid L j ∉ L.lattice := fun h => hz (by simpa [mul_add] using sub_mem (mul_mem L a h) (mul_lift L j))
lemma neg_regular (L : PeriodPair) {a : ℕ} {z : ℂ} (hz : z∈regular L a) : -z∈regular L a := by
  simpa [regular] using hz
lemma hasDerivP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  simpa only [L.deriv_weierstrassP] using
    (L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
theorem traceP (L : PeriodPair) (a : ℕ) [NeZero a] :
    ∃ A : ℂ, ∀ z ∈ regular L a,
      (∑ j : Grid a, L.weierstrassP (z-liftGrid L j)) = (a:ℂ)^2*L.weierstrassP ((a:ℂ)*z)+A := by
  let f (z : ℂ) := ∑ j : Grid a, L.weierstrassP (z-liftGrid L j)
  let g (z : ℂ) := (a:ℂ)^2*L.weierstrassP ((a:ℂ)*z)
  have h1 {z : ℂ} (hz : z∈regular L a) : HasDerivAt f ((a:ℂ)^3*L.derivWeierstrassP ((a:ℂ)*z)) z := by
    rw [← derivP_distribution]
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [mul_one] using! (hasDerivP L (sub_regular L hz j)).comp z ((hasDerivAt_id' z).sub_const (liftGrid L j))
  have h2 {z : ℂ} (hz : z∈regular L a) : HasDerivAt g ((a:ℂ)^3*L.derivWeierstrassP ((a:ℂ)*z)) z := by
    apply (((hasDerivP L hz).comp z ((hasDerivAt_id' z).const_mul (a:ℂ))).const_mul ((a:ℂ)^2)).congr_deriv
    ring
  exact (regular_open L a).exists_eq_add_of_deriv_eq (regular_connected L a)
    (fun _ hz => (h1 hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h2 hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h1 hz).deriv.trans (h2 hz).deriv.symm)
open TunnellEllipticZeta
noncomputable def zetaTrace (L : PeriodPair) (a : ℕ) (z : ℂ) :=
    (∑ j : Grid a, (zeta L (z-liftGrid L j)+zeta L (z+liftGrid L j))) - 2*(a:ℂ)*zeta L ((a:ℂ)*z)
lemma zetaTrace_neg (L : PeriodPair) (a : ℕ) (z : ℂ) : zetaTrace L a (-z) = -zetaTrace L a z := by
  have e (u : ℂ) : zeta L (-z-u)+zeta L (-z+u) = -(zeta L (z-u)+zeta L (z+u)) := by
    rw [show -z-u=-(z+u) by ring,show -z+u=-(z-u) by ring,zeta_neg,zeta_neg]
    ring
  simp only [zetaTrace,e,Finset.sum_neg_distrib,mul_neg,zeta_neg]
  ring
lemma zetaTrace_shift (L : PeriodPair) {a : ℕ} [NeZero a] {z : ℂ} (hz : z∈regular L a) (l : L.lattice) :
    zetaTrace L a (z+l) = zetaTrace L a z := by
  have hl : (a:ℂ)*(l:ℂ)=((a • l : L.lattice):ℂ) := by simp [nsmul_eq_mul]
  have hinc : increment L (a • l)=(a:ℂ)*increment L l :=
    (map_nsmul (quasiPeriods L) a l).trans (nsmul_eq_mul a _)
  have e (j : Grid a) :
      zeta L (z+l-liftGrid L j)+zeta L (z+l+liftGrid L j) =
        (zeta L (z-liftGrid L j)+zeta L (z+liftGrid L j)) + 2*increment L l := by
    rw [show z+l-liftGrid L j=z-liftGrid L j+l by ring,
      show z+l+liftGrid L j=z+liftGrid L j+l by ring,zeta_shift L (sub_regular L hz j),
      zeta_shift L (add_regular L hz j)]
    ring
  simp only [zetaTrace,e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Grid,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_add,hl,zeta_shift L hz,hinc]
  ring
theorem zeta_distribution (L : PeriodPair) (a : ℕ) [NeZero a] {z : ℂ} (hz : z∈regular L a) :
    zetaTrace L a z = 0 := by
  obtain ⟨A,hA⟩ := traceP L a
  have plus (v : ℂ) (hv : v∈regular L a) : (∑ j : Grid a, L.weierstrassP (v+liftGrid L j)) =
      (a:ℂ)^2*L.weierstrassP ((a:ℂ)*v)+A := by
    have E (u : ℂ) : L.weierstrassP (-v-u)=L.weierstrassP (v+u) := by
      rw [show -v-u=-(v+u) by ring,L.weierstrassP_neg]
    simpa only [E,mul_neg,L.weierstrassP_neg] using hA (-v) (neg_regular L hv)
  have hD (v : ℂ) (hv : v∈regular L a) : HasDerivAt (zetaTrace L a) (-2*A) v := by
    have D₁ (j : Grid a) : HasDerivAt (fun w => zeta L (w-liftGrid L j)+zeta L (w+liftGrid L j))
        (-(L.weierstrassP (v-liftGrid L j))-L.weierstrassP (v+liftGrid L j)) v := by
      simpa only [mul_one,sub_eq_add_neg] using!
        ((zeta_deriv L _ (sub_regular L hv j)).comp v ((hasDerivAt_id' v).sub_const (liftGrid L j))).add
          ((zeta_deriv L _ (add_regular L hv j)).comp v ((hasDerivAt_id' v).add_const (liftGrid L j)))
    apply ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => D₁ j)).sub
      (((zeta_deriv L _ hv).comp v ((hasDerivAt_id' v).const_mul (a:ℂ))).const_mul (2*(a:ℂ)))).congr_deriv
    rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,hA v hv,plus v hv]
    ring
  have lin (v : ℂ) : HasDerivAt (fun x : ℂ => (-2*A)*x) (-2*A) v := by
    simpa using (hasDerivAt_id' v).const_mul (-2*A)
  obtain ⟨B,hB⟩ := (regular_open L a).exists_eq_add_of_deriv_eq (regular_connected L a)
    (fun v hv => (hD v hv).differentiableAt.differentiableWithinAt)
    (fun v _ => (lin v).differentiableAt.differentiableWithinAt)
    (fun v hv => (hD v hv).deriv.trans (lin v).deriv.symm)
  let l : L.lattice := ⟨L.ω₁,L.ω₁_mem_lattice⟩
  have hp : z+(l:ℂ) ∈ regular L a := fun h => hz (by
    simpa only [mul_add,add_sub_cancel_right] using sub_mem h (mul_mem L a l.property))
  have hlin (v : ℂ) (hv : v∈regular L a) : zetaTrace L a v=(-2*A)*v+B := hB hv
  have d := zetaTrace_shift L hz l
  rw [hlin _ hp,hlin _ hz] at d
  have hzero : A*(l:ℂ)=0 := by linear_combination -d/2
  have he : (l:ℂ) ≠ 0 := L.indep.ne_zero (0 : Fin 2)
  have ha := (mul_eq_zero.mp hzero).resolve_right he
  have n := zetaTrace_neg L a z
  rw [hlin _ (neg_regular L hz),hlin _ hz,ha] at n
  rw [hlin _ hz,ha]
  linear_combination n/2
end TunnellCMDistribution
end

/- TunnellCMEllipticUnit -/
section
namespace TunnellCMEllipticUnit
open Complex Set Filter TunnellEllipticZeta TunnellCMDistribution
open scoped Topology PeriodPair
open LSG.Weierstrass (sigma sigma_identity logDeriv_sigma weierstrassP_eq_iff)
lemma same_zeta (L : PeriodPair) (z : ℂ) : LSG.Weierstrass.zeta L z=zeta L z := by
  simp only [LSG.Weierstrass.zeta,LSG.Weierstrass.zetaSummand,zeta,summand,one_div]
lemma log_pair (L : PeriodPair) {z u : ℂ} (hz : z∉L.lattice) (hu : u∉L.lattice)
    (hm : z-u∉L.lattice) (hp : z+u∉L.lattice) :
    logDeriv (fun w => L.weierstrassP w - L.weierstrassP u) z =
      zeta L (z-u)+zeta L (z+u)-2*zeta L z := by
  obtain ⟨c,hc,h⟩ := sigma_identity L hu
  have hP := hasDerivP L hz
  have hne : L.weierstrassP z - L.weierstrassP u ≠ 0 := sub_ne_zero.mpr (fun e =>
    ((weierstrassP_eq_iff L hu hz).mp e).elim hm hp)
  have hS := LSG.Weierstrass.differentiable_sigma L
  have hSn {v : ℂ} (hv : v∉L.lattice) : sigma L v≠0 := LSG.Weierstrass.sigma_ne_zero L hv
  have elm := (hasDerivAt_id' z).sub_const u
  have elp := (hasDerivAt_id' z).add_const u
  have hds : logDeriv (fun w : ℂ => sigma L (w-u)) z = zeta L (z-u) := by
    change logDeriv ((sigma L) ∘ (fun w : ℂ => w-u)) z = _
    rw [logDeriv_comp (hS _) elm.differentiableAt,elm.deriv,logDeriv_sigma L hm,same_zeta,mul_one]
  have hda : logDeriv (fun w : ℂ => sigma L (w+u)) z = zeta L (z+u) := by
    change logDeriv ((sigma L) ∘ (fun w : ℂ => w+u)) z = _
    rw [logDeriv_comp (hS _) elp.differentiableAt,elp.deriv,logDeriv_sigma L hp,same_zeta,mul_one]
  have ev : (fun w => (L.weierstrassP w-L.weierstrassP u)*sigma L w^2) =ᶠ[𝓝 z]
      fun w => c*(sigma L (w-u)*sigma L (w+u)) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using h w hw
  have he := (logDeriv_congr_nhds ev).self_of_nhds
  rw [logDeriv_mul (f := fun w => L.weierstrassP w-L.weierstrassP u) (g := fun w => sigma L w^2)
    z hne (pow_ne_zero 2 (hSn hz)) (hP.sub_const _).differentiableAt ((hS z).pow 2),
    logDeriv_fun_pow (hS z),logDeriv_sigma L hz,same_zeta,logDeriv_const_mul z c hc,
    logDeriv_mul (f := fun w => sigma L (w-u)) (g := fun w => sigma L (w+u)) z
      (hSn hm) (hSn hp) ((hS _).comp z elm.differentiableAt) ((hS _).comp z elp.differentiableAt),
    hds,hda] at he
  linear_combination he
noncomputable def divisionGrid (L : PeriodPair) (a : ℕ) : Finset (Grid a) := by
  classical exact Finset.univ.filter (fun j => liftGrid L j ∉ L.lattice)
noncomputable def divisionProduct (L : PeriodPair) (a : ℕ) (z : ℂ) :=
  ∏ j ∈ divisionGrid L a, (L.weierstrassP z - L.weierstrassP (liftGrid L j))
theorem log_divisionProduct (L : PeriodPair) (a : ℕ) [NeZero a] {z : ℂ} (hz : z∈regular L a) :
    logDeriv (divisionProduct L a) z = 2*multiplicationZeta L a z := by
  classical
  have hs : z ∉ L.lattice := fun h => hz (mul_mem L a h)
  let term (j : Grid a) := zeta L (z-liftGrid L j)+zeta L (z+liftGrid L j)-2*zeta L z
  have e (j : Grid a) (hj : j ∈ divisionGrid L a) : liftGrid L j ∉ L.lattice := (Finset.mem_filter.mp hj).2
  have hn (j : Grid a) (hj : j ∈ divisionGrid L a) :
      L.weierstrassP z-L.weierstrassP (liftGrid L j)≠0 :=
    sub_ne_zero.mpr (fun h => ((weierstrassP_eq_iff L (e j hj) hs).mp h).elim (sub_regular L hz j) (add_regular L hz j))
  have hg (j : Grid a) (hj : j ∉ divisionGrid L a) : term j=0 := by
    have hm : liftGrid L j ∈ L.lattice := by simpa [divisionGrid] using hj
    let l : L.lattice := ⟨liftGrid L j,hm⟩
    have hneg : increment L (-l) = -increment L l := map_neg (quasiPeriods L) l
    change zeta L (z-l)+zeta L (z+l)-2*zeta L z=0
    rw [show z-(l:ℂ)=z+((-l : L.lattice):ℂ) by simp [sub_eq_add_neg],
      zeta_shift L hs (-l),zeta_shift L hs l,hneg]
    ring
  have hlog : logDeriv (divisionProduct L a) z = ∑ j ∈ divisionGrid L a, term j := by
    unfold divisionProduct
    rw [logDeriv_prod hn (fun j _ => ((hasDerivP L hs).sub_const _).differentiableAt)]
    exact Finset.sum_congr rfl (fun j hj => log_pair L hs (e j hj) (sub_regular L hz j) (add_regular L hz j))
  rw [hlog,Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hg j hj)]
  dsimp only [term]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ]
  have h := zeta_distribution L a hz
  unfold zetaTrace at h
  simp only [Grid,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,multiplicationZeta]
  linear_combination h
end TunnellCMEllipticUnit
end

/- TunnellCMScale -/
section
namespace TunnellCMScale
open TunnellEllipticZeta
noncomputable def equiv (L M : PeriodPair) : L.lattice ≃ M.lattice :=
  L.latticeEquivProd.toEquiv.trans M.latticeEquivProd.symm.toEquiv
lemma coe_equiv (L M : PeriodPair) {c : ℂ} (h₁ : M.ω₁=c*L.ω₁) (h₂ : M.ω₂=c*L.ω₂) (l : L.lattice) :
    (equiv L M l:ℂ) = c*(l:ℂ) := by
  obtain ⟨x,rfl⟩ := L.latticeEquivProd.symm.surjective l
  change (M.latticeEquivProd.symm (L.latticeEquivProd (L.latticeEquivProd.symm x)):ℂ) = _
  rw [LinearEquiv.apply_symm_apply,M.latticeEquiv_symm_apply,L.latticeEquiv_symm_apply,h₁,h₂]
  ring
lemma lattice_mem (L M : PeriodPair) {c : ℂ} (hc : c≠0) (h₁ : M.ω₁=c*L.ω₁) (h₂ : M.ω₂=c*L.ω₂) (z : ℂ) :
    c*z ∈ M.lattice ↔ z∈L.lattice := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (equiv L M).surjective ⟨_,h⟩
    have e := congrArg Subtype.val hv
    rw [coe_equiv L M h₁ h₂] at e
    exact (mul_left_cancel₀ hc e) ▸ v.property
  · intro h
    rw [← coe_equiv L M h₁ h₂ (⟨z,h⟩ : L.lattice)]
    exact (equiv L M ⟨_,h⟩).property
end TunnellCMScale
end

/- TunnellPeriod -/
section
namespace TunnellCoates
open MeasureTheory Set Filter
open scoped Topology
noncomputable def realPeriod (n : ℝ) : ℝ :=
  ∫ x in Ioi n, (Real.sqrt (x^3-n^2*x))⁻¹
end TunnellCoates
end

/- TunnellCMLemniscate -/
section
namespace TunnellCMLemniscate
open MeasureTheory Set Complex LSG.LemniscateIndep
open TunnellCoates
theorem period_one : realPeriod 1 = varpi := by
  let f (t : ℝ) := t⁻¹^2
  let D (t : ℝ) := -2/t^3
  have hd {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : HasDerivAt f (D t) t := by
    apply (((hasDerivAt_id' t).inv ht.1.ne').pow 2).congr_deriv
    dsimp [D]
    field_simp
    <;> ring
  have hi : StrictAntiOn f (Ioo 0 1) := by
    intro t ht v hv he
    exact pow_lt_pow_left₀ (inv_lt_inv₀ hv.1 ht.1 |>.mpr he) (inv_nonneg.mpr hv.1.le) (by decide)
  have him : f '' Ioo (0:ℝ) 1=Ioi 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hp : 1<t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
      change 1<t⁻¹^2
      nlinarith
    · intro hx
      change 1<x at hx
      have hp : 1<Real.sqrt x := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) hx
      refine ⟨(Real.sqrt x)⁻¹,⟨inv_pos.mpr (by linarith),(inv_lt_one₀ (by linarith)).mpr hp⟩,?_⟩
      simp [f,Real.sq_sqrt (by linarith : 0≤x)]
  let g (x : ℝ) := (Real.sqrt (x^3-x))⁻¹
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (hd ht).hasDerivWithinAt) hi.injOn g
  rw [varpi_eq_integral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  change (∫ x in Ioi 1, (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹)=_
  simp only [one_pow,one_mul]
  change (∫ x in Ioi 1, g x)=_
  rw [← him,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht0 := ht.1
  have he : (t⁻¹^2)^3-t⁻¹^2=(1-t^4)/(t^3)^2 := by field_simp <;> ring
  have hv : 0≤1-t^4 := by nlinarith [pow_le_pow_left₀ ht.1.le ht.2.le 4]
  change |(-2/t^3)| * (Real.sqrt ((t⁻¹^2)^3-t⁻¹^2))⁻¹=2*(1 / Real.sqrt (1-t^4))
  rw [he,Real.sqrt_div hv,Real.sqrt_sq (by positivity),abs_of_neg (div_neg_of_neg_of_pos (by norm_num : (-2:ℝ)<0) (pow_pos ht0 3))]
  field_simp
end TunnellCMLemniscate
namespace TunnellCoates
open MeasureTheory Set LSG.LemniscateIndep
/-- The substitution x=nt in the improper real period. -/
theorem realPeriod_eq {n : ℝ} (hn : 0<n) : realPeriod n = realPeriod 1 / Real.sqrt n := by
  have h := integral_comp_mul_left_Ioi' (fun x:ℝ ↦ (Real.sqrt (x^3-n^2*x))⁻¹) 1 hn
  rw [mul_one,smul_eq_mul] at h
  have e (x:ℝ) : (Real.sqrt ((n*x)^3-n^2*(n*x)))⁻¹ =
      (n*Real.sqrt n)⁻¹ * (Real.sqrt (x^3-1^2*x))⁻¹ := by
    rw [show (n*x)^3-n^2*(n*x) = n^2*(n*(x^3-1^2*x)) by ring,
      Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq hn.le,Real.sqrt_mul hn.le]
    simp only [mul_inv_rev]; ring
  unfold realPeriod
  rw [←h,setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ e x),integral_const_mul]
  field_simp [hn.ne',(Real.sqrt_pos.mpr hn).ne']

theorem realPeriod_pos {n:ℝ} (hn:0<n) : 0<realPeriod n := by
  rw [realPeriod_eq hn,TunnellCMLemniscate.period_one]
  exact div_pos varpi_pos (Real.sqrt_pos.mpr hn)
end TunnellCoates
namespace TunnellCMLemniscate
open MeasureTheory Set Complex LSG.LemniscateIndep TunnellCoates
noncomputable def twistPeriods (n : ℕ) (hn : 0<n) : PeriodPair where
  ω₁ := (realPeriod n:ℂ)
  ω₂ := I * (realPeriod n:ℂ)
  indep := by
    have h : realPeriod n ≠ 0 := (realPeriod_pos (show (0:ℝ)<n by exact_mod_cast hn)).ne'
    apply LinearIndependent.pair_iff.mpr
    intro x y he
    have hr := congrArg re he
    have hi := congrArg im he
    simp [Complex.mul_re,Complex.mul_im,h] at hr hi
    exact ⟨hr,hi⟩
theorem g₂_twist (n : ℕ) (hn : 0<n) : (twistPeriods n hn).g₂ = 4*(n:ℂ)^2 := by
  have hpos : (0:ℝ)<n := by exact_mod_cast hn
  rw [Sq.g₂_eq_of_square (L := twistPeriods n hn) (a := realPeriod n)
      ⟨realPeriod_pos hpos,rfl,rfl⟩,(show realPeriod n=realPeriod 1/Real.sqrt n from realPeriod_eq hpos),period_one]
  have he : varpi/(varpi/Real.sqrt n)=Real.sqrt n := by field_simp [varpi_pos.ne']
  rw [he]
  have e := congrArg ((↑):ℝ→ℂ) (Real.sq_sqrt hpos.le)
  push_cast at e
  linear_combination 4*((Real.sqrt n:ℂ)^2+(n:ℂ))*e
theorem curve_eq (n : ℕ) (hn : 0<n) :
    LSG.Weierstrass.curve (twistPeriods n hn) = (⟨0,0,0,-(n:ℂ)^2,0⟩ : WeierstrassCurve ℂ) := by
  have hg := g₃_eq_zero_of_square (L := twistPeriods n hn) (a := realPeriod n) rfl rfl
  unfold LSG.Weierstrass.curve
  rw [g₂_twist,hg]
  congr 1 <;> ring
end TunnellCMLemniscate
end

/- TunnellCMWeights -/
section
namespace TunnellCMWeights
open TunnellCMLSeries TunnellGaussian
def mover (n : ℕ) : GaussianInt := ⟨1+n,n⟩
lemma mover_primary (n : ℕ) (hn : n%8=2) : Primary (mover n) := by
  rw [primary_iff]
  dsimp [mover]
  omega
lemma mover_norm (n : ℕ) : (mover n).norm.natAbs = 1 + 2*n + 2*n^2 := by
  rw [← Int.natCast_inj,GaussianInt.natCast_natAbs_norm,norm_sq]
  simp [mover]
  ring
lemma mover_sign (n : ℕ) (hn : n%8=2) : twistSign n (mover n).norm.natAbs = -1 := by
  let d := n/2
  have hd : d%4=1 := by dsimp [d]; omega
  have h₀ : n=2*d := by dsimp [d]; omega
  let m := 1 + 2*n + 2*n^2
  have hm8 : m%8=5 := by
    have e : n = 2+8*(n/8) := by omega
    dsimp [m]
    conv_lhs => rw [e]
    rw [show 1+2*(2+8*(n/8))+2*(2+8*(n/8))^2 =
        5+8*(1+10*(n/8)+16*(n/8)^2) by ring]
    simp
  have hm : Odd m := Nat.odd_iff.mpr (by omega)
  rw [mover_norm]
  change twistSign n m = -1
  rw [twistSign,if_pos hm,show (n:ℤ)=2*(d:ℤ) by exact_mod_cast h₀,
    jacobiSym.mul_left,jacobiSym.at_two hm,ZMod.χ₈_nat_mod_eight,hm8,
    jacobiSym.quadratic_reciprocity_one_mod_four hd hm]
  have he : (m:ℤ) % (d:ℤ) = 1 % (d:ℤ) := by
    dsimp [m]; rw [h₀]; push_cast
    rw [show (1+(2:ℤ)*(2*d)+2*(2*d)^2)=1+(4+8*d)*d by ring,Int.add_mul_emod_self_right]
  rw [jacobiSym.mod_left' he,jacobiSym.one_left]
  decide
lemma weight_move (n : ℕ) (hn : n%8=2) (x : GaussianInt) :
    charWeight n (mover n*x) = -charWeight n x := by
  classical
  simp only [charWeight,primary_mul_iff (mover_primary n hn),Zsqrtd.norm_mul,Int.natAbs_mul,
    twistSign_mul,mover_sign _ hn]
  split_ifs <;> ring
def forward (n : ℕ) (r : Residues n) : Residues n :=
  (r.1+n*(r.1-r.2), r.2+n*(r.1+r.2))
lemma forward_residue (n : ℕ) (x : GaussianInt) :
    residue n (mover n*x) = forward n (residue n x) := by
  ext <;> simp [residue,forward,mover] <;> ring
noncomputable def permutation (n : ℕ) (hn : n%8=2) : Equiv.Perm (Residues n) where
  toFun := forward n
  invFun := fun r => (r.1-n*(r.1-r.2), r.2-n*(r.1+r.2))
  left_inv := by
    have h : (2:ZMod (4*n))*n^2=0 := by
      have he : 2*n^2=(4*n)*(n/2) := by
        have e : n=2*(n/2) := by omega
        calc
          2*n^2 = 2*n*n := by ring
          _ = (4*n)*(n/2) := by nth_rw 2 [e]; ring
      exact_mod_cast (show ((2*n^2:ℕ):ZMod (4*n))=0 by rw [he,Nat.cast_mul,ZMod.natCast_self,zero_mul])
    intro r
    apply Prod.ext <;> dsimp [forward] <;>
      first | linear_combination r.2*h | linear_combination -r.1*h
  right_inv := by
    have h : (2:ZMod (4*n))*n^2=0 := by
      have he : 2*n^2=(4*n)*(n/2) := by
        have e : n=2*(n/2) := by omega
        calc
          2*n^2 = 2*n*n := by ring
          _ = (4*n)*(n/2) := by nth_rw 2 [e]; ring
      exact_mod_cast (show ((2*n^2:ℕ):ZMod (4*n))=0 by rw [he,Nat.cast_mul,ZMod.natCast_self,zero_mul])
    intro r
    apply Prod.ext <;> dsimp [forward] <;>
      first | linear_combination r.2*h | linear_combination -r.1*h
theorem weight_sum_zero (n : ℕ) (hn : n%8=2) :
    letI : NeZero (4*n) := ⟨by omega⟩
    ∑ r : Residues n, charWeight n (liftResidue r) = 0 := by
  letI : NeZero (4*n) := ⟨by omega⟩
  have hp : 0<n := by omega
  have e (r : Residues n) : charWeight n (liftResidue (permutation n hn r)) = -charWeight n (liftResidue r) := by
    rw [← weight_move n hn]
    apply charWeight_residue
    rw [residue_lift hp,forward_residue,residue_lift hp]
    rfl
  have h := Equiv.sum_comp (permutation n hn) (fun r => charWeight n (liftResidue r))
  simp only [e,Finset.sum_neg_distrib] at h
  omega
end TunnellCMWeights
end

/- TunnellCMUnitTrace -/
section
namespace TunnellCMUnitTrace
open Complex Finset TunnellCMLSeries TunnellCMCritical TunnellCMLemniscate
open TunnellCMEllipticUnit TunnellCMDistribution TunnellEllipticZeta TunnellCoates
open scoped ComplexConjugate
noncomputable def dilation (n : ℕ) : ℝ := realPeriod n / (4*n)
lemma dilation_ne (n : ℕ) (hn : 0<n) : (dilation n:ℂ)≠0 :=
  ofReal_ne_zero.mpr (div_ne_zero (realPeriod_pos (by exact_mod_cast hn)).ne' (by positivity))
lemma base_dilations (n : ℕ) (hn : 0<n) :
    (twistPeriods n hn).ω₁=(dilation n:ℂ)*(periods n hn).ω₁ ∧
    (twistPeriods n hn).ω₂=(dilation n:ℂ)*(periods n hn).ω₂ := by
  dsimp [twistPeriods,periods,dilation]
  push_cast
  have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  constructor <;> field_simp [hn'] <;> ring
noncomputable def point (n : ℕ) (r : Residues n) : ℂ := (dilation n:ℂ)*(liftResidue r:ℂ)
lemma shift_regular (n : ℕ) (hn : 0<n) (r : Residues n) (hr : charWeight n (liftResidue r)≠0) :
    point n r∈regular (twistPeriods n hn) (aux n) := by
  let x := liftResidue r
  have hpr : TunnellGaussian.Primary x := by
    classical by_contra h
    exact hr (by change charWeight n x=0; simp [charWeight,h])
  have hout : (x:ℂ) ∉ (periods n hn).lattice := by
    rintro hx
    obtain ⟨k,l,h⟩ := PeriodPair.mem_lattice.mp hx
    have hr := congrArg re h
    have hi := congrArg im h
    rw [GaussianInt.toComplex_def] at hr hi
    simp [periods,mul_re,mul_im] at hr hi
    have xr : (x:ℂ).re=(x.re:ℝ) := by rw [GaussianInt.toComplex_def₂]
    have xi : (x:ℂ).im=(x.im:ℝ) := by rw [GaussianInt.toComplex_def₂]
    rw [xr] at hr
    rw [xi] at hi
    have e₁ : k*(4*n)=x.re := by exact_mod_cast hr
    have e₂ : l*(4*n)=x.im := by exact_mod_cast hi
    have e := (TunnellGaussian.primary_iff _).mp hpr |>.2
    rw [← e₁,← e₂,show k*(4*(n:ℤ))+l*(4*n)=(k*n+l*n)*4 by ring] at e
    omega
  intro h
  change (aux n:ℂ)*((dilation n:ℂ)*(x:ℂ)) ∈ (twistPeriods n hn).lattice at h
  rw [mul_left_comm] at h
  obtain ⟨h1,h2⟩ := base_dilations n hn
  have h' := (TunnellCMScale.lattice_mem _ _ (dilation_ne n hn) h1 h2 _).mp h
  exact hout (by simpa [sub_mul] using sub_mem h' (aux_integral n hn x))
noncomputable def weight (n : ℕ) (r : Residues n) := charWeight n (liftResidue r)
noncomputable def traceUnit (n : ℕ) (hn : 0<n) (Z : ℂ) : ℂ := by
  classical
  letI : NeZero (4*n) := ⟨by omega⟩
  exact ∏ r ∈ univ.filter (fun r => weight n r ≠ 0),
    divisionProduct (twistPeriods n hn) (aux n) (Z+point n r) ^ weight n r
lemma division_nonzero (M : PeriodPair) (a : ℕ) [NeZero a] {z : ℂ} (hz : z∈regular M a) :
    divisionProduct M a z ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hs : z∉M.lattice := fun h => hz (mul_mem M a h)
  have ht : liftGrid M j∉M.lattice := (Finset.mem_filter.mp hj).2
  exact sub_ne_zero.mpr (fun h => ((LSG.Weierstrass.weierstrassP_eq_iff M ht hs).mp h).elim
    (sub_regular M hz j) (add_regular M hz j))
lemma division_diff (M : PeriodPair) (a : ℕ) [NeZero a] {z : ℂ} (hz : z∈regular M a) :
    DifferentiableAt ℂ (divisionProduct M a) z := by
  have hs : z∉M.lattice := fun h => hz (mul_mem M a h)
  exact .fun_finsetProd (fun j _ => ((hasDerivP M hs).sub_const _).differentiableAt)
theorem derivative_sum (n : ℕ) (hn : 0<n) :
    logDeriv (traceUnit n hn) 0 =
      letI : NeZero (4*n) := ⟨by omega⟩
      ∑ r : Residues n, (weight n r:ℂ)*
        (2*multiplicationZeta (twistPeriods n hn) (aux n) (point n r)) := by
  classical
  letI : NeZero (4*n) := ⟨by omega⟩
  letI : NeZero (aux n) := ⟨by unfold aux; omega⟩
  let M := twistPeriods n hn
  let f (r : Residues n) (Z : ℂ) := divisionProduct M (aux n) (Z+point n r)
  have he {r : Residues n} (hr : weight n r≠0) : (0:ℂ)+point n r ∈ regular M (aux n) := by
    simpa using shift_regular n hn r hr
  have hdiff {r : Residues n} (hr : weight n r≠0) : DifferentiableAt ℂ (f r) 0 := by
    change DifferentiableAt ℂ ((divisionProduct M (aux n)) ∘ (fun Z : ℂ => Z+point n r)) 0
    exact (division_diff M (aux n) (he hr)).comp 0 (differentiableAt_id.add_const _)
  have hnz {r : Residues n} (hr : weight n r≠0) : f r 0≠0 := division_nonzero M (aux n) (he hr)
  change logDeriv (fun Z => ∏ r ∈ univ.filter (fun r => weight n r≠0), f r Z ^ weight n r) 0 = _
  rw [logDeriv_prod (f := fun r Z => f r Z ^ weight n r) (s := univ.filter (fun r => weight n r≠0))
    (fun r hr => zpow_ne_zero _ (hnz (mem_filter.mp hr).2))
    (fun r hr => (hdiff (mem_filter.mp hr).2).zpow (.inl (hnz (mem_filter.mp hr).2)))]
  rw [← Finset.sum_filter_of_ne (p := fun r => weight n r≠0) (s := univ)
    (fun r _ h => by contrapose! h; simp [h])]
  apply Finset.sum_congr rfl
  intro r hr
  have h := (mem_filter.mp hr).2
  rw [logDeriv_fun_zpow (hdiff h)]
  congr 1
  change logDeriv ((divisionProduct M (aux n)) ∘ (fun Z : ℂ => Z+point n r)) 0 = _
  rw [logDeriv_comp (g := fun Z : ℂ => Z+point n r) (x := 0)
    (division_diff M (aux n) (he h)) (differentiableAt_id.add_const _),
    ((hasDerivAt_id' (0:ℂ)).add_const (point n r)).deriv,zero_add,mul_one,log_divisionProduct M _ (shift_regular n hn r h)]
end TunnellCMUnitTrace
end

/- TunnellCMTranscendental -/
section
namespace TunnellCMTranscendental
open Polynomial Set Complex LSG.Weierstrass
abbrev F := RatFunc ℚ
abbrev K := AlgebraicClosure F
noncomputable section
local instance : DecidableEq K := Classical.decEq _
noncomputable def Xgeneric : K := algebraMap F K RatFunc.X
lemma specialize {x : ℂ} (hx : Transcendental ℚ x) : ∃ φ : K →ₐ[ℚ] ℂ, φ Xgeneric=x := by
  let h : F →ₐ[ℚ] ℂ := IsFractionRing.liftAlgHom (transcendental_iff_injective.mp hx)
  obtain ⟨φ,hφ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := F)
    (E := K) (M := ℂ) h
  refine ⟨φ,?_⟩
  change φ.domRestrict F RatFunc.X = x
  change φ.domRestrict F = h at hφ
  rw [hφ,← RatFunc.algebraMap_X]
  simp only [h,IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
  exact aeval_X x
lemma values_fiber_countable (M : PeriodPair) (x : ℂ) :
    {z : ℂ | z∉M.lattice ∧ M.weierstrassP z=x}.Countable := by
  by_cases h : ∃ b : ℂ, b∉M.lattice ∧ M.weierstrassP b=x
  · obtain ⟨b,hb,rfl⟩ := h
    have hc := lattice_countable M
    refine ((hc.image (fun l : ℂ => l+b)).union (hc.image (fun l : ℂ => l-b))).mono ?_
    rintro z ⟨hz,he⟩
    rcases (weierstrassP_eq_iff M hb hz).mp he with h|h
    · exact Or.inl ⟨z-b,h,sub_add_cancel _ _⟩
    · exact Or.inr ⟨z+b,h,add_sub_cancel_right _ _⟩
  · apply countable_empty.mono
    exact fun z hz => (h ⟨z,hz⟩).elim
lemma generic_analytic_point (M : PeriodPair) (a : ℕ) (ha : 0<a) :
    ∃ z : ℂ, z∉M.lattice ∧ (a:ℂ)*z∉M.lattice ∧ Transcendental ℚ (M.weierstrassP z) := by
  let bad := ⋃ x ∈ {x : ℂ | IsAlgebraic ℚ x}, {z : ℂ | z∉M.lattice ∧ M.weierstrassP z=x}
  have hc : bad.Countable := (Algebraic.countable ℚ ℂ).biUnion (fun x _ => values_fiber_countable M x)
  have hn : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hD := (lattice_countable M).preimage (mul_right_injective₀ hn)
  let B := (bad ∪ (M.lattice : Set ℂ)) ∪ (fun x : ℂ => (a:ℂ)*x) ⁻¹' (M.lattice : Set ℂ)
  let : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have hb : B.Countable := (hc.union (lattice_countable M)).union hD
  obtain ⟨z,hz⟩ : ∃ z, z∉B := by
    by_contra! h
    exact not_countable_univ (α := ℂ) (hb.mono (fun z _ => h z))
  have h1 : z ∉ M.lattice := fun h => hz (Or.inl (Or.inr h))
  refine ⟨z,h1,fun h => hz (Or.inr h),fun he => hz (Or.inl (Or.inl ?_))⟩
  exact mem_iUnion₂.mpr ⟨_,he,h1,rfl⟩
noncomputable def E (n : ℕ) : WeierstrassCurve ℚ := ⟨0,0,0,-(n:ℚ)^2,0⟩
lemma model (n : ℕ) (k : Type*) [Field k] [CharZero k] :
    (E n).baseChange k = (⟨0,0,0,-(n:k)^2,0⟩ : WeierstrassCurve k) := by
  ext <;> simp [E,WeierstrassCurve.baseChange]
instance elliptic (n : ℕ) [NeZero n] : (E n).IsElliptic := by
  constructor
  have hn : (n:ℚ)≠0 := by exact_mod_cast NeZero.ne n
  have h : (E n).Δ=64*(n:ℚ)^6 := by
    simp [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  rw [h]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
noncomputable def Ygeneric (n : ℕ) : K :=
  (IsAlgClosed.exists_pow_nat_eq (Xgeneric^3-(n:K)^2*Xgeneric) zero_lt_two).choose
lemma generic_nonsingular (n : ℕ) [NeZero n] :
    ((E n).baseChange K).toAffine.Nonsingular Xgeneric (Ygeneric n) := by
  letI : ((E n).baseChange K).IsElliptic :=
    inferInstanceAs (((E n).map (algebraMap ℚ K)).IsElliptic)
  apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
  rw [WeierstrassCurve.Affine.equation_iff,model]
  have hY : Ygeneric n^2 = Xgeneric^3-(n:K)^2*Xgeneric :=
    (IsAlgClosed.exists_pow_nat_eq (Xgeneric^3-(n:K)^2*Xgeneric) zero_lt_two).choose_spec
  simpa only [zero_mul,zero_add,mul_zero,add_zero,neg_mul,sub_eq_add_neg] using hY
noncomputable def genericPoint (n : ℕ) [NeZero n] : ((E n).baseChange K).toAffine.Point :=
  .some _ _ (generic_nonsingular n)
open WeierstrassCurve.Affine (Point)
lemma generic_killed_iff (n a : ℕ) [NeZero n] {x y : ℂ} (hx : Transcendental ℚ x)
    (h : ((E n).baseChange ℂ).toAffine.Nonsingular x y) :
    a • genericPoint n = 0 ↔ a • (Point.some x y h) = 0 := by
  classical
  obtain ⟨φ,hφ⟩ := specialize hx
  let m := Point.map (W' := (E n).toAffine) φ
  have he : a • genericPoint n=0 ↔ a • m (genericPoint n)=0 := by
    rw [← map_nsmul,← map_zero m]
    exact (Point.map_injective (W' := (E n).toAffine) φ).eq_iff.symm
  rw [he]
  have e := (Point.X_eq_iff (h₁ := (((E n).toAffine.baseChange_nonsingular φ.injective ..).mpr
    (generic_nonsingular n))) (h₂ := h)).mp hφ
  change m (genericPoint n)=Point.some x y h ∨ m (genericPoint n)= -Point.some x y h at e
  rcases e with e|e
  · rw [e]
  · rw [e,smul_neg,neg_eq_zero]
noncomputable def killedAt (W : WeierstrassCurve ℂ) (a : ℕ) (x : ℂ) : Prop :=
  ∃ y, ∃ h : W.toAffine.Nonsingular x y, a • Point.some x y h=0
lemma uniform_killed (n a : ℕ) [NeZero n] {x : ℂ} (hx : Transcendental ℚ x)
    (h : killedAt ((E n).baseChange ℂ) a x) :
    ∀ {x' y' : ℂ}, Transcendental ℚ x' →
      ∀ h' : ((E n).baseChange ℂ).toAffine.Nonsingular x' y', a • Point.some x' y' h'=0 := by
  obtain ⟨y,h,he⟩ := h
  intro x' y' hx' h'
  exact (generic_killed_iff n a hx' h').mp ((generic_killed_iff n a hx h).mpr he)
lemma analytic_killed (M : PeriodPair) (a : ℕ) (z : ℂ) :
    a • expE M z = 0 ↔ (a:ℂ)*z ∈ M.lattice := by
  have e : expE M ((a:ℂ)*z) = a • expE M z := by
    simpa only [Int.cast_natCast,natCast_zsmul] using expE_intCast_mul M (a:ℤ) z
  rw [← e]
  by_cases h : (a:ℂ)*z∈M.lattice
  · simp [h,expE_of_mem M h]
  · rw [expE_of_notMem M h]
    simp [h]
theorem torsion_x_algebraic (n a : ℕ) (hn : 0<n) (ha : 0<a) {x : ℂ}
    (h : killedAt ((E n).baseChange ℂ) a x) : IsAlgebraic ℚ x := by
  classical
  by_contra hx
  letI : NeZero n := ⟨hn.ne'⟩
  let M := TunnellCMLemniscate.twistPeriods n hn
  have eqM : (E n).baseChange ℂ = curve M :=
    (model n ℂ).trans (TunnellCMLemniscate.curve_eq n hn).symm
  obtain ⟨v,hv,hav,hxv⟩ := generic_analytic_point M a ha
  have all := @uniform_killed n a _ x hx h
  rw [eqM] at all
  have hp := all hxv (nonsingular_weierstrassP M hv)
  rw [← expE_of_notMem M hv,analytic_killed] at hp
  exact hav hp
theorem division_x_algebraic (n a : ℕ) (hn : 0<n) (ha : 0<a) {z : ℂ}
    (hz : z∉(TunnellCMLemniscate.twistPeriods n hn).lattice)
    (haz : (a:ℂ)*z∈(TunnellCMLemniscate.twistPeriods n hn).lattice) :
    IsAlgebraic ℚ ((TunnellCMLemniscate.twistPeriods n hn).weierstrassP z) := by
  let M := TunnellCMLemniscate.twistPeriods n hn
  apply torsion_x_algebraic n a hn ha
  rw [(model n ℂ).trans (TunnellCMLemniscate.curve_eq n hn).symm]
  refine ⟨_,nonsingular_weierstrassP M hz,?_⟩
  rw [← expE_of_notMem M hz,analytic_killed]
  exact haz
end
end TunnellCMTranscendental
end

/- TunnellCMAlgebraicUnits -/
section
namespace TunnellCMAlgebraicUnits
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMDistribution TunnellCMUnitTrace
open TunnellCMEllipticUnit TunnellCoates TunnellCMLSeries TunnellCMCritical
variable (n : ℕ) (hn : 0<n)
lemma wp_mem {z : ℂ} {m : ℕ} (hm : 0 < m) (h : (m:ℂ)*z∈((twistPeriods n hn)).lattice) :
    ((twistPeriods n hn)).weierstrassP z ∈ (algebraicClosure ℚ ℂ) := by
  by_cases hz : z∈((twistPeriods n hn)).lattice
  · rw [show ((twistPeriods n hn)).weierstrassP z=0 from ((twistPeriods n hn)).weierstrassP_coe ⟨z,hz⟩]
    exact ((algebraicClosure ℚ ℂ)).zero_mem
  exact mem_algebraicClosure_iff.mpr (TunnellCMTranscendental.division_x_algebraic n m hn hm hz h)
lemma y_mem {z : ℂ} {m : ℕ} (hm : 0 < m) (h : (m:ℂ)*z∈((twistPeriods n hn)).lattice) (hz : z∉((twistPeriods n hn)).lattice) :
    ((twistPeriods n hn)).derivWeierstrassP z/2 ∈ (algebraicClosure ℚ ℂ) := by
  have hX := wp_mem n hn hm h
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have e := equation_weierstrassP (twistPeriods n hn) hz
  change (curve (twistPeriods n hn)).toAffine.Equation _ _ at e
  rw [curve_eq] at e
  rw [(TunnellCoates.E_equation (n:ℂ) _ _).mp e]
  exact mem_algebraicClosure_iff.mp (((algebraicClosure ℚ ℂ)).sub_mem (((algebraicClosure ℚ ℂ)).pow_mem hX (3:ℕ)) (((algebraicClosure ℚ ℂ)).mul_mem (((algebraicClosure ℚ ℂ)).pow_mem (((algebraicClosure ℚ ℂ)).natCast_mem n) 2) hX))
lemma conductor_point (r : Residues n) : ((4*n:ℕ):ℂ)*point n r∈((twistPeriods n hn)).lattice := by
  apply PeriodPair.mem_lattice.mpr
  let g := liftResidue r
  refine ⟨g.re,g.im,?_⟩
  change (g.re:ℂ)*(realPeriod n:ℂ)+g.im*(I*(realPeriod n:ℂ))= ((4*n:ℕ):ℂ)*((dilation n:ℂ)*(g:ℂ))
  rw [GaussianInt.toComplex_def]
  dsimp [dilation]
  push_cast
  have hN : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hN]
  <;> ring
end TunnellCMAlgebraicUnits
end

/- TunnellCMConductorOrder -/
section
namespace TunnellCMConductorOrder
open Complex LSG.Weierstrass LSG.LemniscateIndep TunnellCMLemniscate TunnellCMDistribution
open TunnellCMUnitTrace TunnellCMLSeries TunnellCMCritical TunnellCoates TunnellGaussian
lemma weight_coprime {n : ℕ} (r : Residues n) (hr : weight n r≠0) :
    (liftResidue r).norm.natAbs.Coprime (4*n) := by
  classical
  let g := liftResidue r
  change charWeight n g≠0 at hr
  have hp : Primary g := by by_contra h; exact hr (by simp [charWeight,h])
  have ho : Odd g.norm.natAbs := by by_contra h; exact hr (by simp [charWeight,hp,twistSign,h])
  have hn : jacobiSym n g.norm.natAbs≠0 := by simpa [charWeight,hp,twistSign,ho] using hr
  have hg : g.norm.natAbs≠0 := by intro h; rw [h] at ho; simpa using ho
  letI : NeZero g.norm.natAbs := ⟨hg⟩
  have e : (n:ℤ).gcd g.norm.natAbs=1 := by by_contra hh; exact hn (jacobiSym.eq_zero_iff_not_coprime.mpr hh)
  have ec : n.Coprime g.norm.natAbs := by simpa [Int.gcd_eq_natAbs] using e
  exact Nat.coprime_mul_iff_right.mpr ⟨by simpa using ho.coprime_two_right.pow_right 2,ec.symm⟩
variable (n : ℕ) (hn : 0<n)
theorem conductor_order (r : Residues n) (hr : weight n r≠0) :
    addOrderOf (expE (twistPeriods n hn) (point n r))=4*n := by
  let g := liftResidue r
  let f := 4*n
  have hf : (f:ℂ)≠0 := by exact_mod_cast (show f≠0 by dsimp [f]; omega)
  have hω : (realPeriod n:ℂ)≠0 := ofReal_ne_zero.mpr (realPeriod_pos (by exact_mod_cast hn)).ne'
  have hpt : point n r=(realPeriod n:ℂ)*(g:ℂ)/(f:ℂ) := by
    dsimp [f,point,dilation,g]
    push_cast
    ring
  have hg : IsCoprime g (f:GaussianInt) := by
    have h := (weight_coprime r hr).isCoprime.map (Int.castRingHom GaussianInt)
    have hg0 : g∣(g.norm.natAbs:GaussianInt) := by
      rw [GaussianInt.natCast_natAbs_norm,Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    apply IsCoprime.of_isCoprime_of_dvd_left _ hg0
    simpa [g,f] using h
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    apply (TunnellCMTranscendental.analytic_killed (twistPeriods n hn) _ _).mpr
    exact TunnellCMAlgebraicUnits.conductor_point n hn r
  · let k := addOrderOf (expE (twistPeriods n hn) (point n r))
    have e := (TunnellCMTranscendental.analytic_killed (twistPeriods n hn) k _).mp (addOrderOf_nsmul_eq_zero _)
    rw [hpt,mem_lattice_sq (a := realPeriod n) rfl rfl] at e
    obtain ⟨u,v,he⟩ := e
    let b : GaussianInt := ⟨u,v⟩
    have hd : (f:GaussianInt)∣(k:GaussianInt)*g := by
      refine ⟨b,GaussianInt.toComplex_inj.mp ?_⟩
      change GaussianInt.toComplex _=GaussianInt.toComplex _
      rw [map_mul,map_mul,map_natCast,map_natCast]
      change (k:ℂ)*(g:ℂ)=(f:ℂ)*(b:ℂ)
      rw [GaussianInt.toComplex_def' u v]
      field_simp [hf] at he
      simpa only [mul_comm] using he.symm
    have e' := hg.symm.dvd_of_dvd_mul_right hd
    obtain ⟨b,hb⟩ := e'
    have hh : (k:ℤ)=(f:ℤ)*b.re := by simpa using congrArg Zsqrtd.re hb
    exact_mod_cast (show (f:ℤ)∣(k:ℤ) from ⟨_,hh⟩)
end TunnellCMConductorOrder
end

/- TunnellCMTorus -/
section
namespace TunnellCMTorus
open Complex Filter Set LSG.Weierstrass
open scoped Topology PeriodPair
theorem exists_wp (M : PeriodPair) (x : ℂ) : ∃ z ∉ M.lattice, M.weierstrassP z=x := by
  classical
  by_contra! h
  let f (z : ℂ) := if z∈M.lattice then 0 else (M.weierstrassP z-x)⁻¹
  have hp (z : ℂ) (l : M.lattice) : f (z+l)=f z := by
    simp [f,M.weierstrassP_add_coe,M.lattice.add_mem_iff_left l.property]
  let g (z : ℂ) := z^2/(1+z^2*(M.weierstrassPExcept 0 z-x))
  have h₀ : DifferentiableAt ℂ g 0 := by
    have hD := (M.analyticAt_weierstrassPExcept 0).differentiableAt
    apply (differentiableAt_id.pow 2).div ((differentiableAt_const (c := (1:ℂ))).add
      ((differentiableAt_id.pow 2).mul (hD.sub_const x)))
    simp
  have he : f =ᶠ[𝓝 (0:ℂ)] g := by
    filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases hzero : z=0
    · simp [hzero,f,g]
    have hz' : z∉M.lattice := fun hm => hz ⟨hm,by simpa using hzero⟩
    have e : M.weierstrassP z=M.weierstrassPExcept 0 z+1/z^2 := by
      rw [← M.weierstrassPExcept_add ⟨0,M.lattice.zero_mem⟩]
      simp
    simp only [f,if_neg hz',g,e]
    have hdiv : M.weierstrassPExcept 0 z+1/z^2-x=(1+z^2*(M.weierstrassPExcept 0 z-x))/z^2 := by
      field_simp
      <;> ring
    rw [hdiv,inv_div]
  have f0 := h₀.congr_of_eventuallyEq he
  have hd : Differentiable ℂ f := by
    intro w
    by_cases hw : w∈M.lattice
    · let l : M.lattice := ⟨w,hw⟩
      have f0' : DifferentiableAt ℂ f (w-w) := by simpa using f0
      have D := f0'.comp (f := fun z : ℂ => z-w) w (differentiableAt_id.sub_const w)
      apply D.congr_of_eventuallyEq
      filter_upwards with z
      simpa [Function.comp_def,l] using hp (z-w) l
    · apply ((M.differentiableOn_weierstrassP.differentiableAt
        (M.isClosed_lattice.isOpen_compl.mem_nhds hw)).sub_const x).inv (sub_ne_zero.mpr (h w hw)) |>.congr_of_eventuallyEq
      filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hw] with z hz using if_neg hz
  have hb := (IsZLattice.isCompact_range_of_periodic M.lattice _ hd.continuous
    (fun z w hw => hp z ⟨w,hw⟩)).isBounded
  have eq0 := hd.apply_eq_apply_of_bounded hb (M.ω₁/2) 0
  simp only [f,if_neg M.ω₁_div_two_notMem_lattice,Submodule.zero_mem,if_true,inv_eq_zero,sub_eq_zero] at eq0
  exact h _ M.ω₁_div_two_notMem_lattice eq0
theorem exp_surjective (M : PeriodPair) : Function.Surjective (expE M) := by
  intro P
  cases P with
  | zero => exact ⟨0,expE_zero M⟩
  | some x y hy =>
    obtain ⟨z,hz,hx⟩ := exists_wp M x
    have e := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := nonsingular_weierstrassP M hz) (h₂ := hy)).mp hx
    rw [← expE_of_notMem M hz] at e
    rcases e with he|he
    · exact ⟨z,he⟩
    · exact ⟨-z,by rw [expE_neg,he,neg_neg]⟩
end TunnellCMTorus
end

/- TunnellCMDivisor -/
section
namespace TunnellCMDivisor
open LSG.Weierstrass TunnellCMEllipticUnit TunnellCMDistribution Filter Set Complex
open scoped Topology
noncomputable section
open Classical in
def mult (L : PeriodPair) (z : ℂ) : ℤ := if z∈L.lattice then 1 else 0
lemma sigma_order (L : PeriodPair) (z : ℂ) : meromorphicOrderAt (sigma L) z=(mult L z:WithTop ℤ) := by
  classical
  have h := (differentiable_sigma L).analyticAt z
  rw [h.meromorphicOrderAt_eq]
  by_cases hz : z∈L.lattice
  · rw [h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ((sigma_eq_zero_iff L).mpr hz) (deriv_sigma_ne_zero_of_mem L hz)]
    simp [mult,hz]
  · rw [h.analyticOrderAt_eq_zero.mpr (sigma_ne_zero L hz)]
    simp [mult,hz]
theorem pair_order (L : PeriodPair) {u : ℂ} (hu : u∉L.lattice) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ => L.weierstrassP w-L.weierstrassP u) z =
    ((mult L (z-u)+mult L (z+u)-2*mult L z:ℤ):WithTop ℤ) := by
  obtain ⟨c,hc,he⟩ := sigma_identity L hu
  let f (x : ℂ) := c*(sigma L (x-u)*sigma L (x+u))/sigma L x^2
  have h : (fun w : ℂ => L.weierstrassP w-L.weierstrassP u) =ᶠ[𝓝[≠]z] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z)] with w hw hw'
    have e : w∉L.lattice := by simp_all
    exact (eq_div_iff (pow_ne_zero 2 (sigma_ne_zero L e))).mpr (he w e)
  have hS := (differentiable_sigma L).analyticAt
  have hm : MeromorphicAt (fun w : ℂ => sigma L (w-u)) z := ((hS (z-u)).comp (f := fun w : ℂ => w-u) (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w-u) z)).meromorphicAt
  have hp : MeromorphicAt (fun w : ℂ => sigma L (w+u)) z := ((hS (z+u)).comp (f := fun w : ℂ => w+u) (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w+u) z)).meromorphicAt
  rw [meromorphicOrderAt_congr h]
  change meromorphicOrderAt ((fun _ : ℂ => c)*((fun w : ℂ => sigma L (w-u))*(fun w : ℂ => sigma L (w+u)))/(sigma L)^2) z = _
  rw [meromorphicOrderAt_div ((MeromorphicAt.const _ _).mul (hm.mul hp)) ((hS _).meromorphicAt.pow _),
    meromorphicOrderAt_mul (MeromorphicAt.const _ _) (hm.mul hp),meromorphicOrderAt_mul hm hp,
    meromorphicOrderAt_pow (hS _).meromorphicAt,meromorphicOrderAt_const,if_neg hc,
    meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt,meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  simp only [sigma_order,zero_add]
  push_cast
  simp [two_mul,two_nsmul]
theorem product_order (L : PeriodPair) (a : ℕ) (z : ℂ) :
    meromorphicOrderAt (divisionProduct L a) z =
    ((∑ j ∈ divisionGrid L a, (mult L (z-liftGrid L j)+mult L (z+liftGrid L j)-2*mult L z):ℤ):WithTop ℤ) := by
  classical
  have h j (_ : j∈divisionGrid L a) : MeromorphicAt (fun w => L.weierstrassP w-L.weierstrassP (liftGrid L j)) z :=
    (L.meromorphic_weierstrassP z).sub (.const _ _)
  unfold divisionProduct
  rw [meromorphicOrderAt_fun_prod h]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  exact pair_order L (Finset.mem_filter.mp hj).2 z
lemma mult_sub_period (L : PeriodPair) {w : ℂ} (hw : w∈L.lattice) (z : ℂ) : mult L (z-w)=mult L z := by
  classical
  simp [mult,L.lattice.sub_mem_iff_left hw]
lemma mult_neg (L : PeriodPair) (z : ℂ) : mult L (-z)=mult L z := by
  classical
  simp [mult,neg_mem_iff]
lemma grid_sum (L : PeriodPair) (a : ℕ) [NeZero a] (z : ℂ) :
    (∑ j : Grid a, mult L (z-liftGrid L j))=mult L ((a:ℂ)*z) := by
  classical
  by_cases hz : (a:ℂ)*z∈L.lattice
  · obtain ⟨⟨j,w⟩,he⟩ := (gridEquiv L a).surjective ⟨_,hz⟩
    have e := (coe_gridEquiv L a j w).symm.trans (congrArg Subtype.val he)
    have ha : (a:ℂ)≠0 := by exact_mod_cast NeZero.ne a
    have ew : (w:ℂ)+liftGrid L j=z := mul_left_cancel₀ ha e
    rw [Finset.sum_eq_single j]
    · have hj : z-liftGrid L j∈L.lattice := by rw [← ew,add_sub_cancel_right]; exact w.property
      simp [mult,hj,hz]
    · intro b _ hb
      have h' : z-liftGrid L b∉L.lattice := by
        intro hm
        let w' : L.lattice := ⟨z-liftGrid L b,hm⟩
        have hE : gridEquiv L a (b,w')=gridEquiv L a (j,w) := by
          apply Subtype.ext
          simp only [coe_gridEquiv,ew,w',sub_add_cancel]
        exact hb (congrArg Prod.fst ((gridEquiv L a).injective hE))
      simp [mult,h']
    · simp
  · rw [Finset.sum_eq_zero (fun j _ => ?_)]
    · simp [mult,hz]
    · simp [mult,sub_regular L (show z∈regular L a from hz) j]
theorem order_formula (L : PeriodPair) (a : ℕ) [NeZero a] (z : ℂ) :
    meromorphicOrderAt (divisionProduct L a) z =
      ((2*mult L ((a:ℂ)*z)-2*(a:ℤ)^2*mult L z:ℤ):WithTop ℤ) := by
  classical
  rw [product_order]
  apply congrArg ((↑) : ℤ→WithTop ℤ)
  let term (j: Grid a) := mult L (z-liftGrid L j)+mult L (z+liftGrid L j)-2*mult L z
  change ∑ j ∈ divisionGrid L a,term j=_
  rw [divisionGrid,Finset.sum_filter_of_ne (fun j _ e => ?_)]
  · simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,grid_sum]
    have eq (j : Grid a) : mult L (z+liftGrid L j)=mult L (-z-liftGrid L j) := by
      rw [show -z-liftGrid L j= -(z+liftGrid L j) by ring,mult_neg]
    simp only [eq,grid_sum,mul_neg,mult_neg]
    ring
  · dsimp [term] at e
    by_contra! hm
    rw [mult_sub_period L hm,show z+liftGrid L j=z-(-liftGrid L j) by ring,
      mult_sub_period L (L.lattice.neg_mem hm)] at e
    exact e (by ring)
end
end TunnellCMDivisor
end

/- TunnellCMMeromorphicPeriod -/
section
namespace TunnellCMMeromorphicPeriod
open Complex Filter Set
open scoped Topology
theorem constant (L : PeriodPair) (f : ℂ→ℂ) (hf : Meromorphic f)
    (hord : ∀ z, meromorphicOrderAt f z=0) (per : ∀ z (t : L.lattice), f (z+t)=f z) :
    ∃ c:ℂ, c≠0 ∧ ∀ z, AnalyticAt ℂ f z → f z=c := by
  let g := toMeromorphicNFOn f Set.univ
  have hM : MeromorphicOn f Set.univ := fun z _ => hf z
  have hG (z : ℂ) : MeromorphicNFAt g z := meromorphicNFOn_toMeromorphicNFOn f Set.univ (Set.mem_univ z)
  have ho (z : ℂ) : meromorphicOrderAt g z=0 :=
    (meromorphicOrderAt_toMeromorphicNFOn hM (Set.mem_univ _)).trans (hord z)
  have ha (z : ℂ) : AnalyticAt ℂ g z := (hG z).meromorphicOrderAt_nonneg_iff_analyticAt.mp (le_of_eq (ho z).symm)
  have hne (z : ℂ) : g z≠0 := (hG z).meromorphicOrderAt_eq_zero_iff.mp (ho z)
  have hgf (z : ℂ) : g =ᶠ[𝓝[≠] z] f := hM.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)
  have eqv {z : ℂ} (hf' : AnalyticAt ℂ f z) : g z=f z :=
    tendsto_nhds_unique_of_eventuallyEq (ha z).continuousAt.continuousWithinAt hf'.continuousAt.continuousWithinAt (hgf z)
  have hper (z : ℂ) (t : L.lattice) : g (z+t)=g z := by
    let shift (w : ℂ) := w+t
    have hs : Tendsto shift (𝓝[≠] z) (𝓝[≠] (z+t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨((continuous_id.add continuous_const).continuousAt : ContinuousAt shift z).continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact fun e => hw ((add_left_inj _).mp e)
    have e : (g ∘ shift) =ᶠ[𝓝[≠] z] g := by
      filter_upwards [(hgf (z+t)).comp_tendsto hs,hgf z] with w h1 h2
      exact h1.trans ((per w t).trans h2.symm)
    exact tendsto_nhds_unique_of_eventuallyEq (((ha (z+t)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).comp hs)
      (ha z).continuousAt.continuousWithinAt e
  have hd : Differentiable ℂ g := fun z => (ha z).differentiableAt
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice _ hd.continuous (fun z w hw => hper z ⟨w,hw⟩)).isBounded
  exact ⟨g 0,hne 0,fun z hz => (eqv hz).symm.trans (hd.apply_eq_apply_of_bounded hb z 0)⟩
end TunnellCMMeromorphicPeriod
end

/- TunnellLocalCM -/
section
namespace TunnellLocalCM
open TunnellCoates
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [DecidableEq K] (n i : K) (hi : i^2 = -1) [(E n).IsElliptic]
include hi in
private lemma inn : i≠0 := by
  intro h
  rw [h,zero_pow (by decide)] at hi
  simpa using hi
include hi in
private lemma ini : i⁻¹ = -i := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination -hi
noncomputable def cmI : (E n).toAffine.Point → (E n).toAffine.Point
  | .zero => .zero
  | .some x y H => Affine.Point.mk ((E_equation n (-x) (i*y)).mpr (by
      rw [mul_pow, hi, (E_equation n x y).mp H.1]
      ring))
lemma cm_negY (x y : K) : (E n).toAffine.negY x y = -y := by simp [E,Affine.negY]
include hi in
lemma cm_slope (x z y t : K) :
    (E n).toAffine.slope (-x) (-z) (i*y) (i*t) = -i*(E n).toAffine.slope x z y t := by
  by_cases h : x=z
  · subst z
    by_cases ht : y = -t
    · rw [Affine.slope_of_Y_eq rfl (by simp only [cm_negY,ht,mul_neg]), Affine.slope_of_Y_eq rfl (by simpa only [cm_negY] using ht)]
      simp
    · have ht' : i*y ≠ (E n).toAffine.negY (-x) (i*t) := by
        rw [cm_negY, ← mul_neg, ne_eq, mul_right_inj' (inn i hi)]
        exact ht
      rw [Affine.slope_of_Y_ne rfl ht', Affine.slope_of_Y_ne rfl (by simpa only [cm_negY] using ht)]
      simp only [cm_negY]
      simp only [E,mul_zero,zero_mul,sub_zero,add_zero,sub_neg_eq_add,neg_sq,
        ← mul_add,div_eq_mul_inv, mul_inv_rev, ini i hi]
      ring
  · rw [Affine.slope_of_X_ne (fun e => h (neg_inj.mp e)), Affine.slope_of_X_ne h]
    rw [← mul_sub, show -x - -z = -(x-z) by ring, div_neg]
    ring
include hi in
lemma cm_addX (x z s : K) :
    (E n).toAffine.addX (-x) (-z) (-i*s) = -(E n).toAffine.addX x z s := by
  simp [Affine.addX,E,mul_pow,hi]
  ring
include hi in
lemma cm_addY (x z y s : K) :
    (E n).toAffine.addY (-x) (-z) (i*y) (-i*s) = i*(E n).toAffine.addY x z y s := by
  simp only [Affine.addY,Affine.negAddY,cm_addX n i hi,cm_negY]
  ring
noncomputable def gaussianI : AddMonoid.End (E n).toAffine.Point where
  toFun := cmI n i hi
  map_zero' := rfl
  map_add' P Q := by
    cases P with
    | zero => simp [show Affine.Point.zero = (0:(E n).toAffine.Point) from rfl, cmI]
    | some x y H =>
      cases Q with
      | zero => simp [show Affine.Point.zero = (0:(E n).toAffine.Point) from rfl, cmI]
      | some z t H' =>
        by_cases h : x=z ∧ y=(E n).toAffine.negY z t
        · rw [Affine.Point.add_of_Y_eq h.1 h.2]
          change 0 = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
          rw [Affine.Point.add_of_Y_eq (congrArg Neg.neg h.1) (by simp only [h.2,cm_negY,mul_neg])]
        · have ht : ¬ (-x = -z ∧ i*y = (E n).toAffine.negY (-z) (i*t)) := by
            simpa only [neg_inj, cm_negY, ← mul_neg, mul_right_inj' (inn i hi)] using h
          rw [Affine.Point.add_some h]
          change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
          rw [Affine.Point.add_some ht]
          simp only [Affine.Point.some.injEq,cm_slope n i hi,cm_addX n i hi,cm_addY n i hi,and_self]
end TunnellLocalCM
end

/- TunnellKummer -/
section
namespace TunnellKummer
open WeierstrassCurve
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable (W : WeierstrassCurve F)
abbrev CurvePoints (W : WeierstrassCurve F) (L : Type*) [Field L] [Algebra F L] := (W.baseChange L).toAffine.Point
variable [DecidableEq L]
noncomputable def act (σ : (L ≃ₐ[F] L)) : (CurvePoints W L) →+ (CurvePoints W L) := Affine.Point.map (W' := W.toAffine) σ.toAlgHom
lemma act_mul (σ τ : (L ≃ₐ[F] L)) (P : (CurvePoints W L)) : act W (σ*τ) P = act W σ (act W τ P) := by
  exact (Affine.Point.map_map τ.toAlgHom σ.toAlgHom P).symm
lemma act_one (P : (CurvePoints W L)) : act W (1 : (L ≃ₐ[F] L)) P = P := by cases P <;> rfl
lemma act_inv_apply (τ : (L ≃ₐ[F] L)) (P : (CurvePoints W L)) : act W τ (act W τ⁻¹ P) = P := by
  rw [← act_mul, mul_inv_cancel, act_one]
variable (φ : (CurvePoints W L) →+ (CurvePoints W L)) (Q : (CurvePoints W L))
variable (hφ : ∀ (σ : (L ≃ₐ[F] L)) (T : (CurvePoints W L)), φ (act W σ T) = act W σ (φ T))
variable (hP : ∀ σ : (L ≃ₐ[F] L), act W σ (φ Q) = φ Q)
include hφ hP in
lemma translation_mem (σ : (L ≃ₐ[F] L)) : act W σ Q - Q ∈ φ.ker := by
  change φ (act W σ Q - Q) = 0
  rw [map_sub,hφ,hP,sub_self]
noncomputable def rationalPoints (K : IntermediateField F L) : AddSubgroup (CurvePoints W L) :=
  (Affine.Point.map (W' := W.toAffine) K.val).range
lemma rationalPoints_some {K : IntermediateField F L} {x y : L}
    (h : (W.baseChange L).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ rationalPoints W K ↔ x∈K ∧ y∈K := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero => cases hP
    | some a b hq =>
      change Affine.Point.some (a:L) (b:L) _ = _ at hP
      have hc := Affine.Point.some.inj hP
      exact ⟨hc.1 ▸ a.property, hc.2 ▸ b.property⟩
  · rintro ⟨hx,hy⟩
    let a : K := ⟨x,hx⟩
    let b : K := ⟨y,hy⟩
    have h' : (W.baseChange K).toAffine.Nonsingular a b :=
      (W.toAffine.baseChange_nonsingular K.val.injective a b).mp h
    exact ⟨Affine.Point.some a b h',rfl⟩
include hφ in
 

theorem divisionField_normal [Normal F L] {u v : L}
    (hQ : (W.baseChange L).toAffine.Nonsingular u v)
    (hP' : ∀ σ : (L ≃ₐ[F] L), act W σ (φ (Affine.Point.some u v hQ)) = φ (Affine.Point.some u v hQ))
    (ht : φ.ker ≤ rationalPoints W (IntermediateField.adjoin F {u,v})) :
    Normal F (IntermediateField.adjoin F {u,v}) := by
  let K := IntermediateField.adjoin F {u,v}
  let S := rationalPoints W K
  let R := Affine.Point.some u v hQ
  have hR : R∈S := (rationalPoints_some W hQ).mpr
    ⟨IntermediateField.subset_adjoin F _ (by simp), IntermediateField.subset_adjoin F _ (by simp)⟩
  apply IntermediateField.normal_iff_forall_map_le'.mpr
  intro σ
  have hd := ht (translation_mem W φ R hφ hP' σ)
  have hσ : act W σ R ∈ S := by simpa using S.add_mem hd hR
  have he := (rationalPoints_some W _).mp hσ
  rw [IntermediateField.adjoin_map,IntermediateField.adjoin_le_iff]
  rintro x ⟨y,hy,rfl⟩
  rcases hy with (rfl|hy)
  · exact he.1
  · obtain rfl := Set.mem_singleton_iff.mp hy
    exact he.2
end TunnellKummer
end

/- TunnellGaussianEnd -/
section
namespace TunnellGaussianEnd
variable {A : Type*} [AddCommGroup A]
def endo (I : A→+A) (a b : ℤ) : A→+A := a • AddMonoidHom.id _ + b • I
lemma endo_apply (I : A→+A) (a b : ℤ) (x:A) : endo I a b x=a•x+b•I x := rfl
end TunnellGaussianEnd
end

/- TunnellGaussianBase -/
section
namespace TunnellGaussianEnd
open TunnellCoates TunnellKummer WeierstrassCurve
variable {K : Type*} [Field K] [DecidableEq K]
private def quarterFun {W : WeierstrassCurve K} [W.IsElliptic] {n : K} (hW : W=E n)
    (i:K) (hi : i^2= -1) : W.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i*y) (by
    subst W
    apply Affine.equation_iff_nonsingular.mp
    apply (E_equation _ _ _).mpr
    rw [mul_pow,hi,(E_equation _ _ _).mp h.1]; ring)
noncomputable def quarter {W : WeierstrassCurve K} [W.IsElliptic] {n : K} (hW : W=E n)
    (i:K) (hi:i^2 = -1) : W.toAffine.Point →+ W.toAffine.Point where
  toFun := quarterFun hW i hi
  map_zero' := rfl
  map_add' x y := by
    subst W
    have he : quarterFun (n:=n) rfl i hi = TunnellLocalCM.gaussianI n i hi := by funext P; cases P <;> rfl
    rw [he,map_add]
variable {F L : Type*} [Field F] [Field L] [Algebra F L] [DecidableEq F] [DecidableEq L]
lemma base_E (n:F) : (E n).baseChange L=E (algebraMap F L n) := by
  ext <;> simp [WeierstrassCurve.baseChange,E]
noncomputable def baseI (n i:F) [(E n).IsElliptic] (hi:i^2= -1) :
    CurvePoints (E n) L →+ CurvePoints (E n) L := by
  letI : ((E n).baseChange L).IsElliptic := by change ((E n).map (algebraMap F L)).IsElliptic; infer_instance
  exact quarter (base_E (L:=L) n) (algebraMap F L i) (by simpa only [map_pow,map_neg,map_one] using congrArg (algebraMap F L) hi)
lemma act_baseI (n i:F) [(E n).IsElliptic] (hi:i^2= -1) (σ:L≃ₐ[F]L) (x:CurvePoints (E n) L) :
    baseI n i hi (act (E n) σ x)=act (E n) σ (baseI n i hi x) := by
  cases x with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    constructor
    · exact (map_neg σ x).symm
    · change algebraMap F L i * σ y = σ ((algebraMap F L i)*y)
      rw [map_mul,σ.commutes]
end TunnellGaussianEnd
end

/- TunnellCMToricDivision -/
section
namespace TunnellCMToricDivision
open Complex LSG.Weierstrass LSG.LemniscateIndep TunnellCMLemniscate TunnellCMDistribution
open TunnellCoates TunnellGaussianEnd
noncomputable section
local instance (M : PeriodPair) : (curve M).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (curve_Δ_ne_zero M)⟩
variable (n : ℕ) (hn : 0<n)
def rot := quarter (n := (n:ℂ)) (curve_eq n hn) I I_sq
lemma rot_exp (z : ℂ) : rot n hn (expE (twistPeriods n hn) z)=expE (twistPeriods n hn) (I*z) := by
  by_cases hz : z∈((twistPeriods n hn)).lattice
  · rw [expE_of_mem (twistPeriods n hn) hz,expE_of_mem (twistPeriods n hn) (I_mul_mem rfl rfl hz),map_zero]
  have hi : I*z ∉ ((twistPeriods n hn)).lattice := by
    intro h
    have e := I_mul_mem (a := realPeriod n) (L := (twistPeriods n hn)) rfl rfl h
    rw [← mul_assoc,I_mul_I,neg_one_mul] at e
    exact hz (neg_mem_iff.mp e)
  have hp := weierstrassP_I_mul (a := realPeriod n) (L := (twistPeriods n hn)) rfl rfl
  have d1 := (hasDerivP (twistPeriods n hn) hi).comp z ((hasDerivAt_id' z).const_mul I)
  have d2 := (hasDerivP (twistPeriods n hn) hz).neg
  have d2' : HasDerivAt (((twistPeriods n hn)).weierstrassP ∘ (fun w : ℂ => I*w)) (-((twistPeriods n hn)).derivWeierstrassP z) z := by
    apply d2.congr_of_eventuallyEq
    filter_upwards with w using hp w
  have ed := d1.unique d2'
  simp only [mul_one] at ed
  have ey : I*(((twistPeriods n hn)).derivWeierstrassP z/2)=((twistPeriods n hn)).derivWeierstrassP (I*z)/2 := by
    linear_combination I/2*ed - (((twistPeriods n hn)).derivWeierstrassP (I*z)/2)*I_sq
  rw [expE_of_notMem (twistPeriods n hn) hz,expE_of_notMem (twistPeriods n hn) hi]
  change WeierstrassCurve.Affine.Point.some _ _ _ = WeierstrassCurve.Affine.Point.some _ _ _
  exact some_eq_some (twistPeriods n hn) (hp z).symm ey
def action (a : GaussianInt) : AddMonoid.End (curveA (twistPeriods n hn)).Point :=
  a.re • AddMonoidHom.id _ + a.im • rot n hn
theorem action_exp (a : GaussianInt) (z : ℂ) :
    action n hn a (expE (twistPeriods n hn) z)=expE (twistPeriods n hn) ((a:ℂ)*z) := by
  change a.re • expE (twistPeriods n hn) z+a.im • rot n hn (expE (twistPeriods n hn) z)=_
  rw [rot_exp,← expE_intCast_mul,← expE_intCast_mul,← expE_add,GaussianInt.toComplex_def]
  congr 1
  ring
end
end TunnellCMToricDivision
end

/- TunnellCMGaussianCRT -/
section
namespace TunnellCMGaussianCRT
open TunnellGaussian
lemma coprime_conj {p : ℕ} (hp : p.Prime) (h2 : p≠2) {z : GaussianInt} (hn : z.norm.natAbs=p) :
    IsCoprime z (star z) := by
  apply (norm_prime hp hn).coprime_iff_not_dvd.mpr
  intro h
  have he : z+star z=((2*z.re:ℤ):GaussianInt) := by ext <;> simp [two_mul]
  have hd : z ∣ ((2*z.re:ℤ):GaussianInt) := he ▸ dvd_add (dvd_refl z) h
  obtain ⟨w,hw⟩ := hd
  have h := congrArg (fun a : GaussianInt => a.norm.natAbs) hw
  have e : (2*z.re.natAbs)^2=p*w.norm.natAbs := by
    have he : Zsqrtd.norm (2:GaussianInt)=4 := by decide
    simp [Zsqrtd.norm_intCast,Int.natAbs_mul,hn,he,sq] at h ⊢
    nlinarith
  have hpow := hp.dvd_of_dvd_pow (show p∣(2*z.re.natAbs)^2 from ⟨_,e⟩)
  have hdv : p∣z.re.natAbs := (hp.dvd_mul.mp hpow).resolve_left
    (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hn' : z.re.natAbs^2+z.im.natAbs^2=p := by simpa [GaussianInt.natAbs_norm_eq,sq] using hn
  have hz : z.re.natAbs=0 := by
    by_contra hh
    have he := Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hdv
    have hp2 := hp.two_le
    nlinarith [sq_nonneg (z.im.natAbs:ℤ),Nat.pow_le_pow_left he 2]
  rw [hz] at hn'
  simp at hn'
  exact Nat.Prime.not_prime_pow (by decide : 2≤2) (hn' ▸ hp)
lemma real_representative {a : GaussianInt} (hc : IsCoprime a (star a)) (b : GaussianInt) :
    ∃ k : ℤ, a∣(b-(k:GaussianInt)) := by
  obtain ⟨u,v,huv⟩ := hc
  let c := b*(v*star a)
  have hreal : ((2*c.re:ℤ):GaussianInt)=c+star c := by ext <;> simp [two_mul]
  refine ⟨2*c.re,?_⟩
  rw [hreal]
  have h1 : a∣(b-c) := by
    refine ⟨b*u,?_⟩
    dsimp [c]
    linear_combination -b*huv
  have h2 : a∣star c := by
    refine ⟨star v*star b,?_⟩
    simp [c,mul_comm,mul_left_comm,mul_assoc]
  simpa [sub_sub] using dvd_sub h1 h2
lemma int_annihilator {a : GaussianInt} (hc : IsCoprime a (star a)) (k : ℤ) :
    a∣(k:GaussianInt) ↔ a.norm∣k := by
  constructor
  · rintro ⟨v,hv⟩
    have hs : star a∣(k:GaussianInt) := ⟨star v,by simpa [mul_comm] using congrArg star hv⟩
    obtain ⟨w,hw⟩ := hc.mul_dvd ⟨v,hv⟩ hs
    rw [← Zsqrtd.norm_eq_mul_conj] at hw
    exact ⟨w.re,by simpa using congrArg Zsqrtd.re hw⟩
  · rintro ⟨l,rfl⟩
    rw [Int.cast_mul,Zsqrtd.norm_eq_mul_conj,mul_assoc]
    exact dvd_mul_right _ _
theorem prime_power_real {p : ℕ} (hp : p.Prime) (h2 : p≠2) {z : GaussianInt} (hn : z.norm.natAbs=p)
    (r : ℕ) : (∀ b : GaussianInt, ∃ k : ℤ, z^r ∣ b-k) ∧
      ∀ k : ℤ, z^r∣(k:GaussianInt) ↔ (p:ℤ)^r∣k := by
  have hc : IsCoprime (z^r) (star (z^r)) := by simpa using (coprime_conj hp h2 hn).pow (m := r) (n := r)
  refine ⟨real_representative hc,fun k => ?_⟩
  have en : (z^r).norm=z.norm^r := map_pow Zsqrtd.normMonoidHom z r
  rw [int_annihilator hc,en,← GaussianInt.abs_natCast_norm z,hn]
end TunnellCMGaussianCRT
end

/- TunnellCMTorsionOrder -/
section
namespace TunnellCMTorsionOrder
open Complex LSG.Weierstrass LSG.LemniscateIndep TunnellCMToricDivision TunnellCMLemniscate TunnellCoates
variable (n : ℕ) (hn : 0<n)
lemma zero_iff (z : ℂ) : expE (twistPeriods n hn) z=0 ↔ z∈((twistPeriods n hn)).lattice := by
  by_cases h : z∈((twistPeriods n hn)).lattice
  · simp [expE_of_mem (twistPeriods n hn) h,h]
  · simp [expE_of_notMem (twistPeriods n hn) h,h]
noncomputable def generator (a : GaussianInt) : (curveA (twistPeriods n hn)).Point := expE (twistPeriods n hn) ((realPeriod n:ℂ)/(a:ℂ))
lemma annihilator {a : GaussianInt} (ha : a≠0) (b : GaussianInt) :
    action n hn b (generator n hn a)=0 ↔ a∣b := by
  have ah : (a:ℂ)≠0 := fun e => ha (GaussianInt.toComplex_eq_zero.mp e)
  have oh : (realPeriod n:ℂ)≠0 := ofReal_ne_zero.mpr (realPeriod_pos (by exact_mod_cast hn)).ne'
  rw [generator,action_exp,zero_iff,mem_lattice_sq (a := realPeriod n) rfl rfl]
  constructor
  · rintro ⟨k,l,he⟩
    refine ⟨⟨k,l⟩,GaussianInt.toComplex_inj.mp ?_⟩
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_def' k l]
    field_simp [ah] at he
    simpa only [mul_comm] using he.symm
  · rintro ⟨q,rfl⟩
    refine ⟨q.re,q.im,?_⟩
    rw [GaussianInt.toComplex_mul,GaussianInt.toComplex_def q]
    field_simp [ah]
    <;> ring
lemma add_action (b c : GaussianInt) (P : (curveA (twistPeriods n hn)).Point) :
    action n hn (b-c) P=action n hn b P-action n hn c P := by
  obtain ⟨z,rfl⟩ := TunnellCMTorus.exp_surjective (twistPeriods n hn) P
  rw [action_exp,action_exp,action_exp,GaussianInt.toComplex_sub,sub_mul,sub_eq_add_neg,expE_add,expE_neg]
  rfl
lemma int_action (k : ℤ) (P : (curveA (twistPeriods n hn)).Point) : action n hn (k:GaussianInt) P=k • P := by
  change ((k:GaussianInt).re) • P+((k:GaussianInt).im) • rot n hn P=k • P
  simp
lemma generator_orbit {a : GaussianInt} (ha : a≠0) (P : (curveA (twistPeriods n hn)).Point)
    (hp : action n hn a P=0) : ∃ b, action n hn b (generator n hn a)=P := by
  obtain ⟨z,rfl⟩ := TunnellCMTorus.exp_surjective (twistPeriods n hn) P
  rw [action_exp,zero_iff,mem_lattice_sq (a := realPeriod n) rfl rfl] at hp
  obtain ⟨k,l,h⟩ := hp
  refine ⟨⟨k,l⟩,?_⟩
  rw [generator,action_exp,GaussianInt.toComplex_def']
  congr 1
  have ah : (a:ℂ)≠0 := fun e => ha (GaussianInt.toComplex_eq_zero.mp e)
  field_simp [ah]
  linear_combination h
theorem split_generator {p : ℕ} (hp : p.Prime) (h2 : p≠2) {a : GaussianInt} (h : a.norm.natAbs=p)
    (r : ℕ) : ∃ T : (curveA (twistPeriods n hn)).Point, action n hn (a^r) T=0 ∧
      addOrderOf T=p^r ∧ ∀ P, action n hn (a^r) P=0 → ∃ k : ℤ, k • T=P := by
  have ha0 : a≠0 := by intro he; subst a; exact hp.ne_zero (by simpa using h.symm)
  have ha := pow_ne_zero r ha0
  let T := generator n hn (a^r)
  obtain ⟨hc,hd⟩ := TunnellCMGaussianCRT.prime_power_real hp h2 h r
  have hz (k : ℤ) : k • T=0 ↔ (p:ℤ)^r∣k := by rw [← int_action,annihilator n hn ha,hd]
  refine ⟨T,(annihilator n hn ha _).mpr dvd_rfl,?_,?_⟩
  · apply Nat.dvd_antisymm
    · rw [addOrderOf_dvd_iff_nsmul_eq_zero,← natCast_zsmul,hz,Nat.cast_pow]
    · have e := (hz (addOrderOf T)).mp (by simp)
      exact_mod_cast e
  · intro P hP
    obtain ⟨b,hb⟩ := generator_orbit n hn ha P hP
    obtain ⟨k,hk⟩ := hc b
    have he := (annihilator n hn ha _).mpr hk
    rw [add_action,sub_eq_zero,int_action] at he
    exact ⟨k,he.symm.trans hb⟩
end TunnellCMTorsionOrder
end

/- TunnellCMNormDistribution -/
section
namespace TunnellCMNormDistribution
open LSG.Weierstrass Complex Filter Set TunnellCMLemniscate TunnellCMDivisor
open TunnellCMToricDivision TunnellCMTorsionOrder TunnellCMEllipticUnit TunnellCMDistribution
noncomputable section
open Classical in
def delta {A : Type*} [Zero A] (x:A) : ℤ := if x=0 then 1 else 0
open Classical in
lemma sum_delta {A : Type*} [AddCommGroup A] (H : AddSubgroup A) [Fintype H] (X:A) :
    (∑ t:H,delta (X+(t:A)))=(if X∈H then 1 else 0:ℤ) := by
  by_cases h : X∈H
  · let s : H := ⟨-X,H.neg_mem h⟩
    rw [Finset.sum_eq_single s,if_pos h]
    · simp [s,delta]
    · intro b _ hb
      simp only [delta,ite_eq_right_iff,one_ne_zero,false_implies,imp_false]
      intro e
      exact hb (Subtype.ext (eq_neg_of_add_eq_zero_right e))
    · simp
  · rw [if_neg h,Finset.sum_eq_zero]
    intro t _
    simp only [delta,ite_eq_right_iff,one_ne_zero,imp_false]
    intro he
    exact h ((eq_neg_of_add_eq_zero_left he) ▸ H.neg_mem t.2)
variable (n : ℕ) (hn : 0<n)
abbrev kernel (q : GaussianInt) := (action n hn q).ker
lemma mult_eq (z:ℂ) : mult (twistPeriods n hn) z=delta (expE (twistPeriods n hn) z) := by
  classical
  simp only [mult,delta,zero_iff]
lemma sum_mult (q : GaussianInt) [Fintype (kernel n hn q)]
    (φ : kernel n hn q ≃ kernel n hn q) (t : kernel n hn q → ℂ)
    (ht : ∀ i, expE (twistPeriods n hn) (t i)=(φ i).val) (z : ℂ) :
    (∑ i, mult (twistPeriods n hn) (z+t i))=mult (twistPeriods n hn) ((q:ℂ)*z) := by
  classical
  simp only [mult_eq,expE_add,ht,← action_exp]
  rw [φ.sum_comp (fun j : kernel n hn q => delta (expE (twistPeriods n hn) z+j.val)),sum_delta,delta]
  rfl
lemma gram_card {p : ℕ} (hp:p.Prime) (h2:p≠2) {q:GaussianInt} (h:q.norm.natAbs=p) :
    Nat.card (kernel n hn q)=p := by
  obtain ⟨T,ht,ho,hg⟩ := split_generator n hn hp h2 h 1
  simp only [pow_one] at ht ho hg
  have he : kernel n hn q=AddSubgroup.zmultiples T := by
    ext P
    constructor
    · intro hP
      exact AddSubgroup.mem_zmultiples_iff.mpr (hg P hP)
    · intro hP
      obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hP
      change action n hn q (k • T)=0
      rw [map_zsmul,ht,zsmul_zero]
  rw [he,Nat.card_zmultiples,ho]
lemma nsmul_exp (a:ℕ) (z:ℂ) : expE (twistPeriods n hn) ((a:ℂ)*z)=a • expE (twistPeriods n hn) z := by
  simpa only [Int.cast_natCast,natCast_zsmul] using expE_intCast_mul (twistPeriods n hn) (a:ℤ) z
lemma norm_orders (q:GaussianInt) [Fintype (kernel n hn q)] (a:ℕ) [NeZero a]
    (hc : (Nat.card (kernel n hn q)).Coprime a) (t : kernel n hn q→ℂ)
    (ht : ∀ i, expE (twistPeriods n hn) (t i)=i.val) (z:ℂ) :
    (∑ i, (2*mult (twistPeriods n hn) ((a:ℂ)*(z+t i))-2*(a:ℤ)^2*mult (twistPeriods n hn) (z+t i)))=
      2*mult (twistPeriods n hn) ((a:ℂ)*((q:ℂ)*z))-2*(a:ℤ)^2*mult (twistPeriods n hn) ((q:ℂ)*z) := by
  let V := kernel n hn q
  let φ : V≃V := Equiv.ofBijective (fun A : V => a • A) hc.nsmul_right_bijective
  have hφ (i:V) : expE (twistPeriods n hn) ((a:ℂ)*t i)=(φ i).val := by rw [nsmul_exp,ht]; rfl
  simp only [mul_add,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [sum_mult n hn q φ (fun i => (a:ℂ)*t i) hφ,sum_mult n hn q (Equiv.refl _) t ht]
  rw [mul_left_comm (q:ℂ) (a:ℂ)]
lemma cm_lattice (q:GaussianInt) {x:ℂ} (hx:x∈((twistPeriods n hn)).lattice) : (q:ℂ)*x∈((twistPeriods n hn)).lattice := by
  rw [← zero_iff,← action_exp,(zero_iff n hn x).mpr hx,map_zero]
lemma division_meromorphic (M:PeriodPair) (a:ℕ) (z:ℂ) : MeromorphicAt (divisionProduct M a) z := by
  unfold divisionProduct
  exact .fun_prod (fun j _ => (M.meromorphic_weierstrassP z).sub (.const _ _))
private lemma prod_analytic {ι:Type*} (s:Finset ι) (f:ι→ℂ→ℂ) (z:ℂ) (h:∀ i∈s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w => ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma division_analytic (M:PeriodPair) (a:ℕ) {z:ℂ} (hz:z∉M.lattice) : AnalyticAt ℂ (divisionProduct M a) z := by
  unfold divisionProduct
  exact prod_analytic _ _ _ (fun j _ => (M.analyticOnNhd_weierstrassP z hz).sub analyticAt_const)
lemma division_periodic (M:PeriodPair) (a:ℕ) (z:ℂ) {w:ℂ} (hw:w∈M.lattice) :
    divisionProduct M a (z+w)=divisionProduct M a z := by
  simp only [divisionProduct,M.weierstrassP_add_coe z ⟨w,hw⟩]
private lemma div_nonzero (M : PeriodPair) (a : ℕ) [NeZero a] {z : ℂ} (hz : z∈regular M a) :
    divisionProduct M a z ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hs : z∉M.lattice := fun h => hz (mul_mem M a h)
  have ht : liftGrid M j∉M.lattice := (Finset.mem_filter.mp hj).2
  exact sub_ne_zero.mpr (fun h => ((LSG.Weierstrass.weierstrassP_eq_iff M ht hs).mp h).elim
    (sub_regular M hz j) (add_regular M hz j))
theorem norm_constant (q:GaussianInt) (hq:q≠0) [Fintype (kernel n hn q)] (a:ℕ) [NeZero a]
    (hc : (Nat.card (kernel n hn q)).Coprime a) (t : kernel n hn q→ℂ)
    (ht : ∀ i, expE (twistPeriods n hn) (t i)=i.val) :
    ∃ c:ℂ, c≠0 ∧ ∀ z : ℂ, (q:ℂ)*z∈regular (twistPeriods n hn) a →
      (∏ i, divisionProduct (twistPeriods n hn) a (z+t i))=c*divisionProduct (twistPeriods n hn) a ((q:ℂ)*z) := by
  classical
  let D := divisionProduct (twistPeriods n hn) a
  let h (i : kernel n hn q) (z:ℂ) := D (z+t i)
  let g (z:ℂ) := D ((q:ℂ)*z)
  let F (z:ℂ) := (∏ i,h i z)/g z
  have hq' : (q:ℂ)≠0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  have dq (z:ℂ) : HasDerivAt (fun w:ℂ => (q:ℂ)*w) (q:ℂ) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (q:ℂ)
  have hm (i : kernel n hn q) (z:ℂ) : MeromorphicAt (h i) z :=
    (division_meromorphic (twistPeriods n hn) a (z+t i)).comp_analyticAt (g := fun w:ℂ => w+t i) (by fun_prop)
  have gm (z:ℂ) : MeromorphicAt g z :=
    (division_meromorphic (twistPeriods n hn) a ((q:ℂ)*z)).comp_analyticAt (g := fun w:ℂ => (q:ℂ)*w) (by fun_prop)
  have fm : Meromorphic F := fun z => (MeromorphicAt.fun_prod (fun i _ => hm i z)).div (gm z)
  have ord (z:ℂ) : meromorphicOrderAt F z=0 := by
    change meromorphicOrderAt ((fun w:ℂ => ∏ i,h i w)/g) z=0
    rw [meromorphicOrderAt_div (.fun_prod (fun i _ => hm i z)) (gm z),meromorphicOrderAt_fun_prod (fun i _ => hm i z)]
    have eo (i : kernel n hn q) : meromorphicOrderAt (h i) z=meromorphicOrderAt D (z+t i) :=
      meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := D) (c := t i) (x := z)
    have eg : meromorphicOrderAt g z=meromorphicOrderAt D ((q:ℂ)*z) :=
      meromorphicOrderAt_comp_of_deriv_ne_zero (f := D) (g := fun w:ℂ => (q:ℂ)*w) (by fun_prop) (by rw [(dq z).deriv]; exact hq')
    simp only [eo,eg,D,order_formula,← WithTop.coe_sum]
    rw [norm_orders n hn q a hc t ht z]
    exact LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top (WithTop.coe_ne_top)
  have per (z:ℂ) (s:((twistPeriods n hn)).lattice) : F (z+s)=F z := by
    dsimp only [F,h,g,D]
    simp only [add_right_comm z (s:ℂ),division_periodic (twistPeriods n hn) a _ s.property,mul_add,division_periodic (twistPeriods n hn) a _ (cm_lattice n hn q s.property)]
  obtain ⟨c,hc0,H⟩ := TunnellCMMeromorphicPeriod.constant (twistPeriods n hn) F fm ord per
  refine ⟨c,hc0,fun z hz => ?_⟩
  have hgz : (q:ℂ)*z∉((twistPeriods n hn)).lattice := fun hh => hz (mul_mem (twistPeriods n hn) a hh)
  have gt : g z≠0 := div_nonzero (twistPeriods n hn) a hz
  apply (div_eq_iff gt).mp
  apply H
  have e (i : kernel n hn q) : (q:ℂ)*t i∈((twistPeriods n hn)).lattice := by
    rw [← zero_iff,← action_exp,ht]
    exact i.property
  have hh (i : kernel n hn q) : z+t i∉((twistPeriods n hn)).lattice := by
    intro he
    have he' := cm_lattice n hn q he
    rw [mul_add] at he'
    exact hgz (((twistPeriods n hn)).lattice.add_mem_iff_left (e i) |>.mp he')
  have hd (i) : AnalyticAt ℂ (h i) z :=
    (division_analytic (twistPeriods n hn) a (hh i)).comp (f := fun w:ℂ => w+t i) (by fun_prop)
  exact (prod_analytic Finset.univ h z (fun i _ => hd i)).div
    ((division_analytic (twistPeriods n hn) a hgz).comp (f := fun w:ℂ => (q:ℂ)*w) (by fun_prop)) gt
end
end TunnellCMNormDistribution
end

/- TunnellCMUnitDistribution -/
section
namespace TunnellCMUnitDistribution
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMNormDistribution
open TunnellCMEllipticUnit TunnellCMDistribution
noncomputable section
def weighted {ι : Type*} (L : PeriodPair) (a : ℕ) (s : Finset ι) (w : ι → ℤ)
    (y : ι → ℂ) (z : ℂ) : ℂ :=
  ∏ i ∈ s, divisionProduct L a (z + y i) ^ w i
private theorem prod_const {ι : Type*} (s : Finset ι) (w : ι → ℤ) {c : ℂ} (hc : c ≠ 0) :
    (∏ i ∈ s, c ^ w i) = c ^ (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, zpow_add₀ hc]
variable (n : ℕ) (hn : 0 < n)
theorem distribution {ι : Type*} (q : GaussianInt) (hq : q ≠ 0) [Fintype (kernel n hn q)]
    (a : ℕ) [NeZero a] (hc : (Nat.card (kernel n hn q)).Coprime a)
    (t : kernel n hn q → ℂ) (ht : ∀ j, expE (twistPeriods n hn) (t j) = j.val)
    (s : Finset ι) (w : ι → ℤ) (hw : ∑ i ∈ s, w i = 0) (y y' : ι → ℂ)
    (hy : ∀ i ∈ s, (q : ℂ) * y i - y' i ∈ ((twistPeriods n hn)).lattice)
    (z : ℂ) (hz : ∀ i ∈ s, (q : ℂ) * (z + y i) ∈ regular (twistPeriods n hn) a) :
    (∏ j, weighted (twistPeriods n hn) a s w y (z + t j)) = weighted (twistPeriods n hn) a s w y' ((q : ℂ) * z) := by
  classical
  obtain ⟨c, hc0, H⟩ := norm_constant n hn q hq a hc t ht
  unfold weighted
  rw [Finset.prod_comm]
  have e (i : ι) (hi : i ∈ s) :
      (∏ j, divisionProduct (twistPeriods n hn) a (z + t j + y i) ^ w i) =
        c ^ w i * divisionProduct (twistPeriods n hn) a ((q : ℂ) * z + y' i) ^ w i := by
    simp_rw [add_right_comm z (t _) (y i)]
    rw [Finset.prod_zpow,H (z + y i) (hz i hi),mul_zpow,mul_add]
    rw [show (q : ℂ) * z + (q : ℂ) * y i =
      ((q : ℂ) * z + y' i) + ((q : ℂ) * y i - y' i) by ring]
    rw [division_periodic (twistPeriods n hn) a _ (hy i hi)]
  rw [Finset.prod_congr rfl e,Finset.prod_mul_distrib,prod_const s w hc0,hw,zpow_zero,one_mul]
theorem inverse_scalar {f : ℕ} (q : GaussianInt) (h : q.norm.natAbs.Coprime f) :
    ∃ b : GaussianInt, ∃ k : ℤ, (q : ℂ) * (b : ℂ) = 1 + (k : ℂ) * (f : ℂ) := by
  let p := q.norm.natAbs
  let A := Nat.gcdA p f
  let B := Nat.gcdB p f
  have he : (1 : ℤ) = (p : ℤ) * A + (f : ℤ) * B := by
    simpa only [A,B,p,h.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab p f
  have qq : q * star q = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj,GaussianInt.natCast_natAbs_norm]
  refine ⟨(A : GaussianInt) * star q,-B,?_⟩
  have e : (q : ℂ) * ((star q : GaussianInt) : ℂ) = (p : ℂ) := by
    simpa using congrArg (fun x : GaussianInt => (x : ℂ)) qq
  have eb : (q : ℂ) * (((A : GaussianInt) * star q : GaussianInt) : ℂ) = (p : ℂ) * (A : ℂ) := by
    rw [GaussianInt.toComplex_mul,mul_left_comm, e]
    simp [mul_comm]
  rw [eb, Int.cast_neg]
  have hh := congrArg (fun x : ℤ => (x : ℂ)) he
  push_cast at hh
  linear_combination -hh
lemma regular_of_sub {a : ℕ} {x y : ℂ} (hy : y ∈ regular (twistPeriods n hn) a)
    (hxy : x-y ∈ ((twistPeriods n hn)).lattice) : x ∈ regular (twistPeriods n hn) a := by
  intro hx
  have he := ((twistPeriods n hn)).lattice.sub_mem hx (mul_mem (twistPeriods n hn) a hxy)
  apply hy
  simpa only [mul_sub,sub_sub_cancel] using he
end
end TunnellCMUnitDistribution
end

/- TunnellCMTraceDistribution -/
section
namespace TunnellCMTraceDistribution
open Complex LSG.Weierstrass TunnellCMLemniscate TunnellCMNormDistribution
open TunnellCMEllipticUnit TunnellCMDistribution TunnellCMCritical TunnellCMUnitTrace
open TunnellCMUnitDistribution TunnellCMLSeries TunnellGaussian
noncomputable section
variable (n : ℕ) (hn : 0 < n)
def forward (c : GaussianInt) (r : Residues n) : Residues n :=
  (c.re*r.1-c.im*r.2,c.im*r.1+c.re*r.2)
lemma forward_residue (c z : GaussianInt) : forward n c (residue n z) = residue n (c*z) := by
  ext <;> simp [forward,residue] <;> ring
lemma forward_mul (b c : GaussianInt) (r : Residues n) :
    forward n b (forward n c r) = forward n (b*c) r := by
  ext <;> simp [forward] <;> ring
lemma forward_inv (q b : GaussianInt) (k : ℤ)
    (hb : (q : ℂ)*(b : ℂ)=1+(k : ℂ)*((4*n : ℕ) : ℂ)) (r : Residues n) :
    forward n (q*b) r = r := by
  have he : q*b = 1+(k : GaussianInt)*((4*n : ℕ) : GaussianInt) := by
    apply GaussianInt.toComplex_injective
    simpa only [map_mul,map_add,map_natCast,map_intCast,map_one] using hb
  rw [he]
  have e : (4 : ZMod (4*n)) * n = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (4*n)
  ext <;> simp [forward,e]
def perm (q : GaussianInt) (h : q.norm.natAbs.Coprime (4*n)) : Equiv.Perm (Residues n) := by
  let b := (inverse_scalar q h).choose
  let k := (inverse_scalar q h).choose_spec.choose
  have hk := (inverse_scalar q h).choose_spec.choose_spec
  exact ⟨forward n q,forward n b,
    fun r => by rw [forward_mul,mul_comm b q]; exact forward_inv n q b k hk r,
    fun r => by rw [forward_mul]; exact forward_inv n q b k hk r⟩
lemma perm_apply (q : GaussianInt) (h : q.norm.natAbs.Coprime (4*n)) (r : Residues n) :
    perm n q h r = forward n q r := rfl
lemma shift (q : GaussianInt) (r : Residues n) :
    (q : ℂ)*point n r - point n (forward n q r) ∈ ((twistPeriods n hn)).lattice := by
  have e := coe_sub_mem n hn
    (x := q*liftResidue r) (y := liftResidue (forward n q r))
    (by rw [← forward_residue,residue_lift hn,residue_lift hn])
  obtain ⟨h₁,h₂⟩ := base_dilations n hn
  have h := (TunnellCMScale.lattice_mem _ _ (dilation_ne n hn) h₁ h₂ _).mpr e
  simpa only [point,mul_sub,GaussianInt.toComplex_mul,mul_left_comm (dilation n : ℂ) (q : ℂ)] using h
include hn in
lemma weight_forward (q : GaussianInt) (hq : Primary q) (r : Residues n) :
    weight n (forward n q r) = twistSign n q.norm.natAbs * weight n r := by
  unfold weight
  rw [charWeight_residue n (z := liftResidue (forward n q r)) (w := q*liftResidue r)
    (by rw [residue_lift hn,← forward_residue,residue_lift hn])]
  classical
  simp only [charWeight,primary_mul_iff hq,Zsqrtd.norm_mul,Int.natAbs_mul,twistSign_mul]
  split_ifs <;> ring
lemma signed {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hc : p.Coprime (4*n)) :
    twistSign n p * twistSign n p = 1 := by
  have hd : (n : ℤ).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs,Int.natAbs_natCast] using
      (hc.coprime_dvd_right (dvd_mul_left n 4)).symm
  rw [twistSign,if_pos (hp.odd_of_ne_two h2)]
  rcases jacobiSym.eq_one_or_neg_one hd with h|h <;> rw [h] <;> norm_num
private lemma unfilter {ι : Type*} [Fintype ι] (w : ι → ℤ) (g : ι → ℂ) :
    (∏ i ∈ Finset.univ.filter (fun i => w i ≠ 0), g i ^ w i) = ∏ i, g i ^ w i := by
  apply Finset.prod_filter_of_ne
  intro i _ hi h
  exact hi (by simp [h])
/-- The original Gaussian elliptic-unit distribution identity of @ysanatomic
(#8960), with the weight cancellation proved for odd squarefree twists. -/
theorem norm_trace_odd {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (q : GaussianInt) (hq : q.norm.natAbs = p) (hpr : Primary q)
    (hf : p.Coprime (4*n)) (ha : p.Coprime (aux n)) (hs : Squarefree n) (ho : Odd n) (h1 : 1<n)
    [Fintype (kernel n hn q)] (t : kernel n hn q → ℂ) (ht : ∀ j, expE (twistPeriods n hn) (t j) = j.val)
    (z : ℂ) (hz : ∀ r : Residues n, weight n r ≠ 0 →
      (q : ℂ)*(z + point n r) ∈ regular (twistPeriods n hn) (aux n)) :
    (∏ j, traceUnit n hn (z+t j)) = traceUnit n hn ((q : ℂ)*z) ^ twistSign n p := by
  classical
  letI : NeZero (4*n) := ⟨by omega⟩
  letI : NeZero (aux n) := ⟨by unfold aux; omega⟩
  let s := Finset.univ.filter (fun r : Residues n => weight n r ≠ 0)
  let e := perm n q (hq ▸ hf)
  let D r := divisionProduct (twistPeriods n hn) (aux n) ((q : ℂ)*z+point n r)
  have he (r : Residues n) : weight n (e r) = twistSign n p * weight n r := by
    simpa only [e,perm_apply,hq] using weight_forward n hn q hpr r
  have hsq := signed n hp h2 hf
  have hw : ∑ r ∈ s, weight n r = 0 := by
    rw [Finset.sum_filter_ne_zero]
    exact BSDOddCMWeights.weight_sum_zero n hs ho h1
  have q0 : q ≠ 0 := by rintro rfl; exact hp.ne_zero (by simpa using hq.symm)
  have H := distribution n hn q q0 (aux n) (by rw [gram_card n hn hp h2 hq]; exact ha)
    t ht s (weight n) hw (point n) (fun r => point n (e r))
    (fun r _ => shift n hn q r) z (fun r hr => hz r (Finset.mem_filter.mp hr).2)
  change (∏ j, weighted (twistPeriods n hn) (aux n) s (weight n) (point n) (z+t j)) = _
  rw [H]
  change (∏ r ∈ s, D (e r) ^ weight n r) = (∏ r ∈ s, D r ^ weight n r) ^ twistSign n p
  rw [unfilter,unfilter,← Finset.prod_zpow,← Equiv.prod_comp e (fun r => (D r ^ weight n r) ^ twistSign n p)]
  apply Finset.prod_congr rfl
  intro r _
  rw [← zpow_mul,he,mul_right_comm,hsq,one_mul]
end
end TunnellCMTraceDistribution
end
