import Mathlib

/-! A scale factor in every p-adic distance makes the upper output digits a
permutation of the parameter residues. The finite CRT then protects all the
prescribed valuations of a single descending product. The block-of-carries
lemma is from the finite progression extraction for Erdős 396. -/
namespace Erdos396.PellSupply
open Finset

/-- Any consecutive block of e forced Kummer inequalities contributes at least e. -/
theorem valuation_of_carry_interval {p m t e : ℕ} (hp : p.Prime)
    (h : ∀ k, 1 ≤ k → k ≤ e → p^(t+k) ≤ 2*(m % p^(t+k))) :
    e ≤ m.centralBinom.factorization p := by
  let b := max (t+e+1) (Nat.log p (m+m)+1)
  have hlog : Nat.log p (m+m) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hs : Ico (t+1) (t+e+1) ⊆
      (Ico 1 b).filter (fun i => p^i ≤ m%p^i + m%p^i) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    simpa only [show t+(i-t)=i by omega, two_mul] using h (i-t) (by omega) (by omega)
  simpa using Finset.card_le_card hs

/-- A block of b digits equal to p−1 above the first e digits forces b carries. -/
theorem carries_of_quotient {p n e b : ℕ} (hp : p.Prime) (h : p^b ∣ n/p^e + 1) :
    b ≤ n.centralBinom.factorization p := by
  apply valuation_of_carry_interval (t := e) hp
  intro k hk hkb
  let q := p^k
  have hq : 2 ≤ q := by
    apply hp.two_le.trans
    simpa [q] using (Nat.pow_le_pow_right hp.pos hk : p^1 ≤ p^k)
  have hd : q ∣ n/p^e + 1 := (Nat.pow_dvd_pow p hkb).trans h
  have hm : n/p^e + 1 ≡ (q-1)+1 [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : n/p^e % q = (q-1)%q := Nat.ModEq.add_right_cancel' 1 hm
  have hr : n/p^e % q = q-1 := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  have hmul := Nat.mul_div_le (n % (p^e*q)) (p^e)
  rw [Nat.mod_mul_right_div_self,hr] at hmul
  rw [pow_add]
  change p^e*q ≤ 2*(n % (p^e*q))
  calc
    p^e*q ≤ p^e*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(p^e*(q-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hmul

/-- The exact valuation hypothesis is stated only on unequal inputs in the
natural order. This avoids applying natural factorization to a zero distance. -/
def Scales (f : ℕ→ℕ) (p c : ℕ) : Prop :=
  ∀ s t : ℕ, s<t → (f t-f s).factorization p = c+(t-s).factorization p

theorem congruence_iff {f : ℕ→ℕ} (hf : StrictMono f) {p c : ℕ} (hp : p.Prime)
    (hs : Scales f p c) (h s t : ℕ) :
    f s ≡ f t [MOD p^(c+h)] ↔ s ≡ t [MOD p^h] := by
  have ordered {i j : ℕ} (hij : i<j) :
      f i ≡ f j [MOD p^(c+h)] ↔ i ≡ j [MOD p^h] := by
    rw [Nat.modEq_iff_dvd' (hf hij).le,Nat.modEq_iff_dvd' hij.le,
      hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt (hf hij)),
      hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hij),hs i j hij]
    omega
  rcases lt_trichotomy s t with hst|rfl|hts
  · exact ordered hst
  · exact ⟨fun _=>Nat.ModEq.rfl,fun _=>Nat.ModEq.rfl⟩
  · exact ⟨fun H=>(ordered hts|>.mp H.symm).symm,fun H=>(ordered hts|>.mpr H.symm).symm⟩

theorem low_congruence {f : ℕ→ℕ} (hf : StrictMono f) {p c : ℕ} (hp : p.Prime)
    (hs : Scales f p c) (s t : ℕ) : f s ≡ f t [MOD p^c] := by
  simpa using (congruence_iff hf hp hs 0 s t).mpr (by simpa only [pow_zero] using Nat.modEq_one (a:=s) (b:=t))

theorem upper_digits_iff {f : ℕ→ℕ} (hf : StrictMono f) {p c : ℕ} (hp : p.Prime)
    (hs : Scales f p c) (h s t : ℕ) :
    f s/p^c ≡ f t/p^c [MOD p^h] ↔ s ≡ t [MOD p^h] := by
  rw [←congruence_iff hf hp hs h s t,pow_add]
  constructor
  · intro hq
    have hlow : f s%p^c=f t%p^c := low_congruence hf hp hs s t
    have he := (hq.mul_left' (p^c)).add_left (f s%p^c)
    rwa [Nat.mod_add_div,hlow,Nat.mod_add_div] at he
  · intro hfull
    have he := congrArg (fun z=>z/p^c) (show f s%(p^c*p^h)=f t%(p^c*p^h) from hfull)
    simpa only [Nat.ModEq,Nat.mod_mul_right_div_self] using he

/-- Every desired block of upper digits determines precisely one parameter
class modulo p^h. This includes the binary case and the empty block. -/
theorem unique_digit_class {f : ℕ→ℕ} (hf : StrictMono f) {p c : ℕ} (hp : p.Prime)
    (hs : Scales f p c) (h digit : ℕ) :
    ∃! a : Fin (p^h), f a.val/p^c ≡ digit [MOD p^h] := by
  let g (a : Fin (p^h)) : Fin (p^h) := ⟨f a.val/p^c % p^h,Nat.mod_lt _ (pow_pos hp.pos _)⟩
  have hinj : Function.Injective g := by
    intro a b he
    have hm := (upper_digits_iff hf hp hs h a.val b.val).mp (congrArg Fin.val he)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hm)
  obtain ⟨a,ha⟩ := (Finite.injective_iff_surjective.mp hinj) (⟨digit%p^h,Nat.mod_lt _ (pow_pos hp.pos _)⟩ : Fin (p^h))
  refine ⟨a,congrArg Fin.val ha,?_⟩
  intro b hb
  apply hinj
  apply Fin.ext
  exact hb.trans (congrArg Fin.val ha).symm

theorem stable_order {a b p c : ℕ} (hp : p.Prime) (ha : a≠0) (hb : b≠0)
    (h : a ≡ b [MOD p^c]) (hv : b.factorization p<c) : a.factorization p=b.factorization p := by
  have below (k : ℕ) (hk : k≤c) : k≤a.factorization p ↔ k≤b.factorization p := by
    rw [←hp.pow_dvd_iff_le_factorization ha,←hp.pow_dvd_iff_le_factorization hb]
    exact h.dvd_iff (Nat.pow_dvd_pow p hk)
  have h1 := (below (b.factorization p) hv.le).mpr le_rfl
  by_contra hn
  have h2 := (below (b.factorization p+1) (by omega)).mp (by omega)
  omega

private theorem desc_congr {a b m : ℕ} (h : a ≡ b [MOD m]) (L : ℕ) (ha : L≤a) (hb : L≤b) :
    a.descFactorial L ≡ b.descFactorial L [MOD m] := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ]
    exact (Nat.ModEq.sub (by omega : L≤a) (by omega : L≤b) h (Nat.ModEq.rfl (a:=L))).mul
      (ih (by omega) (by omega))

/-- The common difference in parameter space is exactly the product of the
prime powers required by the initial descending valuation at the chosen base. -/
theorem progression_of_scaling {f : ℕ→ℕ} (hf : StrictMono f) (L : ℕ) (hL : L≤f 0)
    (S : Finset ℕ) (c : ℕ→ℕ) (hp : ∀ p∈S,p.Prime)
    (hd : ∀ p∈S,((f 0).descFactorial L).factorization p < c p)
    (hs : ∀ p∈S, Scales f p (c p)) :
    let V := fun p=>((f 0).descFactorial L).factorization p
    let D := ∏ p ∈ S,p^V p
    0<D ∧ ∃ a<D, ∀ i : ℕ, ∀ p∈S,
      ((f (a+D*i)).descFactorial L).factorization p = V p ∧
      V p ≤ (f (a+D*i)).centralBinom.factorization p := by
  classical
  let V := fun p=>((f 0).descFactorial L).factorization p
  let q := fun p=>p^V p
  let D := ∏ p ∈ S,q p
  have hq : ∀ p∈S, 0<q p := fun p hpS=>pow_pos (hp p hpS).pos _
  have hD : 0<D := prod_pos hq
  have witness (p : ℕ) (hmem : p∈S) : ∃ a : ℕ,
      f a/p^(c p) ≡ q p-1 [MOD q p] := by
    obtain ⟨a,ha,_⟩ := unique_digit_class hf (hp p hmem) (hs p hmem) (V p) (q p-1)
    exact ⟨a,ha⟩
  let rows := fun p => if hmem : p∈S then (witness p hmem).choose else 0
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime q) :=
    fun p hpm t htm hpt => Nat.coprime_pow_primes _ _ (hp p hpm) (hp t htm) hpt
  let a := Nat.chineseRemainderOfFinset rows q S (fun p h=>(hq p h).ne') pp
  refine ⟨hD,a.val,Nat.chineseRemainderOfFinset_lt_prod _ _ _ _,?_⟩
  intro i p hmem
  let t := a.val+D*i
  have htt : a.val+D*i ≡ rows p [MOD q p] := by
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_prod_of_mem q hmem) i)
    simpa using (a.property p hmem).add hz
  have hr := (witness p hmem).choose_spec
  have hr' : f (rows p)/p^(c p) ≡ q p-1 [MOD q p] := by simpa only [rows,dif_pos hmem] using hr
  have ht := ((upper_digits_iff hf (hp p hmem) (hs p hmem) (V p) t (rows p)).mpr htt).trans hr'
  have hcarry : q p ∣ f t /p^(c p)+1 := by
    have he := ht.add_right 1
    rw [Nat.sub_add_cancel (hq p hmem)] at he
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modulus_modEq_zero (n:=q p)))
  refine ⟨?_,carries_of_quotient (hp p hmem) hcarry⟩
  have hlt := hL.trans (hf.monotone (Nat.zero_le t))
  exact stable_order (hp p hmem) (Nat.descFactorial_pos.mpr hlt).ne' (Nat.descFactorial_pos.mpr hL).ne'
    (desc_congr (low_congruence hf (hp p hmem) (hs p hmem) t 0) L hlt hL) (hd p hmem)

end Erdos396.PellSupply

#print axioms Erdos396.PellSupply.unique_digit_class
#print axioms Erdos396.PellSupply.progression_of_scaling
