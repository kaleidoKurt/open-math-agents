import OMAReductions.R_oeis_a003273_R1
import Mathlib

/-! Tunnell's ternary counts and theta series. The weight-one theta factor
and its normalization are from J. B. Tunnell, Invent. Math. 72 (1983),
pp. 325–327, Theorem 1. All series here are formal series over the integers. -/
namespace TunnellThetaSeries

open PowerSeries PowerSeries.WithPiTopology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

abbrev Series := PowerSeries ℤ

/-- A degree function with finitely many indices up to every given degree. -/
def Bounded {I : Type*} (d : I → ℕ) : Prop := ∀ n, {i | d i ≤ n}.Finite

def series {I : Type*} (d : I → ℕ) (c : I → ℤ) : Series := ∑' i, monomial (d i) (c i)

theorem summableTerms {I : Type*} {d : I → ℕ} (h : Bounded d) (c : I → ℤ) :
    Summable (fun i ↦ monomial (d i) (c i) : I → Series) := by
  apply (summable_iff_summable_coeff _).mpr
  intro n
  apply summable_of_hasFiniteSupport
  exact (h n).subset fun i hi ↦ by
    change d i ≤ n
    by_contra! hn
    exact hi (by simp [PowerSeries.coeff_monomial,Ne.symm (Nat.ne_of_gt hn)])

theorem bounded_pair {I J : Type*} {d : I → ℕ} {e : J → ℕ} (hd : Bounded d) (he : Bounded e) :
    Bounded (fun p : I×J ↦ d p.1 + e p.2) :=
  fun n ↦ ((hd n).prod (he n)).subset fun p hp ↦ ⟨Nat.le_of_add_right_le hp,Nat.le_of_add_left_le hp⟩

theorem series_mul {I J : Type*} {d : I → ℕ} {e : J → ℕ} (hd : Bounded d) (he : Bounded e)
    (c : I → ℤ) (f : J → ℤ) : series d c * series e f =
      series (fun p : I×J ↦ d p.1+e p.2) (fun p ↦ c p.1*f p.2) := by
  let h := summableTerms (bounded_pair hd he) (fun p ↦ c p.1*f p.2)
  simpa only [series,monomial_mul_monomial] using
    (summableTerms hd c).tsum_mul_tsum (summableTerms he f) (by simpa only [monomial_mul_monomial] using h)

theorem series_equiv {I J : Type*} (e : I ≃ J) {d : I → ℕ} {D : J → ℕ}
    {c : I → ℤ} {C : J → ℤ} (h : ∀ i, D (e i)=d i) (hc : ∀ i, C (e i)=c i) :
    series D C = series d c := by
  unfold series
  rw [← e.tsum_eq]
  simp_rw [h,hc]

theorem coeff_series {I : Type*} {d : I → ℕ} (hd : Bounded d) (c : I → ℤ) (n : ℕ) :
    coeff n (series d c) = ∑' i, if n=d i then c i else 0 := by
  exact ((hasSum_iff_hasSum_coeff _).mp (summableTerms hd c).hasSum n).tsum_eq.symm.trans
    (tsum_congr (fun i ↦ coeff_monomial _ _ _))

theorem coeff_series_one {I : Type*} {d : I → ℕ} (hd : Bounded d) (n : ℕ) :
    coeff n (series d (fun _ ↦ 1)) = ({i | d i=n}.ncard : ℤ) := by
  classical
  let s := {i | d i=n}
  have hs : s.Finite := (hd n).subset (fun i h ↦ (show d i=n from h).le)
  rw [coeff_series hd]
  rw [tsum_eq_sum (s:=hs.toFinset) (by intro i hi; simp [show n≠d i by intro h; exact hi (hs.mem_toFinset.mpr h.symm)])]
  have h : ∀ i ∈ hs.toFinset, (if n=d i then (1:ℤ) else 0) = 1 :=
    fun i hi ↦ if_pos (hs.mem_toFinset.mp hi).symm
  rw [Finset.sum_congr rfl h]
  simp [← Set.ncard_eq_toFinset_card s hs,s]

def sq (x : ℤ) : ℕ := x.natAbs^2

@[simp] theorem cast_sq (x : ℤ) : (sq x : ℤ) = x^2 := by simp [sq]

theorem bounded_sq : Bounded sq := by
  intro n
  apply (Set.finite_Icc (-(n:ℤ)) (n:ℤ)).subset
  intro i hi
  have h : i.natAbs ≤ n := (Nat.le_self_pow (by decide : 2≠0) i.natAbs).trans hi
  exact abs_le.mp (by simpa using (show (i.natAbs:ℤ) ≤ n by exact_mod_cast h))

theorem bounded_scaled {c : ℕ} (hc : 0<c) : Bounded (fun x ↦ c*sq x) :=
  fun n ↦ (bounded_sq n).subset fun x hx ↦ (Nat.le_mul_of_pos_left _ hc).trans hx

def theta (c : ℕ) := series (fun x ↦ c*sq x) (fun _ ↦ 1)

/-- The coefficient of the product of three unary theta series is the
registered number of integral ternary representations. -/
theorem coeff_ternary (s c n : ℕ) (hs : 0<s) (hc : 0<c) :
    coeff n (theta s * (theta 1 * theta c)) =
      ({p : ℤ×ℤ×ℤ | (n:ℤ) = (s:ℤ)*p.1^2+p.2.1^2+(c:ℤ)*p.2.2^2}.ncard : ℤ) := by
  unfold theta
  rw [series_mul (bounded_scaled (by decide : 0<1)) (bounded_scaled hc),
      series_mul (bounded_scaled hs) (bounded_pair (bounded_scaled (by decide : 0<1)) (bounded_scaled hc))]
  simp only [mul_one,one_mul]
  rw [coeff_series_one (bounded_pair (bounded_scaled hs) (bounded_pair bounded_sq (bounded_scaled hc)))]
  congr 2
  ext p
  change s*sq p.1 + (sq p.2.1 + c*sq p.2.2) = n ↔ _
  constructor
  · intro h; exact_mod_cast (show (n:ℤ)=(s:ℤ)*p.1^2+p.2.1^2+c*p.2.2^2 by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cast_sq,add_assoc] using congrArg ((↑):ℕ→ℤ) h.symm)
  · intro h; exact_mod_cast (show (s:ℤ)*(sq p.1:ℤ) + ((sq p.2.1:ℤ)+(c:ℤ)*(sq p.2.2:ℤ))=n by
      simpa only [cast_sq,add_assoc] using h.symm)

def evenOdd : ℤ ⊕ ℤ ≃ ℤ where
  toFun := Sum.elim (fun k ↦ 2*k) (fun k ↦ 2*k+1)
  invFun n := if n%2=0 then .inl (n/2) else .inr (n/2)
  left_inv := by rintro (k|k) <;> simp <;> omega
  right_inv := by intro n; dsimp only; split <;> dsimp <;> omega

theorem split_sum {I J K : Type*} (e : I ⊕ J ≃ K) {f : K → Series} (hf : Summable f) :
    (∑' k, f k) = (∑' i, f (e (.inl i))) + (∑' j, f (e (.inr j))) := by
  rw [← e.tsum_eq f]
  have h := (e.summable_iff).mpr hf
  exact Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

theorem split_even_odd {f : ℤ → Series} (hf : Summable f) :
    (∑' z, f z) = (∑' k, f (2*k))+(∑' k, f (2*k+1)) := split_sum evenOdd hf

def sign (x : ℤ) : ℤ := x.negOnePow

def signedTheta8 := series (fun z ↦ 8*sq z) sign

theorem sq_even (k : ℤ) : sq (2*k) = 4*sq k := by
  apply Nat.cast_injective (R := ℤ)
  push_cast; simp only [cast_sq]; ring

theorem signedTheta8_eq : signedTheta8 = 2*theta 32-theta 8 := by
  have h := split_even_odd (summableTerms (bounded_scaled (by decide : 0<8)) sign)
  have k := split_even_odd (summableTerms (bounded_scaled (by decide : 0<8)) (fun _ ↦ (1:ℤ)))
  simp only [sq_even,← Nat.mul_assoc,show 8*4=32 by decide,sign,Int.negOnePow_two_mul,
    Int.negOnePow_two_mul_add_one,Units.val_one,Units.val_neg,map_neg,tsum_neg] at h
  simp only [sq_even,← Nat.mul_assoc,show 8*4=32 by decide] at k
  unfold signedTheta8 theta series sign
  dsimp only
  rw [h,k]; ring

def quarterTheta := series (fun m ↦ sq (4*m+1)) (fun _ ↦ 1)

theorem theta_one : theta 1 = theta 4 + 2*quarterTheta := by
  let f := fun y ↦ monomial (sq y) (1:ℤ)
  have hf := summableTerms bounded_sq (fun _ ↦ (1:ℤ))
  have h := split_even_odd hf
  have hk : Summable (fun k : ℤ ↦ f (2*k+1)) :=
    hf.comp_injective (show Function.Injective (fun k:ℤ ↦ 2*k+1) by intro a b hab; dsimp only at hab; omega)
  have h₂ := split_even_odd hk
  let e : ℤ ≃ ℤ := ⟨fun m ↦ -m-1,fun m ↦ -m-1,by intro; dsimp only; omega,by intro; dsimp only; omega⟩
  have h₃ : (∑' m:ℤ, f (2*(2*m+1)+1)) = ∑' m:ℤ, f (4*m+1) := by
    rw [← e.tsum_eq (fun m ↦ f (2*(2*m+1)+1))]
    apply tsum_congr; intro m
    have hh : 2*(2*(e m)+1)+1 = -(4*m+1) := by change 2*(2*(-m-1)+1)+1 = _; ring
    unfold f; rw [hh]; simp only [sq,Int.natAbs_neg]
  change (∑' y:ℤ, monomial (1*sq y) (1:ℤ)) = _; simp only [one_mul]
  rw [h]
  change (∑' k:ℤ, monomial (sq (2*k)) (1:ℤ))+(∑' k:ℤ, f (2*k+1)) = _
  rw [h₂,h₃]
  simp only [sq_even,show ∀ k:ℤ, 2*(2*k)+1=4*k+1 by intro; ring]
  unfold theta quarterTheta series; dsimp [f]; ring

/-- Tunnell's weight-one signed binary theta series (Theorem 1). -/
def g := quarterTheta * signedTheta8

theorem coeff_even_part (r n : ℕ) (hr : 0<r) (he : Even r) (hn : Odd n) :
    coeff n (theta r * (theta 4 * signedTheta8)) = 0 := by
  unfold theta signedTheta8
  rw [series_mul (bounded_scaled (by decide : 0<4)) (bounded_scaled (by decide : 0<8)),
      series_mul (bounded_scaled hr) (bounded_pair (bounded_scaled (by decide : 0<4)) (bounded_scaled (by decide : 0<8))),
      coeff_series (bounded_pair (bounded_scaled hr) (bounded_pair (bounded_scaled (by decide : 0<4)) (bounded_scaled (by decide : 0<8))))]
  obtain ⟨k,hk⟩ := hn
  convert tsum_zero (α := ℤ) (β := ℤ×ℤ×ℤ) using 1
  apply tsum_congr; intro i
  have he' : Even (r * sq i.1 + (4 * sq i.2.1 + 8 * sq i.2.2)) :=
    (he.mul_right _).add (((by decide : Even 4).mul_right _).add ((by decide : Even 8).mul_right _))
  apply if_neg
  intro h
  obtain ⟨a,ha⟩ := he'
  omega

/-- Integral ternary representations with the unary theta coefficient r. -/
def lattice (n r c : ℕ) : Set (ℤ×ℤ×ℤ) := {v | (n:ℤ) = (r:ℤ)*v.1^2+v.2.1^2+(c:ℤ)*v.2.2^2}

theorem signed (n r : ℕ) (hr:0<r) (he:Even r) (hn:Odd n) :
    2*((lattice n r 32).ncard : ℤ)-(lattice n r 8).ncard = 2*coeff n (g*theta r) := by
  have hA := coeff_ternary r 32 n hr (by decide)
  have hB := coeff_ternary r 8 n hr (by decide)
  change _ = ((lattice n r 32).ncard : ℤ) at hA
  change _ = ((lattice n r 8).ncard : ℤ) at hB
  have h₁ : theta r*(theta 1*(2*theta 32-theta 8)) =
      (theta r*(theta 1*theta 32)+theta r*(theta 1*theta 32))-theta r*(theta 1*theta 8) := by ring
  have h₂ : theta r*((theta 4+2*quarterTheta)*signedTheta8) =
      theta r*(theta 4*signedTheta8)+(g*theta r+g*theta r) := by unfold g; ring
  calc
    _ = coeff n (theta r*(theta 1*(2*theta 32-theta 8))) := by
      rw [h₁,map_sub,map_add,hA,hB]; ring
    _ = _ := by rw [← signedTheta8_eq,theta_one,h₂,map_add,map_add,coeff_even_part r n hr he hn]; ring
theorem bounded_linear {a b : ℤ} (ha : a ≠ 0) : Bounded (fun k : ℤ ↦ sq (a*k+b)) :=
  fun n ↦ (bounded_sq n).preimage (show Function.Injective (fun k:ℤ ↦ a*k+b) from
    fun i j h ↦ mul_left_cancel₀ ha (add_right_cancel h)).injOn

/-- The exact signed norm series in Tunnell's Theorem 1. -/
theorem g_norm : g = ∑' p : ℤ×ℤ, monomial (sq (4*p.1+1)+8*sq p.2) (sign p.2) := by
  unfold g quarterTheta signedTheta8
  rw [series_mul (bounded_linear (by decide : (4:ℤ)≠0)) (bounded_scaled (by decide : 0<8))]
  simp [series]


end
end TunnellThetaSeries


/-! The eta product in Tunnell, Invent. Math. 72 (1983), p. 327, Remark.
The lattice argument below expands both Euler products with the pentagonal
number theorem and cancels the third residue class by a sign-reversing involution. -/
namespace TunnellThetaSeries

open PowerSeries PowerSeries.WithPiTopology
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

private theorem expand_continuous (d : ℕ) (hd : d≠0) :
    Continuous (expand (R:=ℤ) d hd) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
  intro n
  simp only [coeff_expand]
  by_cases h : d∣n
  · simpa only [if_pos h] using ((continuous_coeff ℤ (n/d)).tendsto x)
  · simpa only [if_neg h] using (tendsto_const_nhds : Filter.Tendsto (fun _ : Series ↦ (0:ℤ)) _ _)

def eulerFactor (d : ℕ) : Series := ∏' j:ℕ, (1-X^(d*(j+1)))

theorem eulerFactor_series {d : ℕ} (hd : 0<d) :
    eulerFactor d = series (fun i ↦ d*pentagonal i) sign := by
  let e := expand (R:=ℤ) d hd.ne'
  have he : Continuous e := expand_continuous d hd.ne'
  have hp := (hasProd_one_sub_X_pow ℤ).map e he
  have hs₀ : HasSum (fun k:ℤ ↦ monomial (pentagonal k) (sign k)) (pentagonalSeries ℤ) := by
    simpa [monomial_eq_C_mul_X_pow,sign] using (hasSum_pentagonalSeries ℤ)
  have hs := hs₀.map e.toAddMonoidHom he
  unfold eulerFactor series
  calc
    _ = e (pentagonalSeries ℤ) := by simpa [e,pow_mul] using hp.tprod_eq
    _ = _ := by simpa [e] using hs.tsum_eq.symm

theorem bounded_pent {d : ℕ} (hd : 0<d) : Bounded (fun i:ℤ ↦ d*pentagonal i) := by
  intro n
  apply ((Set.finite_Iic n).preimage pentagonal_injective.injOn).subset
  exact fun i hi ↦ (Nat.le_mul_of_pos_left _ hd).trans hi

def normTerm (p : ℤ×ℤ) : Series := monomial (sq (2*p.1+1)+8*sq p.2) (sign p.2)

theorem norm_summable : Summable normTerm :=
  summableTerms (bounded_pair (bounded_linear (by decide : (2:ℤ)≠0))
    (bounded_scaled (by decide : 0<8))) _

theorem full_norm : (∑' p : ℤ×ℤ, normTerm p) = 2*g := by
  let f := fun i:ℤ ↦ monomial (sq (2*i+1)) (1:ℤ)
  have h := split_even_odd (summableTerms bounded_sq (fun _ ↦ (1:ℤ)))
  have ha : theta 1 = theta 4 + ∑' i:ℤ, f i := by
    simpa only [theta,series,one_mul,sq_even,f] using h
  have hq := theta_one
  have hh : (∑' i:ℤ, f i) = 2*quarterTheta := add_left_cancel (ha.symm.trans hq)
  have hprod := series_mul (bounded_linear (b:=1) (by decide : (2:ℤ)≠0))
    (bounded_scaled (by decide : 0<8)) (fun _ ↦ (1:ℤ)) sign
  change series (fun i:ℤ ↦ sq (2*i+1)) (fun _ ↦ 1) = 2*quarterTheta at hh
  rw [hh] at hprod
  simpa [normTerm,series,g,signedTheta8,mul_assoc] using hprod.symm

abbrev Lattice := ℤ×ℤ

private def index (r : ℤ) (p : Lattice) : Lattice := (3*p.1+p.2+r,p.2)

private def classes : Lattice ⊕ (Lattice ⊕ Lattice) ≃ Lattice where
  toFun := Sum.elim (index (-1)) (Sum.elim (index 0) (index 1))
  invFun p := let j := (p.1-p.2+1)/3
              if (p.1-p.2+1)%3=0 then .inl (j,p.2)
              else if (p.1-p.2+1)%3=1 then .inr (.inl (j,p.2))
              else .inr (.inr (j,p.2))
  left_inv := by
    rintro (⟨j,z⟩|⟨j,z⟩|⟨j,z⟩) <;> dsimp [index] <;>
      split_ifs <;> (try simp_all only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,and_true]) <;> omega
  right_inv := by
    rintro ⟨u,z⟩; dsimp only
    split_ifs <;> dsimp [index] <;> congr 1 <;> omega

private def part (r : ℤ) (p : Lattice) := normTerm (index r p)

private theorem norm_partition : (∑' p, normTerm p) =
    (∑' p, part (-1) p) + ((∑' p, part 0 p)+(∑' p, part 1 p)) := by
  rw [split_sum classes norm_summable]
  apply congrArg ((∑' p, part (-1) p) + ·)
  let f := fun p : Lattice ⊕ Lattice ↦ normTerm (classes (.inr p))
  have h : Summable f := norm_summable.comp_injective (classes.injective.comp Sum.inr_injective)
  exact Summable.tsum_sum (h.comp_injective Sum.inl_injective) (h.comp_injective Sum.inr_injective)

private theorem parts_equal : (∑' p, part 0 p) = ∑' p, part (-1) p := by
  let e : Lattice ≃ Lattice := ⟨fun p ↦ (-p.1,-p.2),fun p ↦ (-p.1,-p.2),
    by intro p; simp,by intro p; simp⟩
  rw [← e.tsum_eq (part 0)]
  apply tsum_congr; rintro ⟨j,z⟩; change
    monomial (sq (2*(3*(-j)+(-z)+0)+1)+8*sq (-z)) (sign (-z)) =
    monomial (sq (2*(3*j+z+(-1))+1)+8*sq z) (sign z)
  rw [show 2*(3*(-j)+(-z)+0)+1 = -(2*(3*j+z+(-1))+1) by ring]
  simp only [sq,Int.natAbs_neg,sign,Int.negOnePow_neg]

private theorem third_vanishes : (∑' p, part 1 p) = 0 := by
  let e : Lattice ≃ Lattice := ⟨fun p ↦ (p.1,-2*p.1-1-p.2),fun p ↦ (p.1,-2*p.1-1-p.2),
    by rintro ⟨j,z⟩; dsimp; congr 1; ring,by rintro ⟨j,z⟩; dsimp; congr 1; ring⟩
  have inv (p : Lattice) : part 1 (e p) = -(part 1 p) := by
    obtain ⟨j,z⟩ := p
    let t := -2*j-1-z
    have deg : sq (2*(3*j+t+1)+1)+8*sq t = sq (2*(3*j+z+1)+1)+8*sq z := by
      apply Nat.cast_injective (R:=ℤ)
      push_cast; simp only [cast_sq,t]; ring
    have ht : t = -(2*j+z+1) := by dsimp [t]; ring
    have s : sign t = -sign z := by
      rw [ht]; simp only [sign,Int.negOnePow_neg,Int.negOnePow_add,Int.negOnePow_one,
        Int.negOnePow_two_mul,one_mul,mul_neg,mul_one,Units.val_neg]
    change monomial (sq (2*(3*j+t+1)+1)+8*sq t) (sign t) = -monomial _ _
    rw [deg,s,map_neg]; rfl
  have h : (∑' p, part 1 p) = -(∑' p, part 1 p) := by
    calc
      _ = ∑' p, part 1 (e p) := (e.tsum_eq (part 1)).symm
      _ = ∑' p, -(part 1 p) := tsum_congr inv
      _ = _ := tsum_neg
  ext n
  have h' := congrArg (coeff n) h
  rw [map_neg] at h'; rw [map_zero]; omega

private theorem main_class :
    (∑' p, part (-1) p) = X*(eulerFactor 8*eulerFactor 16) := by
  let e : Lattice ≃ Lattice := ⟨fun p ↦ (p.2,p.1-p.2),fun p ↦ (p.2+p.1,p.1),
    by rintro ⟨i,j⟩; dsimp; congr 1; ring,by rintro ⟨j,z⟩; dsimp; congr 1; ring⟩
  rw [← e.tsum_eq (part (-1)), eulerFactor_series (by decide : 0<8), eulerFactor_series (by decide : 0<16),
    series_mul (bounded_pent (by decide : 0<8)) (bounded_pent (by decide : 0<16))]
  unfold series
  rw [← (summableTerms (bounded_pair (bounded_pent (by decide : 0<8))
    (bounded_pent (by decide : 0<16))) (fun p ↦ sign p.1 * sign p.2)).tsum_mul_left X]
  apply tsum_congr; rintro ⟨i,j⟩
  have deg : sq (2*(3*j+(i-j)+(-1))+1)+8*sq (i-j) =
      1+(8*pentagonal i+16*pentagonal j) := by
    apply Nat.cast_injective (R:=ℤ)
    push_cast
    simp only [cast_sq]
    nlinarith only [two_mul_natCast_pentagonal i,two_mul_natCast_pentagonal j]
  have sg : sign (i-j) = sign i * sign j := by
    simp only [sign,sub_eq_add_neg,Int.negOnePow_add,Int.negOnePow_neg,Units.val_mul]
  change monomial (sq (2*(3*j+(i-j)+(-1))+1)+8*sq (i-j)) (sign (i-j)) =
    X * monomial (8*pentagonal i+16*pentagonal j) (sign i*sign j)
  rw [show (X : Series) = monomial 1 1 by simp [monomial_eq_C_mul_X_pow],
    monomial_mul_monomial,one_mul,deg,sg]

/-- Tunnell's weight-one signed norm form equals the explicit eta product
eta(8 tau) eta(16 tau), as a formal integral q-series. -/
theorem g_eta_product : g = X*(eulerFactor 8*eulerFactor 16) := by
  have h := norm_partition
  rw [full_norm,parts_equal,third_vanishes,add_zero,main_class] at h
  rw [two_mul] at h
  ext n
  have h' := congrArg (coeff n) h
  simp only [map_add] at h'
  omega


end
end TunnellThetaSeries

namespace BoxedTunnell
open OMA.S_oeis_a003273

private theorem coord_bound (n : ℕ) {x : ℤ} (h : x^2 ≤ n) : -(n:ℤ) ≤ x ∧ x ≤ n := by
  have h' : x.natAbs^2 ≤ n := by exact_mod_cast (show (x.natAbs:ℤ)^2 ≤ n by simpa using h)
  have hb := (Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs).trans h'
  exact abs_le.mp (by simpa using (show (x.natAbs:ℤ) ≤ n by exact_mod_cast hb))

theorem reps_eq_ncard (n p q r : ℕ) (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    reps n p q r =
      {v : ℤ×ℤ×ℤ | (n:ℤ)=p*v.1^2+q*v.2.1^2+r*v.2.2^2}.ncard := by
  classical
  unfold reps
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun z _ ↦ ((z.1:ℤ)-n,(z.2.1:ℤ)-n,(z.2.2:ℤ)-n))
  · intro v hv
    exact (Finset.mem_filter.mp hv).2.symm
  · rintro ⟨i,j,k⟩ ⟨a,b,c⟩ _ _ h
    simp only [Prod.mk.injEq,sub_left_inj,Int.natCast_inj] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · rintro ⟨x,y,z⟩ he
    change (n:ℤ)=p*x^2+q*y^2+r*z^2 at he
    have scale (m:ℕ) (hm:0 < m) (v:ℤ) : v^2 ≤ m*v^2 := by
      have h₁ : (1:ℤ) ≤ m := by omega
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (sq_nonneg v)
    have hx := coord_bound n (x:=x) (by nlinarith only [he,scale p hp x,scale q hq y,scale r hr z,sq_nonneg y,sq_nonneg z])
    have hy := coord_bound n (x:=y) (by nlinarith only [he,scale p hp x,scale q hq y,scale r hr z,sq_nonneg x,sq_nonneg z])
    have hz := coord_bound n (x:=z) (by nlinarith only [he,scale p hp x,scale q hq y,scale r hr z,sq_nonneg x,sq_nonneg y])
    have inv (t:ℤ) (ht : -(n:ℤ)≤t ∧ t≤n) :
        (t+n).toNat < 2*n+1 ∧ (((t+n).toNat:ℤ)-n)=t := by omega
    obtain ⟨hx₁,hx₂⟩ := inv x hx
    obtain ⟨hy₁,hy₂⟩ := inv y hy
    obtain ⟨hz₁,hz₂⟩ := inv z hz
    refine ⟨((x+n).toNat,(y+n).toNat,(z+n).toNat),?_,?_⟩
    · simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_product,Finset.mem_range,hx₂,hy₂,hz₂]
      exact ⟨⟨hx₁,hy₁,hz₁⟩,he.symm⟩
    · simp only [hx₂,hy₂,hz₂]
end BoxedTunnell

namespace BoxedTunnell
open OMA.S_oeis_a003273 TunnellThetaSeries PowerSeries
open scoped PowerSeries.WithPiTopology

theorem odd_box (k c : ℕ) (hc:0<c) : reps k 2 1 c = (lattice k 2 c).ncard := by
  simpa only [Nat.cast_one,one_mul,lattice,Nat.cast_ofNat] using reps_eq_ncard k 2 1 c (by decide) (by decide) hc

theorem even_box (d c : ℕ) (hc:0<c) : reps (2*d) 8 2 (2*c) = (lattice d 4 c).ncard := by
  rw [reps_eq_ncard (2*d) 8 2 (2*c) (by decide) (by decide) (by omega)]
  apply congrArg Set.ncard
  ext v
  simp only [Set.mem_setOf_eq,lattice,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> intro h <;> nlinarith only [h]

end BoxedTunnell

open OMA.S_oeis_a003273 TunnellThetaSeries BoxedTunnell PowerSeries
open scoped PowerSeries.WithPiTopology
theorem OMA.solution : OMA.R_oeis_a003273_R1.H1 := by
  intro k hsq
  dsimp only
  by_cases h : Odd k
  · simp only [if_pos h]
    rw [odd_box k 32 (by decide),odd_box k 8 (by decide)]
    simpa only [g_eta_product,eulerFactor,theta,series,TunnellThetaSeries.sq] using signed k 2 (by decide) (by decide) h
  · obtain ⟨d,hd⟩ := (Nat.not_odd_iff_even.mp h)
    have hd₂ : k=2*d := by omega
    have ho : Odd d := by
      by_contra nh
      obtain ⟨b,hb⟩ := Nat.not_odd_iff_even.mp nh
      have dvd : 2*2 ∣ k := ⟨b,by omega⟩
      exact (by decide : ¬IsUnit (2:ℕ)) (hsq 2 dvd)
    simp only [if_neg h]
    rw [hd₂,Nat.mul_div_cancel_left d (by decide : 0<2)]
    rw [show 64=2*32 by decide,show 16=2*8 by decide,even_box d 32 (by decide),even_box d 8 (by decide)]
    simpa only [g_eta_product,eulerFactor,theta,series,TunnellThetaSeries.sq] using signed d 4 (by decide) (by decide) ho
