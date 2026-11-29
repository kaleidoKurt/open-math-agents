import Mathlib

/-! A finite shifted Kátai bound with a fixed moving-scale weight. All
averages use positive integers at most N. The inner sum after exchanging
prime factors keeps the actual different cutoffs m≤N/p. -/
namespace Erdos396.Katai
open Finset Filter
open scoped Classical Topology
noncomputable section

def avg (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n∈Icc 1 N, f n)/N
def indicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def multiplicity (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p∈P, indicator p n
def harmonic (P : Finset ℕ) : ℝ := ∑ p∈P, 1/(p:ℝ)
def row (N p : ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ := if p*m ≤ N then f (p*m) else 0
def rows (N : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ := ∑ p∈P,row N p f m
def variance (N : ℕ) (P : Finset ℕ) : ℝ := avg N (fun n => (harmonic P-multiplicity P n)^2)

theorem avg_congr {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n∈Icc 1 N,f n=g n) : avg N f=avg N g := by
  unfold avg; rw [sum_congr rfl h]

theorem avg_add (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun x => f x+g x) = avg N f+avg N g := by simp [avg,sum_add_distrib,add_div]

theorem avg_sub (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun x => f x-g x) = avg N f-avg N g := by simp [avg,sum_sub_distrib,sub_div]

theorem avg_scale (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg N (fun x => c*f x) = c*avg N f := by simp [avg,←mul_sum,mul_div_assoc]

theorem avg_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    avg N (fun x => ∑ i∈s, f i x) = ∑ i∈s, avg N (f i) := by
  simp only [avg,←sum_div]
  rw [sum_comm]

theorem avg_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n∈Icc 1 N,f n≤g n) : avg N f≤avg N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem avg_const {N : ℕ} (hN : 0<N) (c : ℝ) : avg N (fun _ => c)=c := by
  simp [avg,Nat.card_Icc,nsmul_eq_mul, Nat.ne_of_gt hN]

theorem avg_nonneg {N : ℕ} {f : ℕ → ℝ} (h : ∀ n∈Icc 1 N,0≤f n) : 0≤avg N f :=
  div_nonneg (sum_nonneg h) (by positivity)

theorem avg_cauchy (N : ℕ) (f g : ℕ → ℝ) :
    (avg N (fun n => f n*g n))^2 ≤ avg N (fun n => (f n)^2)*avg N (fun n => (g n)^2) := by
  simp only [avg,div_pow,div_mul_div_comm,←sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

/-- Dividing by p is an exact bijection on its multiples. -/
theorem incidence_row {p : ℕ} (hp : 0<p) (N : ℕ) (f : ℕ → ℝ) :
    avg N (fun n => indicator p n*f n) = avg N (row N p f) := by
  let A := (Icc 1 N).filter (fun n => p∣n)
  let B := (Icc 1 N).filter (fun m => p*m≤N)
  have he : A=B.image (p*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi,k,hk⟩ := mem_filter.mp hn
      obtain ⟨hn1,hn2⟩ := mem_Icc.mp hi
      subst n
      apply mem_image.mpr
      have hk' : 0<k := by by_contra! hz; simp_all
      exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk',(Nat.le_mul_of_pos_left k hp).trans hn2⟩,hn2⟩,rfl⟩
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hm,hh⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp hm).1,hh⟩,dvd_mul_right _ _⟩
  have hsum : (∑ n∈A,f n)=∑ m∈B,f (p*m) := by
    rw [he,sum_image]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  simpa [A,B,sum_filter,avg,indicator,row,ite_mul] using congrArg (·/(N:ℝ)) hsum

theorem exchange {N : ℕ} (P : Finset ℕ) (hp : ∀ p∈P,0<p) (S F : ℕ → ℝ)
    (hinv : ∀ p∈P, ∀ m, p*m≤N → S (p*m)=S m) :
    avg N (fun n => multiplicity P n*(S n*F n)) = avg N (fun m => S m*rows N P F m) := by
  calc _ = ∑ p∈P, avg N (fun n => indicator p n*(S n*F n)) := by
          simp [multiplicity,sum_mul,avg_sum]
       _ = ∑ p∈P, avg N (fun m => S m*row N p F m) := by
          apply sum_congr rfl
          intro p h
          rw [incidence_row (hp p h)]
          apply avg_congr
          intro m _
          by_cases hN : p*m≤N <;> simp [row,hN,hinv p h]
       _ = _ := by simp [rows,mul_sum,avg_sum]

/-- Squared mean of S·F is controlled by the prime-divisor variance and
the mean square of the shifted dilate rows. This is valid at one finite N. -/
theorem finite_katai {N : ℕ} (hN : 0<N) (P : Finset ℕ) (hp : ∀ p∈P,0<p)
    (S F : ℕ → ℝ) (B : ℝ) (hS : ∀ n∈Icc 1 N,|S n|≤1) (hF : ∀ n∈Icc 1 N,|F n|≤B)
    (hinv : ∀ p∈P, ∀ m, p*m≤N → S (p*m)=S m) :
    (harmonic P*avg N (fun n => S n*F n))^2 ≤
      2*(B^2*variance N P + avg N (fun m => (rows N P F m)^2)) := by
  let x := avg N (fun n => (harmonic P-multiplicity P n)*(S n*F n))
  let y := avg N (fun n => S n*rows N P F n)
  have hid : harmonic P*avg N (fun n => S n*F n)=x+y := by
    dsimp only [x,y]
    rw [←exchange P hp S F hinv,←avg_add,←avg_scale]
    apply avg_congr
    intro n _
    ring
  have h1 : avg N (fun n => (S n*F n)^2) ≤ B^2 := by
    rw [←avg_const hN (B^2)]
    apply avg_mono
    intro n hn
    have hprod : |S n*F n| ≤ B := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hS n hn) (hF n hn) (abs_nonneg _) zero_le_one
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hprod 2)
  have h2 : avg N (fun n => (S n)^2) ≤ 1 := by
    rw [←avg_const hN 1]
    apply avg_mono
    intro n hn
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hS n hn) 2
  have vpos : 0≤variance N P := avg_nonneg (fun _ _ => sq_nonneg _)
  have rpos : 0≤avg N (fun m => (rows N P F m)^2) := avg_nonneg (fun _ _ => sq_nonneg _)
  have hx : x^2 ≤ B^2*variance N P :=
    (avg_cauchy N _ _).trans (by rw [mul_comm (B^2)]; exact mul_le_mul_of_nonneg_left h1 vpos)
  have hy : y^2 ≤ avg N (fun m => (rows N P F m)^2) :=
    (avg_cauchy N _ _).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 rpos)
  rw [hid]
  nlinarith [sq_nonneg (x-y)]

end
end Erdos396.Katai
#print axioms Erdos396.Katai.exchange
#print axioms Erdos396.Katai.finite_katai

/-! The variance estimate in the Kátai bound follows from exact counts
of multiples and the coprimality of distinct amplifier primes. -/
namespace Erdos396.Katai
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem mean_indicator {p : ℕ} (hp : 0<p) (N : ℕ) :
    avg N (indicator p)=(↑(N/p):ℝ)/N := by
  have h := incidence_row hp N (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  have he : (Icc 1 N).filter (fun m => p*m≤N) = Icc 1 (N/p) := by
    ext m
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hp]
    constructor
    · rintro ⟨⟨hm,_⟩,hc⟩
      exact ⟨hm,by simpa only [Nat.mul_comm] using hc⟩
    · rintro ⟨hm,hc⟩
      refine ⟨⟨hm,(Nat.le_mul_of_pos_right m hp).trans hc⟩,?_⟩
      simpa only [Nat.mul_comm] using hc
  have hh := congrArg (fun s : Finset ℕ => ∑ _∈s,(1:ℝ)) he
  simpa only [avg,row,← sum_filter, sum_const, nsmul_eq_mul,mul_one,
    Nat.card_Icc,Nat.add_sub_cancel] using congrArg (·/(N:ℝ)) hh

theorem mean_indicator_le {p N : ℕ} (hp : 0<p) : avg N (indicator p)≤1/(p:ℝ) := by
  rw [mean_indicator hp]
  rcases eq_zero_or_pos N with rfl|hN
  · simp
  have h := Nat.div_mul_le_self N p
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<N) (by positivity : (0:ℝ)<p)).mpr
  simpa using (show ((N/p:ℕ):ℝ)*p ≤ N by exact_mod_cast h)

theorem mean_indicator_tendsto {p : ℕ} (hp : 0<p) :
    Tendsto (fun N => avg N (indicator p)) atTop (𝓝 (1/(p:ℝ))) := by
  have hl : ∀ᶠ N : ℕ in atTop, (1/(p:ℝ)-1/N) ≤ avg N (indicator p) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [mean_indicator hp]
    have hmod := Nat.mod_lt N hp
    have he := Nat.mod_add_div N p
    have hle : N≤(N/p+1)*p := by nlinarith
    have hh : (N:ℝ)≤(((N/p:ℕ):ℝ)+1)*p := by exact_mod_cast hle
    have hn : (0:ℝ)<N := by positivity
    have hp' : (0:ℝ)<p := by positivity
    field_simp
    nlinarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds hl
    (Eventually.of_forall (fun _ => mean_indicator_le hp))
  simpa using (tendsto_const_nhds (x:=1/(p:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))

theorem indicator_joint {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (n : ℕ) :
    indicator p n*indicator q n=indicator (p*q) n := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  have he : p*q∣n ↔ p∣n ∧ q∣n := ⟨fun h => ⟨(dvd_mul_right p q).trans h,
    (dvd_mul_left q p).trans h⟩,fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h : p∣n <;> by_cases h' : q∣n <;> simp [indicator,he,h,h']

theorem variance_eventual (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) :
    ∀ᶠ N in atTop, variance N P ≤ harmonic P+1 := by
  have hmean : Tendsto (fun N => avg N (multiplicity P)) atTop (𝓝 (harmonic P)) := by
    change Tendsto (fun N => avg N (fun n => ∑ p∈P,indicator p n)) _ _
    simp only [avg_sum,harmonic]
    exact tendsto_finsetSum _ (fun p h => mean_indicator_tendsto (hp p h).pos)
  have hlim := (tendsto_const_nhds (x:=(harmonic P)^2)).sub
    (hmean.const_mul (2*harmonic P))
  have hevent : ∀ᶠ N in atTop,
      (harmonic P)^2-(2*harmonic P)*avg N (multiplicity P)<1-(harmonic P)^2 :=
    hlim.eventually_lt_const (by nlinarith)
  filter_upwards [hevent,eventually_gt_atTop 0] with N hn hN
  have hsecond : avg N (fun n => (multiplicity P n)^2) ≤ harmonic P+(harmonic P)^2 := by
    have heq : avg N (fun n => (multiplicity P n)^2)=
        ∑ p∈P,∑ q∈P,avg N (fun n => indicator p n*indicator q n) := by
      simp only [multiplicity,pow_two,sum_mul,mul_sum,avg_sum]
      rw [sum_comm]
    rw [heq]
    calc _ ≤ ∑ p∈P,∑ q∈P, ((if q=p then 1/(p:ℝ) else 0)+(1/(p:ℝ))*(1/(q:ℝ))) := by
           apply sum_le_sum; intro p h
           apply sum_le_sum; intro q hq
           by_cases pq : q=p
           · subst q; rw [if_pos rfl]
             have eq : (fun n => indicator p n*indicator p n) = indicator p := by
               funext n; by_cases h : p∣n <;> simp [indicator,h]
             rw [eq]
             exact (mean_indicator_le (hp p h).pos).trans (le_add_of_nonneg_right (by positivity))
           · simp only [if_neg pq,zero_add,indicator_joint (hp p h) (hp q hq) (Ne.symm pq)]
             simpa only [Nat.cast_mul,one_div,mul_inv_rev, mul_comm] using
               (mean_indicator_le (Nat.mul_pos (hp p h).pos (hp q hq).pos) (N:=N))
         _ = _ := by
           simp [sum_add_distrib,←mul_sum,←sum_mul,harmonic,sq]
  have he : variance N P=(harmonic P)^2-(2*harmonic P)*avg N (multiplicity P)+
      avg N (fun n => (multiplicity P n)^2) := by
    rw [variance,←avg_scale,←avg_const hN ((harmonic P)^2),←avg_sub,←avg_add]
    apply avg_congr; intro n _; ring
  rw [he]
  linarith

end
end Erdos396.Katai
#print axioms Erdos396.Katai.mean_indicator_tendsto
#print axioms Erdos396.Katai.variance_eventual

/-! A genuinely shifted Kátai criterion. The observable may depend on
scale. Its only cancellation requirement is off-diagonal correlation on
the actual common prime-dilation interval. -/
namespace Erdos396.Katai
open Finset Filter
open scoped Classical Topology
noncomputable section

theorem large_harmonic (D : ℝ) :
    ∃ P : Finset ℕ, (∀ p∈P,p.Prime) ∧ D < harmonic P := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c:=D)
  · intro n
    apply Set.indicator_nonneg
    intro k _
    positivity
  · intro s
    have hs := h (s.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)
    simpa [harmonic,sum_filter,Set.indicator] using hs

def cross (N : ℕ) (P : Finset ℕ) (F : ℕ → ℝ) :=
  ∑ p∈P,∑ q∈P, if p=q then 0 else avg N (fun m => row N p F m*row N q F m)

theorem rows_energy {N : ℕ} (P : Finset ℕ) (hp : ∀ p∈P,0<p) (F : ℕ → ℝ) (B : ℝ)
    (hf : ∀ n∈Icc 1 N, |F n|≤B) :
    avg N (fun m => (rows N P F m)^2) ≤ B^2*harmonic P + cross N P F := by
  have diag p (h : p∈P) : avg N (fun m => row N p F m*row N p F m) ≤ B^2*(1/(p:ℝ)) := by
    calc _ ≤ avg N (fun m => B^2 * row N p (fun _ => 1) m) := by
           apply avg_mono
           intro m hm
           by_cases hN : p*m≤N
           · have hb := hf (p*m) (mem_Icc.mpr ⟨Nat.mul_pos (hp p h) (mem_Icc.mp hm).1,hN⟩)
             simpa only [row,if_pos hN,mul_one,sq_abs,←sq] using
               (pow_le_pow_left₀ (abs_nonneg _) hb 2)
           · simp [row,hN]
         _ = B^2*avg N (indicator p) := by
           rw [avg_scale,←incidence_row (hp p h)]; simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (mean_indicator_le (hp p h)) (sq_nonneg _)
  have he : avg N (fun m => (rows N P F m)^2)=
      ∑ p∈P,∑ q∈P, avg N (fun m => row N p F m*row N q F m) := by
    simp only [rows,pow_two,sum_mul,mul_sum,avg_sum]
    rw [sum_comm]
  rw [he]
  calc _ ≤ ∑ p∈P,∑ q∈P, ((if p=q then B^2*(1/(p:ℝ)) else 0) +
        (if p=q then 0 else avg N (fun m => row N p F m*row N q F m))) := by
        apply sum_le_sum; intro p h
        apply sum_le_sum; intro q _
        by_cases he : p=q
        · subst q; simpa using diag p h
        · simp [he]
       _ = _ := by simp [sum_add_distrib,harmonic,cross,mul_sum]

/-- Covariances have normalization 1/N and their two cutoffs are
m≤N/p and m≤N/q. This criterion imposes no uniformity in the prime pair. -/
def OffDiagonal (F : ℕ → ℕ → ℝ) : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p≠q →
  Tendsto (fun N => avg N (fun m => row N p (F N) m*row N q (F N) m)) atTop (𝓝 0)

theorem cross_tendsto (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) {F : ℕ → ℕ → ℝ}
    (hF : OffDiagonal F) : Tendsto (fun N => cross N P (F N)) atTop (𝓝 0) := by
  have hh : ∀ p∈P,∀ q∈P, Tendsto (fun N =>
      if p=q then (0:ℝ) else avg N (fun m => row N p (F N) m*row N q (F N) m)) atTop (𝓝 0) := by
    intro p h q hq
    by_cases e : p=q
    · simp [e]
    · simpa [e] using hF p q (hp p h) (hp q hq) e
  simpa only [cross,sum_const_zero] using
    (tendsto_finsetSum P (fun p h => tendsto_finsetSum P (hh p h)))

theorem katai_decoupling (S F : ℕ → ℕ → ℝ) (B : ℝ)
    (hS : ∀ N n, n∈Icc 1 N → |S N n|≤1)
    (hF : ∀ N n, n∈Icc 1 N → |F N n|≤B)
    (hinv : ∀ p : ℕ, p.Prime → ∀ᶠ N in atTop, ∀ m, p*m≤N → S N (p*m)=S N m)
    (hcov : OffDiagonal F) : Tendsto (fun N => avg N (fun n => S N n*F N n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P,hp,harm⟩ := large_harmonic (max 1 ((6*B^2+2)/ε^2))
  let Λ := harmonic P
  have hΛ : 1<Λ := (le_max_left ..).trans_lt harm
  have hΛ0 : 0<Λ := by linarith
  have hforce : 6*B^2+2 < Λ*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right ..).trans_lt harm)
  have hi : ∀ᶠ N in atTop, ∀ p∈P, ∀ m, p*m≤N → S N (p*m)=S N m :=
    (Filter.eventually_all_finset P).mpr (fun p h => hinv p (hp p h))
  have hzero := (cross_tendsto P hp hcov).eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [variance_eventual P hp,hi,hzero,eventually_gt_atTop 0] with N hv hst hcross hN
  let L := avg N (fun n => S N n*F N n)
  have hf := finite_katai hN P (fun p h => (hp p h).pos) (S N) (F N) B (hS N) (hF N) hst
  have hr := rows_energy P (fun p h => (hp p h).pos) (F N) B (hF N)
  change (Λ*L)^2 ≤ _ at hf
  change variance N P ≤ Λ+1 at hv
  change _ ≤ B^2*Λ+_ at hr
  change cross N P (F N)<1 at hcross
  have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg B)
  have h1 := mul_nonneg (sq_nonneg B) (show 0≤Λ-1 by linarith)
  have h2 := mul_lt_mul_of_pos_right hforce hΛ0
  have hsq : (Λ*L)^2 < (Λ*ε)^2 := by nlinarith only [hf,hr,hcross,hb,h1,h2,hΛ]
  have hh := (sq_lt_sq).mp hsq
  rw [abs_mul,abs_mul,abs_of_pos hΛ0,abs_of_pos hε] at hh
  simpa only [Real.dist_eq,sub_zero] using (lt_of_mul_lt_mul_left hh hΛ0.le)

end
end Erdos396.Katai
#print axioms Erdos396.Katai.large_harmonic
#print axioms Erdos396.Katai.rows_energy
#print axioms Erdos396.Katai.katai_decoupling
