import Mathlib

/-! A progression of true descending witnesses at width M yields a full width-M
self-dividing run when its length exceeds a quantity linear in its common difference.
The maximal-digit argument extends the finite progression extraction by kaleidoKurt. -/
namespace Erdos396.Relative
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

private theorem residue_zero {m u : ℕ} (hm : 0 < m) (hu : m.Coprime u) (v : ℕ) :
    ∃ k < m, (v+u*k)%m = 0 := by
  let f (x : Fin m) : Fin m := ⟨(v+u*x.val)%m,Nat.mod_lt _ hm⟩
  have hinj : Function.Injective f := by
    intro x y h
    have hc : v+u*x.val ≡ v+u*y.val [MOD m] := congrArg Fin.val h
    have hxy := (Nat.ModEq.add_left_cancel' v hc).cancel_left_of_coprime hu
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hxy
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp hinj) (⟨0,hm⟩ : Fin m)
  exact ⟨k,k.isLt,congrArg Fin.val hk⟩

/-- Beyond twice the length, a prime divisor of x cannot acquire a new carry on
passing from x to x+h. The numerator in every recurrence step is coprime to p. -/
private theorem large_prime_monotone {p x : ℕ} (hp : p.Prime) (hx : p ∣ x) (h : ℕ)
    (hlarge : 2*h < p) : (x+h).centralBinom.factorization p ≤ x.centralBinom.factorization p := by
  induction h with
  | zero => simp
  | succ h ih =>
    have htwo : ¬ p ∣ 2 := by
      intro hh
      have := Nat.le_of_dvd (by decide : 0 < 2) hh
      omega
    have hodd : ¬ p ∣ 2*(x+h)+1 := by
      intro hh
      have hd := Nat.dvd_sub hh (dvd_mul_of_dvd_right hx 2)
      rw [show 2*(x+h)+1-2*x=2*h+1 by omega] at hd
      have := Nat.le_of_dvd (by omega : 0 < 2*h+1) hd
      omega
    have hn := congrArg (fun z : ℕ => z.factorization p) (Nat.succ_mul_centralBinom_succ (x+h))
    change ((x+h+1)*(x+h+1).centralBinom).factorization p =
      (2*(2*(x+h)+1)*(x+h).centralBinom).factorization p at hn
    rw [Nat.factorization_mul (by omega : x+h+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply,Nat.factorization_mul (by positivity : 2*(2*(x+h)+1) ≠ 0)
      (Nat.centralBinom_ne_zero _),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun hbad => (hp.dvd_mul.mp hbad).elim htwo hodd),
      zero_add] at hn
    have hle : (x+h+1).centralBinom.factorization p ≤ (x+h).centralBinom.factorization p := by omega
    rw [show x+(h+1)=x+h+1 by omega]
    exact hle.trans (ih (by omega))

private theorem deficient_site_small {M x n : ℕ} (hmn : M ≤ n) (hx : n-M < x) (hxn : x ≤ n)
    (hw : n.descFactorial M ∣ n.centralBinom) (hf : ¬ x ∣ x.centralBinom) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2*M ∧ x.centralBinom.factorization p < x.factorization p := by
  have hx0 : x ≠ 0 := by omega
  rw [←Nat.factorization_prime_le_iff_dvd hx0 (Nat.centralBinom_ne_zero _)] at hf
  push Not at hf
  obtain ⟨p,hp,hbad⟩ := hf
  refine ⟨p,hp,?_,hbad⟩
  by_contra! hlarge
  have hpx : p ∣ x := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hbad
    omega
  have hxd : x ∣ n.descFactorial M := by
    rw [Nat.descFactorial_eq_prod_range]
    simpa only [Nat.sub_sub_self hxn] using dvd_prod_of_mem (fun j => n-j)
      (mem_range.mpr (show n-x < M by omega))
  have hd := (Nat.factorization_le_iff_dvd hx0 (Nat.centralBinom_ne_zero _)).mpr (hxd.trans hw) p
  have hc := large_prime_monotone hp hpx (n-x) (by omega)
  rw [Nat.add_sub_of_le hxn] at hc
  omega

/-- The first k maximal digits protect the remaining b digits from subtraction of
any shift j < M. This allows one digit block per prime to cover every shift. -/
theorem protected_block {p n e k b M : ℕ} (hp : p.Prime) (hM : M < p^k)
    (hblock : p^(k+b) ∣ n/p^e+1) :
    ∀ j < M, b ≤ (n-j).centralBinom.factorization p ∧ (n-j).factorization p < e+k := by
  let q := p^e
  let z := p^k
  have hq : 0 < q := pow_pos hp.pos _
  have hz : 0 < z := pow_pos hp.pos _
  have hd : z ∣ n/q+1 := (Nat.pow_dvd_pow p (by omega : k ≤ k+b)).trans hblock
  have hmod : n/q+1 ≡ (z-1)+1 [MOD z] := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl z)).symm
  have hr₀ : n/q % z = (z-1)%z := Nat.ModEq.add_right_cancel' 1 hmod
  have hr : n/q % z = z-1 := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  have hn := Nat.mod_add_div (n/q) z
  rw [hr] at hn
  have he : n/q+1=z*(n/q/z+1) := by rw [Nat.mul_succ]; omega
  have hdiv : z*p^b ∣ n/q+1 := by simpa only [q,z,pow_add] using hblock
  rw [he] at hdiv
  have hu : p^b ∣ n/(q*z)+1 := by
    rw [←Nat.div_div_eq_div_mul]
    exact (Nat.mul_dvd_mul_iff_left hz).mp hdiv
  have hlow := Nat.mul_div_le (n%(q*z)) q
  rw [Nat.mod_mul_right_div_self,hr] at hlow
  have hqz : 0 < q*z := Nat.mul_pos hq hz
  intro j hj
  have hlow' : j < n%(q*z) := by
    have hcap : z-1 ≤ q*(z-1) := Nat.le_mul_of_pos_left _ hq
    change M < z at hM
    omega
  have hsplit := Nat.mod_add_div n (q*z)
  have heq : n-j = (n%(q*z)-j)+(q*z)*(n/(q*z)) := by omega
  have hsame : (n-j)/(q*z)=n/(q*z) := by
    rw [heq,Nat.add_mul_div_left _ _ hqz,Nat.div_eq_of_lt (by
      have := Nat.mod_lt n hqz
      omega : n%(q*z)-j < q*z),zero_add]
  constructor
  · apply carries_of_quotient (e:=e+k) hp
    rw [pow_add]
    change p^b ∣ (n-j)/(q*z)+1
    rwa [hsame]
  · have hn0 : n-j ≠ 0 := by have := Nat.mod_le n (q*z); omega
    by_contra! high
    have hdiv := (hp.pow_dvd_iff_le_factorization hn0).mpr high
    rw [pow_add] at hdiv
    have hrem : (n-j)%(q*z) = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rw [heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by
      have := Nat.mod_lt n hqz
      omega : n%(q*z)-j < q*z)] at hrem
    omega

/-- Force a single maximal block of arbitrary length in the first nonconstant digits. -/
private theorem force_quotient (a d p m : ℕ) (hd : 0 < d) (hp : p.Prime) :
    ∃ t < p^m, ∀ s : ℕ, p^m ∣ (a+d*(t+p^m*s))/p^(d.factorization p)+1 := by
  obtain ⟨e,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  have hu0 : u ≠ 0 := by rintro rfl; simp at hdu; omega
  have hev : d.factorization p = e := by
    rw [hdu,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hu,add_zero,Nat.factorization_pow_self hp]
  let q := p^e
  let R := p^m
  have hq : 0 < q := pow_pos hp.pos _
  have hR : 0 < R := pow_pos hp.pos _
  have hu' : R.Coprime u := (hp.coprime_iff_not_dvd.mpr hu).pow_left _
  obtain ⟨t,ht,hzero⟩ := residue_zero hR hu' (a/q+1)
  refine ⟨t,ht,fun s => Nat.dvd_of_mod_eq_zero ?_⟩
  rw [hev]
  change ((a+d*(t+R*s))/q+1)%R=0
  rw [show d*(t+R*s)=q*(u*(t+R*s)) by rw [hdu]; dsimp [q]; ring,
    Nat.add_mul_div_left _ _ hq,show a/q+u*(t+R*s)+1=(a/q+1+u*t)+R*(u*s) by ring,
    Nat.add_mul_mod_self_left]
  exact hzero

/-- Different prime thinnings preserve the initial positions of the other
prime digit blocks, even when the original step has large prime powers. -/
theorem force_quotients (P : Finset ℕ) (E m : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a d : ℕ) (hd : 0 < d) (hE : ∀ p ∈ P, d.factorization p = E p) :
    ∃ t < ∏ p ∈ P, p^(m p), ∀ s : ℕ, ∀ p ∈ P,
      p^(m p) ∣ (a+d*(t+(∏ r ∈ P, r^(m r))*s))/p^(E p)+1 := by
  classical
  induction P using Finset.induction_on generalizing a d with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert p P hp ih =>
    have hprime := hP p (mem_insert_self ..)
    obtain ⟨v,hv,he⟩ := force_quotient a d p (m p) hd hprime
    rw [hE _ (mem_insert_self ..)] at he
    let q := p^(m p)
    let R := ∏ r ∈ P, r^(m r)
    have hq : 0 < q := pow_pos hprime.pos _
    have hsE : ∀ r ∈ P, (d*q).factorization r = E r := by
      intro r hr
      have hpr := hP _ (mem_insert_of_mem hr)
      have hn : ¬ r ∣ q := fun h => hp (((Nat.prime_dvd_prime_iff_eq hpr hprime).mp
        (hpr.dvd_of_dvd_pow h)) ▸ hr)
      rw [Nat.factorization_mul hd.ne' hq.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
      exact hE _ (mem_insert_of_mem hr)
    obtain ⟨w,hw,hs⟩ := ih (fun r hr => hP _ (mem_insert_of_mem hr)) (a+d*v) (d*q)
      (Nat.mul_pos hd hq) hsE
    rw [Finset.prod_insert hp]
    refine ⟨v+q*w,?_,?_⟩
    · calc
        v+q*w < q*(w+1) := by rw [Nat.mul_succ]; change v < q at hv; omega
        _ ≤ q*R := Nat.mul_le_mul_left _ hw
    · intro s r hr
      have ha : a+d*(v+q*w+(q*R)*s)=a+d*(v+q*(w+R*s)) := by ring
      have hb : a+d*(v+q*w+(q*R)*s)=a+d*v+(d*q)*(w+R*s) := by ring
      rcases mem_insert.mp hr with rfl | hr'
      · exact ha ▸ he (w+R*s)
      · exact hb ▸ hs s r hr'

def bandExponent (M d p : ℕ) := d.factorization p+2*Nat.log p M+1
def period (M d : ℕ) := ∏ p ∈ Nat.primesLE (2*M), p^(bandExponent M d p)

theorem full_run_of_blocks {M n d : ℕ}
    (h : ∀ p ∈ Nat.primesLE (2*M), p^(bandExponent M d p) ∣ n/p^(d.factorization p)+1)
    (hn : M ≤ n) (hw : n.descFactorial M ∣ n.centralBinom) : ∀ j < M, n-j ∣ (n-j).centralBinom := by
  intro j hj
  by_contra hh
  obtain ⟨p,hp,hmax,hdef⟩ := deficient_site_small hn (by omega : n-M<n-j) (by omega) hw hh
  have hb := h p (Nat.mem_primesLE.mpr ⟨hmax,hp⟩)
  let e := d.factorization p
  let k := Nat.log p M+1
  let b := e+Nat.log p M
  have hblock : p^(k+b) ∣ n/p^e+1 := by
    change p^(bandExponent M d p) ∣ n/p^e+1 at hb
    simpa only [show bandExponent M d p = k+b by dsimp [bandExponent,k,b,e]; omega] using hb
  have hk : M < p^k := Nat.lt_pow_succ_log_self hp.one_lt M
  have ⟨hc,hv⟩ := protected_block hp hk hblock j hj
  dsimp only [k,b] at hc hv
  omega

/-- Every positive-step progression contains a complete class on which every
ordinary descending width-M witness is a true self-run of the very same width. -/
theorem exact_width_class (M a d : ℕ) (hd : 0 < d) :
    ∃ u < period M d, ∀ s : ℕ, let n := a+d*(u+period M d*s)
      M ≤ n → n.descFactorial M ∣ n.centralBinom → ∀ j < M, n-j ∣ (n-j).centralBinom := by
  let P := Nat.primesLE (2*M)
  have hP : ∀ p ∈ P, p.Prime := fun p h => (Nat.mem_primesLE.mp h).2
  obtain ⟨u,hu,hall⟩ := force_quotients P d.factorization (bandExponent M d) hP a d hd (by simp)
  refine ⟨u,hu,?_⟩
  intro s n hn hw
  exact full_run_of_blocks (hall s) hn hw

end Erdos396.Relative
#print axioms Erdos396.Relative.force_quotients
#print axioms Erdos396.Relative.exact_width_class
