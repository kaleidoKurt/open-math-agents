import LocalPermutation

/-! A distance law and simultaneous prescribed-prime carry tests on the actual
Pell orbit with generator 5+√24. The Lucas lifting calculation uses Mathlib's
cubic congruence for Pell sequences. -/
namespace Erdos396.PellSupply
open Finset

def U := Pell.xn (a:=5) (by decide)
def W := Pell.yn (a:=5) (by decide)
def endpoint (r : ℕ) := 2+49*(W (2*r))^2

private theorem u_pos (n : ℕ) : 0<U n := Pell.x_pos _ _
private theorem w_pos {n : ℕ} (hn : 0<n) : 0<W n := hn.trans_le (Pell.yn_ge_n _ _)
private theorem norm (n : ℕ) : U n^2=1+24*W n^2 := by
  have h : U n*U n-24*W n*W n=1 := Pell.pell_eq _ _
  rw [show 24*W n*W n=24*(W n*W n) by ring] at h
  rw [pow_two,pow_two]
  omega
private theorem u_add (a b : ℕ) : U (a+b)=U a*U b+24*W a*W b := Pell.xn_add _ _ _
private theorem w_add (a b : ℕ) : W (a+b)=U a*W b+W a*U b := Pell.yn_add _ _ _

theorem endpoint_formula (r : ℕ) : endpoint r=(49*(2*U r^2-1)^2-1)/24 := by
  have hu : U (2*r)=2*U r^2-1 := by
    rw [two_mul,u_add]
    have h := norm r
    rw [←pow_two,show 24*W r*W r=24*(W r)^2 by ring]
    omega
  rw [←hu,norm]
  unfold endpoint
  omega

private theorem square_difference (a b : ℕ) :
    (W (a+b))^2=(W a)^2+W (2*a+b)*W b := by
  rw [w_add,w_add,two_mul,w_add,u_add]
  have h := norm b
  nlinarith only [congrArg (fun X : ℕ=>W a^2*X) h]

theorem endpoint_difference (r h : ℕ) :
    endpoint (r+h)=endpoint r+49*W (4*r+2*h)*W (2*h) := by
  unfold endpoint
  rw [Nat.mul_add,square_difference,show 2*(2*r)=4*r by omega]
  ring

theorem endpoint_strict : StrictMono endpoint := by
  intro r s h
  rw [←Nat.add_sub_of_le h.le,endpoint_difference]
  have h1 : 0<W (4*r+2*(s-r)) := w_pos (by omega)
  have h2 : 0<W (2*(s-r)) := w_pos (by omega)
  have hp : 0<49*W (4*r+2*(s-r))*W (2*(s-r)) := by positivity
  omega

private theorem lift_shallow {p b k : ℕ} (hp : p.Prime) (hb : 0<b) (hk : 0<k)
    (hd : p∣W b) (hv : k.factorization p≤1) :
    (W (b*k)).factorization p=(W b).factorization p+k.factorization p := by
  let v := (W b).factorization p
  have hw := w_pos hb
  have hx := u_pos b
  have hy := w_pos (Nat.mul_pos hb hk)
  have hvp : 0<v := hp.factorization_pos_of_dvd hw.ne' hd
  have hunit : ¬p∣U b := fun h=>Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hd (Pell.xy_coprime _ _)
  have hf : (k*(U b)^(k-1)*(W b)).factorization p=k.factorization p+v := by
    rw [Nat.factorization_mul (by positivity) hw.ne', Finsupp.add_apply,
      Nat.factorization_mul hk.ne' (pow_ne_zero _ hx.ne'),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬p∣(U b)^(k-1) from fun h=>hunit (hp.dvd_of_dvd_pow h)),
      Nat.add_zero]
  have hpow : p^(3*v)∣(W b)^3 := by
    rw [Nat.mul_comm 3 v,pow_mul]
    exact pow_dvd_pow_of_dvd ((hp.pow_dvd_iff_le_factorization hw.ne').mpr le_rfl) 3
  have hmod : W (b*k) ≡ k*(U b)^(k-1)*W b [MOD (W b)^3] := (Pell.xy_modEq_yn _ b k).2
  have he := stable_order hp hy.ne' (show k*(U b)^(k-1)*W b≠0 by positivity)
    (hmod.of_dvd hpow) (by rw [hf]; omega)
  rw [he,hf,Nat.add_comm]

/-- Exact Lucas lifting at all primes, including 2 and the ramified prime 3. -/
theorem lift_index {p b k : ℕ} (hp : p.Prime) (hb : 0<b) (hk : 0<k) (hd : p∣W b) :
    (W (b*k)).factorization p=(W b).factorization p+k.factorization p := by
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
    by_cases hdiv : p∣k
    · obtain ⟨z,hz⟩ := hdiv
      have hpos : 0<z := by
        by_contra! h
        have he : z=0 := by omega
        rw [he,Nat.mul_zero] at hz
        omega
      have hlt : z<k := by rw [hz]; simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      have hw := lift_shallow hp hb hp.pos hd (by rw [hp.factorization_self])
      have hb' : p∣W (b*p) := hd.trans (Pell.y_mul_dvd _ b p)
      have hrec := ih z hlt (Nat.mul_pos hb hp.pos) hpos hb'
      rw [hz,←Nat.mul_assoc,hrec,hw,Nat.factorization_mul hp.ne_zero hpos.ne',Finsupp.add_apply]
      omega
    · exact lift_shallow hp hb hk hd (by simp [Nat.factorization_eq_zero_of_not_dvd hdiv])

private def update (q : ℕ) : Equiv.Perm (ZMod q × ZMod q) where
  toFun v := (5*v.1+24*v.2,v.1+5*v.2)
  invFun v := (5*v.1-24*v.2,5*v.2-v.1)
  left_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring
  right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> dsimp <;> ring

private theorem update_pow (q n : ℕ) :
    (update q ^ n) (1,0) = ((U n:ZMod q),(W n:ZMod q)) := by
  induction n with
  | zero => simp [U,W]
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    have h1 : U (n+1)=U n*5+24*W n := Pell.xn_succ _ _
    have h2 : W (n+1)=U n+W n*5 := Pell.yn_succ _ _
    rw [h1,h2]
    apply Prod.ext <;> dsimp [update] <;> push_cast <;> ring

/-- Both Pell coordinates return to the unit at every multiple of one positive
period, over an arbitrary positive modulus, including powers of 2 or 3. -/
theorem simultaneous_period (q : ℕ) (hq : 0<q) : ∃ d>0, ∀ k : ℕ,
    U (d*k) ≡ 1 [MOD q] ∧ W (d*k) ≡ 0 [MOD q] := by
  let _ : NeZero q := ⟨hq.ne'⟩
  refine ⟨orderOf (update q),orderOf_pos _,?_⟩
  intro k
  have he := (update_pow q (orderOf (update q)*k)).symm
  rw [pow_mul,pow_orderOf_eq_one,one_pow,Equiv.Perm.one_apply] at he
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using congrArg Prod.fst he),
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using congrArg Prod.snd he)⟩

end Erdos396.PellSupply

#print axioms Erdos396.PellSupply.endpoint_difference
#print axioms Erdos396.PellSupply.lift_index
#print axioms Erdos396.PellSupply.simultaneous_period
