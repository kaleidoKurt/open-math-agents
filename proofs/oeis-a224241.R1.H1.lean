import OMAReductions.R_oeis_a224241_R1

/-! Complete binary residue classification for the square tests in A224241. -/
namespace A224241Local

private lemma xor_of_seven {x y : ℕ} (h : (x+y+1)%8=0) : (x ^^^ y)%8=7 := by
  have hsum : x%8 + y%8 = 7 := by omega
  change (x ^^^ y)%2^3=7
  rw [Nat.xor_mod_two_pow]
  change (x%8) ^^^ (y%8)=7
  have hx := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases hx' : x%8 <;> have hy' : y%8 = 7-x%8 := by omega
  all_goals rw [hy',hx']; decide

/-- For this progression the odd part of the second XOR is seven modulo eight. -/
private theorem high_shape {k : ℕ} (h : 16 ∣ k+1) :
    ∃ r a : ℕ, a%8=7 ∧ k^2 ^^^ (k+2)^2 = 2^r*a := by
  obtain ⟨v,hv⟩ := h
  have vn : v ≠ 0 := by omega
  obtain ⟨r,o,⟨u,ho⟩,hv'⟩ := Nat.exists_eq_two_pow_mul_odd vn
  let s := 2^r
  have sp : 0 < s := by dsimp [s]; positivity
  have kk : k+1 = 16*s*(2*u+1) := by rw [hv,hv',ho]; dsimp [s]; ring
  let w := 4*s*(2*u+1)^2
  let lo := w-(u+1)
  let hi := w+u
  have wb : u+1 ≤ w := by
    dsimp [w]
    nlinarith [Nat.mul_le_mul_right ((2*u+1)^2) (show 1 ≤ s by omega),sq_nonneg (2*(u:ℤ))]
  have lo_def : lo+(u+1)=w := Nat.sub_add_cancel wb
  let B := 2^(r+6)
  have Bval : B = 64*s := by dsimp [B,s]; rw [pow_add]; ring
  let R := 32*s+1
  have small : R < B := by rw [Bval]; dsimp [R]; omega
  have bp : 0 < B := by omega
  have eq1 : k^2 = R+B*lo := by
    rw [Bval]; dsimp [R]
    have step := congrArg (fun z : ℕ => z*z) kk
    dsimp [w] at lo_def
    nlinarith only [step,kk,congrArg (fun x : ℕ => 64*s*x) lo_def]
  have eq2 : (k+2)^2 = R+B*hi := by
    rw [Bval]; dsimp [R,hi,w]
    have step := congrArg (fun z : ℕ => z*z) kk
    nlinarith only [step,kk]
  let z := k^2 ^^^ (k+2)^2
  have zm : z%B=0 := by
    dsimp only [z,B]
    rw [Nat.xor_mod_two_pow]
    change k^2%B ^^^ ((k+2)^2%B)=0
    rw [eq1,eq2]
    simp
  have zd : z/B = lo ^^^ hi := by
    dsimp only [z,B]
    rw [Nat.xor_div_two_pow]
    change k^2/B ^^^ ((k+2)^2/B)=_
    rw [eq1,eq2,Nat.add_mul_div_left _ _ bp,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt small]
    simp
  have last : (lo+hi+1)%8 = 0 := by
    have eq : lo+hi+1 = 8*(s*(2*u+1)^2) := by
      dsimp [hi,w] at lo_def ⊢
      nlinarith only [lo_def]
    simp [eq]
  have eqz : z=B*(lo ^^^ hi) := by simpa only [zm,zero_add,zd] using (Nat.mod_add_div z B).symm
  exact ⟨r+6, lo ^^^ hi, xor_of_seven last, eqz⟩

def first (k : ℕ) := k^2 ^^^ (k+1)^2
def second (k : ℕ) := k^2 ^^^ (k+2)^2
def allowed (k : ℕ) : Prop := k%8=0 ∨ k%32=3 ∨ k%32=27
private def sq128 := (Finset.range 128).image (fun z : ℕ => z^2%128)

private theorem finite_test : ∀ k : Fin 128,
    first k % 128 ∈ sq128 → second k % 128 ∈ sq128 →
    k.val%8=0 ∨ k.val%32=3 ∨ k.val%32=27 ∨ k.val%16=15 := by decide +kernel

private theorem finite_units : ∀ k : Fin 128,
    (k.val%8=0 ∨ k.val%32=3 ∨ k.val%32=27) →
    first k % 8 = 1 ∧ (second k % 32 = 4 ∨ second k % 128 = 16) := by decide +kernel

private theorem xor_reduce (k j m : ℕ) :
    (k^2 ^^^ (k+j)^2) % 2^m =
    ((k%2^m)^2 ^^^ (k%2^m+j)^2) % 2^m := by
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
  congr 1
  · exact Nat.pow_mod _ _ _
  · have e : k+j ≡ k%2^m+j [MOD 2^m] := (Nat.mod_modEq _ _).symm.add_right _
    exact e.pow 2

private lemma lift_odd (x : ℕ) (hx : x%8=1) (t : ℕ) :
    ∃ y : ℕ, Odd y ∧ ∃ z : ℤ, (x:ℤ) - y^2 = (2:ℤ)^(t+3)*z := by
  induction t with
  | zero =>
    refine ⟨1,by decide,((x:ℤ)-1)/8,?_⟩
    have hx' : (x:ℤ)%8=1 := by exact_mod_cast hx
    norm_num
    omega
  | succ t ih =>
    obtain ⟨y,⟨a,ya⟩,z,hz⟩ := ih
    by_cases ev : Even z
    · obtain ⟨b,hb⟩ := ev
      refine ⟨y,⟨a,ya⟩,b,?_⟩
      rw [show t+1+3=t+3+1 by omega,pow_succ (2:ℤ) (t+3),hz,hb]
      ring
    · obtain ⟨b,zb⟩ := Int.not_even_iff_odd.mp ev
      refine ⟨y+2^(t+2),⟨a+2^(t+1),?_⟩,b-a-2^t,?_⟩
      · rw [ya,pow_succ 2 (t+1)]; omega
      · push_cast
        have ya' : (y:ℤ)=2*(a:ℤ)+1 := by exact_mod_cast ya
        rw [zb,ya'] at hz
        rw [ya',show t+1+3=t+4 by omega]
        simp only [pow_succ] at hz ⊢
        nlinarith only [hz]

/-- Every allowed residue passes the two square tests to every binary precision. -/
theorem modular_roots {k : ℕ} (hk : allowed k) (n : ℕ) :
    ∃ a b : ℕ, first k ≡ a^2 [MOD 2^n] ∧ second k ≡ b^2 [MOD 2^n] := by
  let v : Fin 128 := ⟨k%128,Nat.mod_lt _ (by decide)⟩
  have good : v.val%8=0 ∨ v.val%32=3 ∨ v.val%32=27 := by
    dsimp [v]; unfold allowed at hk; omega
  obtain ⟨one,two⟩ := finite_units v good
  have f := xor_reduce k 1 7
  have g := xor_reduce k 2 7
  change first k %128=first v %128 at f
  change second k %128=second v %128 at g
  have unit (x : ℕ) (hx : x%8=1) : ∃ y : ℕ, x ≡ y^2 [MOD 2^n] := by
    obtain ⟨y,_,z,hz⟩ := lift_odd x hx n
    refine ⟨y,Nat.modEq_of_dvd ?_⟩
    refine ⟨-8*z,?_⟩
    push_cast
    rw [pow_add] at hz
    norm_num at hz
    linarith
  obtain ⟨a,ha⟩ := unit (first k) (by omega)
  rcases two with t | t
  · have h : second k %32=4 := by omega
    have decomp : 4*(second k/4) = second k := by omega
    obtain ⟨b,hb⟩ := unit (second k/4) (by omega)
    refine ⟨a,2*b,ha,?_⟩
    simpa only [decomp,show (2*b)^2=4*b^2 by ring] using hb.mul_left 4
  · have h : second k %128=16 := by omega
    have decomp : 16*(second k/16) = second k := by omega
    obtain ⟨b,hb⟩ := unit (second k/16) (by omega)
    refine ⟨a,4*b,ha,?_⟩
    simpa only [decomp,show (4*b)^2=16*b^2 by ring] using hb.mul_left 16

private lemma seven_fails (r a : ℕ) (ha : a % 8 = 7) (y : ℕ) :
    ¬ 2^r*a ≡ y^2 [MOD 2^(r+3)] := by
  induction r using Nat.twoStepInduction generalizing y with
  | zero =>
    intro h
    simp only [pow_zero,one_mul] at h
    change a%8 = y^2%8 at h
    rw [ha,Nat.pow_mod] at h
    have hy := Nat.mod_lt y (by decide : 0<8)
    interval_cases h' : y%8 <;> norm_num [h'] at h
  | one =>
    intro h
    have u := h.of_dvd (by decide : 4 ∣ 2^(1+3))
    change (2*a)%4 = y^2%4 at u
    rw [Nat.mul_mod,Nat.pow_mod] at u
    have v : a%4=3 := by omega
    have hy := Nat.mod_lt y (by decide : 0<4)
    interval_cases h' : y%4 <;> simp_all
  | more r ih _ =>
    intro h
    have t : 2 ∣ 2^(r+2+3) := dvd_pow_self 2 (by omega)
    have h2 := h.of_dvd t
    have ev : y%2=0 := by
      change _ %2 = y^2%2 at h2
      rw [pow_succ, Nat.mul_mod, Nat.pow_mod y] at h2
      have : y%2<2 := Nat.mod_lt _ (by decide)
      by_contra! b
      have : y%2=1 := by omega
      simp [this] at h2
    let w := y/2
    have yw : y=2*w := by dsimp [w]; omega
    apply ih w
    apply Nat.ModEq.mul_left_cancel' (by decide : 4≠0)
    convert h using 1 <;> first | (rw [yw]; ring) | (simp only [pow_add]; ring)

/-- Complete characterization of simultaneous binary modular solvability. -/
theorem all_precisions_iff (k : ℕ) :
    (∀ n, ∃ a b : ℕ, first k ≡ a^2 [MOD 2^n] ∧ second k ≡ b^2 [MOD 2^n]) ↔
    allowed k := by
  refine ⟨?_,fun h n => modular_roots h n⟩
  intro every
  let v : Fin 128 := ⟨k%128,Nat.mod_lt _ (by decide)⟩
  have sqmem {x y : ℕ} (h : x ≡ y^2 [MOD 128]) : x%128 ∈ sq128 := by
    exact Finset.mem_image.mpr ⟨y%128,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
      (Nat.pow_mod y 2 128).symm.trans h.symm⟩
  obtain ⟨a,b,ha,hb⟩ := every 7
  have fst : first k %128 = first v %128 := xor_reduce k 1 7
  have snd : second k %128 = second v %128 := xor_reduce k 2 7
  have e := finite_test v (fst ▸ sqmem ha) (snd ▸ sqmem hb)
  have bad : k%16 ≠ 15 := by
    intro residue
    obtain ⟨r,a,ha,form⟩ := high_shape (show 16 ∣ k+1 by omega)
    obtain ⟨_,b,_,hb⟩ := every (r+3)
    change k^2 ^^^ (k+2)^2 ≡ b^2 [MOD 2^(r+3)] at hb
    exact seven_fails r a ha b (form ▸ hb)
  dsimp [v] at e
  unfold allowed
  omega

end A224241Local

theorem OMA.solution : OMA.R_oeis_a224241_R1.H1 := A224241Local.all_precisions_iff
