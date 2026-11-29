import FiveMirror

/-! At five-exponent 556 a supplier carrying at least 276 units of five
must lead to the binary seed. This uses the ascending-chain identity from
FiveMirror and the known divisor 626 of the five seed, without factoring its cofactor. -/
set_option exponentiation.threshold 2000
namespace Five556Supplier
open FiveMirror

private theorem bound {x u j M D B : ℕ} (xl : 626<x) (us : 2 ≤ u)
    (di : D<2*M) (bp : 0<B) (eq1 : j*x=D*B+1) (eq2 : M*u*B=625*x+j) :
    j ≤ 625 ∧ (j=625 → u=2) := by
  have ub : D*B+1 ≤ 2*M*B := by
    have w := Nat.mul_le_mul_right B (show D+1 ≤ 2*M by omega)
    nlinarith only [w,bp]
  have ub2 := Nat.mul_le_mul_right u ub
  have bnd : j*x*u ≤ 1250*x+2*j := by
    nlinarith only [ub2,eq2,congrArg (·*u) eq1]
  have hj : j ≤ 625 := by
    by_contra! bad
    have left := Nat.mul_le_mul_left (j*x) us
    zify at bad xl left bnd
    nlinarith [mul_nonneg (by omega : 0 ≤ (j:ℤ)-626) (by omega : 0 ≤ (x:ℤ)-1)]
  refine ⟨hj,?_⟩
  rintro rfl
  by_contra! bad
  have w := Nat.mul_le_mul_left (625*x) (show 3 ≤ u by omega)
  nlinarith only [w,xl,bnd]

/-- A mirror obstruction using only the residue x≡−1 modulo 626 and x≡1 modulo 4. -/
theorem mirror_626 {x p r : ℕ} (xl : 626<x) (xm : x ≡ 625 [MOD 626]) (x4 : x%4=1)
    (pp : p.Prime) (p2 : p≠2) (rp : r.Prime) (supply : x ∣ p+1)
    (tree : Above p r) (seed : r ∣ 625*x*x+1) : False := by
  obtain ⟨u,ue⟩ := supply
  change p+1=x*u at ue
  have even : u%2=0 := by
    have h := congrArg (·%2) ue
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    rw [Nat.mul_mod,show x%2=1 by omega,one_mul,Nat.mod_mod] at h
    omega
  have us : 2 ≤ u := by
    by_contra! bad
    have hz : u=0 := by omega
    rw [hz,mul_zero] at ue
    omega
  have big := Nat.mul_le_mul_left x us
  have large := tree.le pp.pos
  obtain ⟨B,be⟩ := seed
  have full : 625*x*x+1=r*B := be
  have bp : 0<B := by
    by_contra! h
    have z : B=0 := by omega
    simp [z] at full
  have rb : 626 ∣ B := by
    have congr := (((Nat.ModEq.refl 625).mul xm).mul xm).add_right 1
    have mod0 : 625*x*x+1 ≡ 0 [MOD 626] := congr.trans (by decide +kernel)
    have div : 626 ∣ r*B := be ▸ Nat.modEq_zero_iff_dvd.mp mod0
    have cop : Nat.Coprime 626 r := (rp.coprime_iff_not_dvd.mpr (fun d => by
      have := Nat.le_of_dvd (by decide : 0<626) d;omega)).symm
    exact cop.dvd_of_dvd_mul_left div
  obtain ⟨M,D,mp,md,di,rep⟩ := tree.representation
  have whole : x∣(r+D)*B := by rw [rep,ue];exact ⟨M*u*B,by ring⟩
  have rearr : (r+D)*B=(D*B+1)+625*x*x := by nlinarith only [full]
  rw [rearr] at whole
  obtain ⟨j,je⟩ := (Nat.dvd_add_iff_left (dvd_mul_left x (625*x))).mpr whole
  have eq1 : j*x=D*B+1 := by rw [je,Nat.mul_comm]
  have eq2 : M*u*B=625*x+j := by
    apply Nat.eq_of_mul_eq_mul_right (m:=x) (by omega)
    have pos := congrArg (·*B) rep
    have px := congrArg (fun w=>M*w*B) ue
    nlinarith only [full,eq1,pos,px]
  obtain ⟨limit,fin⟩ := bound xl us di bp eq1 eq2
  have mod1 : j*x ≡ 1 [MOD 626] := by
    rw [eq1]
    exact (Nat.modEq_zero_iff_dvd.mpr (rb.mul_left D)).add_right 1
  have modj : j ≡ 625 [MOD 626] := calc
    j = j*1 := by omega
    _ ≡ j*(x*625) [MOD 626] := ((xm.mul_right 625).trans (by decide : 625*625 ≡ 1 [MOD 626])).symm.mul_left j
    _ = (j*x)*625 := by ring
    _ ≡ 1*625 [MOD 626] := mod1.mul_right 625
  change j%626=625%626 at modj
  have j625 : j=625 := by omega
  have two := fin j625
  have four : 4 ∣ M*u*B := by
    obtain ⟨z,eq⟩ := rb
    exact ⟨313*M*z,by rw [eq,two];ring⟩
  rw [eq2,j625] at four
  have rem := Nat.mod_eq_zero_of_dvd four
  rw [Nat.add_mod,Nat.mul_mod,x4] at rem
  norm_num at rem

/-- The obstruction applies to all e=2k+4 with k≡4 mod 8 and k≥5. -/
theorem not_five_general {k p r : ℕ} (large : 5 ≤ k) (phase : k%8=4)
    (pp : p.Prime) (p2 : p≠2) (rp : r.Prime)
    (supply : 5^k ∣ p+1) (tree : Above p r) (seed : r ∣ 5^(2*k+4)+1) : False := by
  have xm : (5:ℕ)^k ≡ 625 [MOD 626] := by
    have spl : k=8*(k/8)+4 := by omega
    rw [spl,pow_add,pow_mul]
    have per := (by decide : (5:ℕ)^8 ≡ 1 [MOD 626]).pow (k/8)
    rw [show (5:ℕ)^4=625 by decide]
    simpa only [one_pow,one_mul] using per.mul_right 625
  have x4 : (5:ℕ)^k%4=1 := by
    have yep := (by decide : (5:ℕ) ≡ 1 [MOD 4]).pow k
    change (5:ℕ)^k ≡ 1 [MOD 4]
    simpa only [one_pow] using yep
  apply mirror_626 (lt_of_lt_of_le (by decide : 626 < 5^5)
    (Nat.pow_le_pow_right (by decide) large)) xm x4 pp p2 rp supply tree
  have eq : 5^(2*k+4)=625*5^k*5^k := by rw [two_mul k,pow_add,pow_add];ring
  rwa [eq] at seed

theorem not_five {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (rp : r.Prime)
    (supply : 5^276 ∣ p+1) (tree : Above p r) (seed : r ∣ 5^556+1) : False :=
  not_five_general (by decide) (by decide) pp p2 rp supply tree seed

private theorem binary_size {x p r a : ℕ} (xp : x%2=1) (pp : p.Prime) (p2 : p≠2)
    (supply : x∣p+1) (tree : Above p r) (root : r∣2^a+1) : x*2 ≤ 2^a+2 := by
  have rl := Nat.le_of_dvd (by positivity : 0<2^a+1) root
  have pl := tree.le pp.pos
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  obtain ⟨u,ue⟩ := supply
  have even : u%2=0 := by
    have h := congrArg (·%2) ue
    rw [Nat.mul_mod,xp,one_mul,Nat.mod_mod] at h
    omega
  have us : 2 ≤ u := by
    by_contra! bad
    have zero : u=0 := by omega
    rw [zero,mul_zero] at ue
    omega
  have z := Nat.mul_le_mul_left x us
  omega

/-- Every such large supplier forces a binary exponent of at least 642. -/
theorem binary_floor {a p : ℕ} {P : Finset ℕ} (hP : ∀q∈P,q.Prime ∧ q≠2)
    (E : OddFiveSupply.balance a 556 P) (pm : p∈P) (supply : 5^276∣p+1) :
    642 ≤ a := by
  obtain ⟨r,rm,tree,root⟩ := FiveMirror.reaches hP E p pm
  have hp := hP p pm
  have bin := root.resolve_right (not_five hp.1 hp.2 (hP r rm).1 supply tree)
  have low := binary_size (by decide +kernel) hp.1 hp.2 supply tree bin
  by_contra! bad
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show a ≤ 641 by omega)
  exact (not_le_of_gt (by decide +kernel : 2^641+2<5^276*2)) (low.trans (Nat.add_le_add_right z 2))

#print axioms not_five_general
#print axioms not_five
#print axioms binary_floor
end Five556Supplier
