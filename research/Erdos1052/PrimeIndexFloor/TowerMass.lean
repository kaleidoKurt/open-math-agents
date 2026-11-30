import Mathlib

/-! Multiplicative visit counts in Pixelstorm44's reduction, PR 91041.
For a finite bound containing the prime factors of a component, the
nonterminal visits telescope into its exact product of successor ratios. -/
namespace OMA.ElevenTowerMass
open Finset

abbrev stops : Finset ℕ := {2,3,37,257}
abbrev MulLaw (v : ℕ → ℕ → ℕ) := ∀r x y, x ≠ 0 → y ≠ 0 → v r (x*y)=v r x+v r y
abbrev StopLaw (v : ℕ → ℕ → ℕ) := ∀r p, p∈stops → v r p=if r=p then 1 else 0
abbrev StepLaw (v : ℕ → ℕ → ℕ) := ∀r p : ℕ, p.Prime → p∉stops →
  v r p=v r (p+1)+(if r=p then 1 else 0)
def ordinary (N : ℕ) := (range (N+1)).filter (fun r : ℕ => r.Prime ∧ r∉stops)
def weight (v : ℕ → ℕ → ℕ) (I : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  ∏ r∈I,(f r)^(v r x)
abbrev mass (v : ℕ → ℕ → ℕ) := weight v stops id

theorem mass_formula (v : ℕ → ℕ → ℕ) (x : ℕ) :
    mass v x=2^(v 2 x)*3^(v 3 x)*37^(v 37 x)*257^(v 257 x) := by
  simp [mass,weight,stops]; ring

private theorem weight_mul {v} (vm : MulLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    weight v I f (x*y)=weight v I f x*weight v I f y := by
  simp only [weight,vm _ _ _ hx hy,pow_add,Finset.prod_mul_distrib]

private theorem weight_one {v} (vm : MulLaw v) (I : Finset ℕ) (f : ℕ → ℕ) :
    weight v I f 1=1 := by
  have zero (r : ℕ) : v r 1=0 := by
    have h:=vm r 1 1 (by decide) (by decide)
    simp only [one_mul] at h
    omega
  simp [weight,zero]

private theorem weight_stop {v} (vt : StopLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {p : ℕ} (hp : p∈stops) : weight v I f p=if p∈I then f p else 1 := by
  classical
  by_cases h : p∈I <;> simp [weight,fun r=>vt r p hp,apply_ite,h]

private theorem weight_step {v} (vs : StepLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hn : p∉stops) :
    weight v I f p=weight v I f (p+1)*(if p∈I then f p else 1) := by
  classical
  simp only [weight,fun r=>vs r p hp hn,pow_add,Finset.prod_mul_distrib]
  by_cases h : p∈I <;> simp [apply_ite,h]

private abbrev Conserves (v : ℕ → ℕ → ℕ) (I : Finset ℕ) (x : ℕ) :=
  mass v x * weight v I id x=x * weight v I (·+1) x

private theorem lift_mass {v} (vm : MulLaw v) {I : Finset ℕ} {x : ℕ} (hx : x≠0)
    (primes : ∀p, p.Prime → p∣x → Conserves v I p) : Conserves v I x := by
  induction x using Nat.recOnMul with
  | zero => contradiction
  | one => simp only [Conserves,mass,weight_one vm,one_mul]
  | prime p hp => exact primes p hp dvd_rfl
  | mul a b ia ib =>
    have za:=left_ne_zero_of_mul hx
    have zb:=right_ne_zero_of_mul hx
    have ha:=ia za (fun p hp hd=>primes p hp (hd.mul_right b))
    have hb:=ib zb (fun p hp hd=>primes p hp (hd.mul_left a))
    dsimp only [Conserves,mass] at ha hb ⊢
    simp only [weight_mul vm _ _ za zb]
    calc _ = (weight v stops id a * weight v I id a)*(weight v stops id b * weight v I id b) := by ring
         _ = _ := by rw [ha,hb]; ring

theorem conserve {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    (N x : ℕ) (hx : x≠0) (bound : ∀p, p.Prime → p∣x → p≤N) :
    mass v x * weight v (ordinary N) id x=x * weight v (ordinary N) (·+1) x := by
  let I:=ordinary N
  apply lift_mass vm hx
  suffices all : ∀p, p.Prime → p≤N → Conserves v I p by
    exact fun p hp hd=>all p hp (bound p hp hd)
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro pp lim
    by_cases stop : p∈stops
    · have off : p∉I := fun h=>(mem_filter.mp h).2.2 stop
      simp only [Conserves,mass,weight_stop vt _ _ stop,if_pos stop,if_neg off,id_eq,mul_one]
    · have inI : p∈I := mem_filter.mpr ⟨mem_range.mpr (by omega),pp,stop⟩
      have p2 : p≠2 := by rintro rfl; exact stop (by decide)
      have odd:=pp.eq_two_or_odd.resolve_left p2
      have decomp : p+1=2*((p+1)/2) := by omega
      have two:=pp.two_le
      have next : Conserves v I (p+1) := by
        apply lift_mass vm (Nat.succ_ne_zero _)
        intro r rp hit
        change r∣p+1 at hit
        rw [decomp] at hit
        have little : r<p := by
          rcases rp.dvd_mul.mp hit with divides|divides
          · have := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp divides
            omega
          · have := Nat.le_of_dvd (show 0<(p+1)/2 by omega) divides
            omega
        exact ih r little rp (little.le.trans lim)
      dsimp only [Conserves,mass] at next ⊢
      rw [weight_step vs _ _ pp stop,weight_step vs I id pp stop,weight_step vs I (·+1) pp stop]
      simp only [if_neg stop,if_pos inI,id_eq,mul_one]
      calc _ = p*(weight v stops id (p+1)*weight v I id (p+1)) := by ring
           _ = _ := by rw [next]; ring

theorem mass_ge {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {x : ℕ} (hx : x≠0) : x ≤ mass v x := by
  let I:=ordinary x
  have eq:=conserve vm vt vs x x hx (fun _ _ hd=>Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd)
  have comp : weight v I id x≤weight v I (·+1) x :=
    Finset.prod_le_prod' (fun r _=>Nat.pow_le_pow_left (Nat.le_succ r) _)
  have pos : 0<weight v I id x :=
    Finset.prod_pos (fun r hr=>pow_pos (mem_filter.mp hr).2.1.pos _)
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left x comp).trans eq.symm.le

theorem mass_part {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {x X : ℕ} (hz : X≠0) (dv : x∣X) (high : mass v X≤2*X) : mass v x≤2*x := by
  obtain ⟨y,rfl⟩:=dv
  have z:=right_ne_zero_of_mul hz
  have m:=mass_ge vm vt vs z
  change weight v stops id (x*y)≤2*(x*y) at high
  rw [weight_mul vm _ _ (left_ne_zero_of_mul hz) z,←mul_assoc] at high
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ m).trans high) (Nat.pos_of_ne_zero z)

end OMA.ElevenTowerMass
