import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! A sound depth-limited supplier search on any finite actual prime lineage.
The resource type can encode available small children and the remaining 3-valuations.
The Graham one-step bound used below is due to @studer. -/
namespace ElevenLookahead
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def weight : List ℕ → ℚ
  | [] => 1
  | p::ps => W p * weight ps

def walk {σ : Type} (step : σ → ℕ → ℕ → σ → Prop) : σ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | s, r, p::ps => ∃ s', step s r p s' ∧ walk step s' p ps

private theorem positive (p : ℕ) : 0 ≤ W p := by unfold W; positivity
private theorem one_le_B {r : ℕ} (hr : 2≤r) : 1≤B r := by
  exact (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1 / r)).trans (one_add_le_B hr)

theorem graham {σ : Type} {step : σ → ℕ → ℕ → σ → Prop}
    (grows : ∀ {s r p s'}, step s r p s' → 2*r≤p+1) :
    ∀ {s r ps}, 2≤r → walk step s r ps → W r * weight ps ≤ B r := by
  intro s r ps
  induction ps generalizing s r with
  | nil =>
    intro hr _
    simpa [W,B,weight] using one_add_le_B hr
  | cons p ps ih =>
    intro hr h
    obtain ⟨s',edge,tail⟩ := h
    have hg := grows edge
    have hsmall := ih (s:=s') (r:=p) (by omega) tail
    exact (mul_le_mul_of_nonneg_left hsmall (positive r)).trans (B_step hr hg)

end ElevenLookahead

namespace ElevenTrapRatio
open ElevenLookahead

/-- The bound at a trapped prime before or at its first merge or 3-event. -/
def psi (c r : ℕ) : ℚ := (c:ℚ)*((r:ℚ)+1)/((c:ℚ)*r-1)

private theorem rational_step {c b r p : ℚ} (hr : 2≤r) (hp : 2≤p)
    (hc : 1≤c) (hb : 1≤b) (h : c*(b+1)*r ≤ b*(p+1)) :
    ((r+1)/r)*(b*(p+1)/(b*p-1)) ≤ c*(r+1)/(c*r-1) := by
  have hr0 : 0<r := by linarith
  have bp : 0<b*p-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤p)]
  have cr : 0<c*r-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0≤r)]
  calc
    _ = (r+1)*(b*(p+1)/(r*(b*p-1))) := by field_simp
    _ ≤ (r+1)*(c/(c*r-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply (div_le_div_iff₀ (mul_pos hr0 bp) cr).mpr
      nlinarith only [h]
    _ = _ := by ring

private theorem w_eq {r : ℕ} (hr : 2≤r) : W r=((r:ℚ)+1)/r := by
  unfold W
  have hpos : (r:ℚ)≠0 := by exact_mod_cast (by omega : r≠0)
  field_simp

private theorem alone {c r : ℕ} (hc : 1≤c) (hr : 2≤r) : W r ≤ psi c r := by
  have hcr : 2≤c*r := by nlinarith
  have hcrq : (2:ℚ)≤(c:ℚ)*r := by exact_mod_cast hcr
  have hrq : (2:ℚ)≤r := by exact_mod_cast hr
  rw [w_eq hr,psi]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- A trapped edge either remains in the trapped class with growth c+1, or
has its first nonunary factor and grows by 2c. All later edges may be arbitrary. -/
theorem before_first_merge {σ : Type} {step : σ → ℕ → ℕ → σ → Prop}
    (trapped : ℕ → Prop) (c : ℕ) (hc : 1≤c)
    (grow : ∀{s r p s'},step s r p s' → 2*r≤p+1)
    (fork : ∀{s r p s'},step s r p s' → trapped r →
      (trapped p ∧ (c+1)*r≤p+1) ∨ 2*c*r≤p+1) :
    ∀ {s r ps}, 2≤r → trapped r → walk step s r ps → W r * weight ps ≤ psi c r := by
  intro s r ps
  induction ps generalizing s r with
  | nil =>
    intro hr _ _
    simpa [weight] using alone hc hr
  | cons p ps ih =>
    intro hr tr h
    obtain ⟨s',edge,tail⟩ := h
    have p2 := grow edge
    have hp : 2≤p := by omega
    have hrq : (2:ℚ)≤r := by exact_mod_cast hr
    have hpq : (2:ℚ)≤p := by exact_mod_cast hp
    have hcq : (1:ℚ)≤c := by exact_mod_cast hc
    have wpos : 0≤W r := by unfold W; positivity
    change W r * (W p * weight ps) ≤ psi c r
    rcases fork edge tr with ⟨tr',slow⟩|fast
    · apply (mul_le_mul_of_nonneg_left (ih hp tr' tail) wpos).trans
      rw [w_eq hr]
      apply rational_step hrq hpq hcq hcq
      have mul := Nat.mul_le_mul_left c slow
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc] using
        (show ((c*((c+1)*r):ℕ):ℚ) ≤ ((c*(p+1):ℕ):ℚ) from by exact_mod_cast mul)
    · apply (mul_le_mul_of_nonneg_left (graham grow hp tail) wpos).trans
      rw [w_eq hr]
      have fast' : (2:ℚ)*c*r≤p+1 := by exact_mod_cast fast
      simpa [B,psi] using rational_step (r:=(r:ℚ)) (p:=(p:ℚ)) (b:=1)
        hrq hpq hcq (le_refl _) (by nlinarith only [fast'])

private theorem two_mod_15 (k : ℕ) : 2^k%15=2^(k%4)%15 := by
  obtain ⟨u,t,ht,rfl⟩ : ∃ u t, t<4 ∧ k=4*u+t := ⟨k/4,k%4,by omega,by omega⟩
  have eq : (2:ℕ)^(4*u+t) ≡ 2^t [MOD 15] := by
    rw [pow_add,pow_mul]
    have one : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
    simpa using (one.pow u).mul_right (2^t)
  have mod4 : (4*u+t)%4=t := by omega
  rw [mod4]
  exact eq

/-- Every unary parent in this residue class grows by at least a factor of eight
and remains in this class. -/
theorem unary_residue {r p k : ℕ} (res : r%15=13) (pr : p.Prime) (hp : 5<p)
    (shape : p+1=2^k*r) : p%15=13 ∧ k%4=3 ∧ 8*r≤p+1 := by
  have n3 : p%3≠0 := fun h => (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp
    (Nat.dvd_of_mod_eq_zero h) |> (by omega : 3=p → False)
  have n5 : p%5≠0 := fun h => (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp
    (Nat.dvd_of_mod_eq_zero h) |> (by omega : 5=p → False)
  have eq := congrArg (·%15) shape
  rw [Nat.mul_mod,two_mod_15,res] at eq
  have hh : k%4<4 := by omega
  have both : p%15=13 ∧ k%4=3 := by
    interval_cases h : k%4 <;> norm_num [h] at eq ⊢ <;> omega
  refine ⟨both.1,both.2,?_⟩
  have grow : (2:ℕ)^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [shape]
  exact Nat.mul_le_mul_right r grow

/-- The odd cofactor is 1 for a unary edge. For every other edge its
lower bound can be read off from the remaining valuation and socket data. -/
theorem supplier_fork {c r p k d : ℕ} (hc : c≤7) (res : r%15=13)
    (pr : p.Prime) (hp : 5<p) (hk : 1≤k)
    (shape : p+1=2^k*d*r) (cofactor : d=1 ∨ c≤d) :
    (p%15=13 ∧ (c+1)*r≤p+1) ∨ 2*c*r≤p+1 := by
  rcases cofactor with rfl|large
  · obtain ⟨same,_,grow⟩ := unary_residue res pr hp (by simpa using shape)
    exact Or.inl ⟨same, (Nat.mul_le_mul_right r (by omega : c+1≤8)).trans grow⟩
  · have two : (2:ℕ)^1 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    exact Or.inr ((Nat.mul_le_mul_right r (Nat.mul_le_mul two large)).trans_eq shape.symm)

theorem socket_identity {c r : ℕ} (hc : 1≤c) (hr : 2≤r) :
    W r * (((c:ℚ)*r)/((c:ℚ)*r-1)) = psi c r := by
  rw [w_eq hr,psi]
  have hr' : (r:ℚ)≠0 := by exact_mod_cast (by omega : r≠0)
  field_simp

#print axioms supplier_fork
#print axioms unary_residue
#print axioms socket_identity

#print axioms before_first_merge
end ElevenTrapRatio
