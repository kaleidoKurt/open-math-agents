import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! Arithmetic used in the finite-component obstruction for the two binary
halves. The decreasing path estimate is the registered Graham estimate. -/
namespace TerminalSpan
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def base (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def weight (p : ℕ) : ℚ := if p=3 then 32/21 else if p=11 then 8/7 else base p

theorem le_base (p : ℕ) : weight p ≤ base p := by
  by_cases a : p=3
  · subst p; norm_num [weight,base]
  by_cases b : p=11
  · subst p; norm_num [weight,base]
  simp [weight,a,b]

theorem initial {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤weight p := by
  by_cases a : p=3
  · subst p; norm_num [weight]
  by_cases b : p=11
  · subst p; norm_num [weight]
  simpa [weight,base,a,b] using one_add_le_B hp

theorem step {p c : ℕ} (pr : p.Prime) (nf : p≠5) (hc : 2≤c) (dbl : 2*c≤p+1)
    (dvd : c∣p+1) : (1+1/(c:ℚ))*weight p ≤ weight c := by
  have nw : (0:ℚ)≤1+1/(c:ℚ) := by positivity
  by_cases a : c=3
  · subst c
    by_cases b : p=11
    · subst p; norm_num [weight]
    have lo : 17≤p := by
      by_contra! sm
      interval_cases p <;> norm_num at *
    have bound : weight p ≤ base 17 := (le_base p).trans (B_anti (by decide) lo)
    calc
      _ ≤ (1+1/(3:ℚ))*base 17 := mul_le_mul_of_nonneg_left bound nw
      _ ≤ _ := by norm_num [weight,base]
  by_cases b : c=11
  · subst c
    have lo : 43≤p := by
      by_contra! sm
      obtain ⟨k,h⟩ := dvd
      have : k=2 ∨ k=3 := by omega
      rcases this with e|e
      · have : p=21 := by omega
        subst p; norm_num at pr
      · have : p=32 := by omega
        subst p; norm_num at pr
    have bound : weight p ≤ base 43 := (le_base p).trans (B_anti (by decide) lo)
    calc
      _ ≤ (1+1/(11:ℚ))*base 43 := mul_le_mul_of_nonneg_left bound nw
      _ ≤ _ := by norm_num [weight,base]
  calc
    _ ≤ (1+1/(c:ℚ))*base p := mul_le_mul_of_nonneg_left (le_base p) nw
    _ ≤ _ := by simpa [weight,base,a,b] using B_step hc dbl

theorem paths (g : ℕ → ℕ) (P : Finset ℕ)
    (pr : ∀p∈P,p.Prime ∧ p≠5)
    (lt : ∀p∈P,g p∈P → g p<p)
    (inj : ∀p∈P,∀q∈P,g p∈P → g p=g q → p=q)
    (edge : ∀p∈P,g p∈P → 2*g p≤p+1 ∧ g p∣p+1) :
    ∏p∈P,(1+1/(p:ℚ)) ≤ ∏q∈P.filter (fun q => g q∉P),weight q := by
  apply path_bound g weight P.card P rfl (fun p m => (pr p m).1.pos) lt inj
    (fun p m => initial (pr p m).1.two_le)
  exact fun p m gm => step (pr p m).1 (pr p m).2 (pr _ gm).1.two_le
    (edge p m gm).1 (edge p m gm).2

/-- The common-denominator numerator is a positive integer. -/
theorem separation {H b T t N : ℕ} (budget : t≤T)
    (ord : (2:ℚ)^b/5^T < N/(2^H*5^t)) :
    1/(2^H*5^T:ℚ) ≤ N/(2^H*5^t)-(2:ℚ)^b/5^T := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le budget
  rw [pow_add] at ord ⊢
  have id : (2:ℚ)^b*2^H < N*5^d := by
    apply (mul_lt_mul_iff_left₀ (show (0:ℚ)<5^t by positivity)).mp
    have h := (div_lt_div_iff₀ (by positivity) (by positivity)).mp ord
    linarith only [h, show (2:ℚ)^b*(2^H*5^t)=5^t*(2^b*2^H) by ring,
      show (N:ℚ)*(5^t*5^d)=5^t*(N*5^d) by ring]
  have nat : 2^b*2^H+1≤N*5^d := by exact Nat.succ_le_of_lt (by exact_mod_cast id)
  have h : (2:ℚ)^b*2^H+1≤N*5^d := by exact_mod_cast nat
  field_simp
  nlinarith only [h]

theorem smooth_terminal {p u v : ℕ} (pr : p.Prime) (small : p<4096)
    (hu : 0<u) (hv : 0<v) (eqn : p+1=2^u*5^v) :
    p ∈ ([19,79,199,499,1249,1279,1999] : List ℕ) := by
  have ul : u<13 := by
    by_contra! big
    have x := Nat.pow_le_pow_right (by decide : 0<2) big
    have y := Nat.le_mul_of_pos_right (2^u) (by positivity : 0<5^v)
    norm_num at x
    omega
  have vl : v<6 := by
    by_contra! big
    have x := Nat.pow_le_pow_right (by decide : 0<5) big
    have y := Nat.le_mul_of_pos_left (5^v) (by positivity : 0<2^u)
    norm_num at x
    omega
  have tab : ∀ i : Fin 13, ∀ j : Fin 6, let x := 2^i.val*5^j.val-1;
      if 0 < i.val ∧ 0 < j.val ∧ x<4096 then
        x∈([19,79,199,499,1249,1279,1999] : List ℕ) ∨
          ([3,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ).any
            (fun q => decide (1<q ∧ q<x ∧ q∣x))=true
      else True := by decide +kernel
  have h := tab ⟨u,ul⟩ ⟨v,vl⟩
  dsimp only at h
  rw [←eqn] at h
  simp only [Nat.add_sub_cancel,if_pos (show 0<u ∧ 0<v ∧ p<4096 from ⟨hu,hv,small⟩)] at h
  rcases h with good | divisor
  · exact good
  · obtain ⟨q,_,test⟩ := List.any_eq_true.mp divisor
    obtain ⟨gt,lt,d⟩ := of_decide_eq_true test
    exact False.elim ((pr.eq_one_or_self_of_dvd q d).elim (by omega) (by omega))

theorem target_margins :
    (32/21:ℚ)*(512/503)*(4097/4095)^2 < (25/16)*(512/513) ∧
    (512/503:ℚ)*(4097/4095)^25 < (5^25/2^58)*(512/513) ∧
    (5^25/2^58:ℚ)*(512/511)<4/3 ∧
    (4/3:ℚ)*(65536/65535)<25/16 ∧ (25/16:ℚ)<2 ∧
    (32/31:ℚ)*(65536/65535)<5^25/2^58 ∧ (5^25/2^58:ℚ)<16/15 ∧
    (25/16:ℚ)*(5^25/2^58)<13/8 ∧
    (11/32:ℚ)<1-(16/25)*(32768/32767) ∧ (1:ℚ)-16/25<3/8 := by decide +kernel

end TerminalSpan

#print axioms TerminalSpan.paths
#print axioms TerminalSpan.separation
#print axioms TerminalSpan.smooth_terminal
#print axioms TerminalSpan.target_margins
