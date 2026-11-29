import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2

/-! A candidate for the one-recipient balance above 751 must start with
1531. If the next prime is 3061 the successor consumes 1531. If it is
3967, that successor consumes 31, and the next prime is 6007 or 6143.
The successor of 6143 spends the final factor of three. The statements
below cancel these contributions and bound the three smaller balances.
The underlying exponent-eleven balance is due to RGerhardt-Pressmind.
The starting equation and earlier prime classification come from PR 109296. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1
open Finset

private theorem pass_balance {R F : Finset ℕ} (sub : F ⊆ R) {x y l d l' d' c : ℕ}
    (hc : 0 < c) (hl : l*(∏ p ∈ F, (p+1)) = c*l') (hd : d*(∏ p ∈ F, p) = c*d')
    (bal : x*l*(∏ p ∈ R, (p+1)) = y*d*(∏ p ∈ R, p)) :
    x*l'*(∏ p ∈ R \ F, (p+1)) = y*d'*(∏ p ∈ R \ F, p) := by
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at bal
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = x*(c*l')*(∏ p ∈ R \ F, (p+1)) := by ring
    _ = x*l*((∏ p ∈ R \ F, (p+1))*(∏ p ∈ F, (p+1))) := by rw [← hl]; ring
    _ = y*d*((∏ p ∈ R \ F, p)*(∏ p ∈ F, p)) := bal
    _ = y*(c*d')*(∏ p ∈ R \ F,p) := by rw [← hd]; ring
    _ = _ := by ring

private theorem below_removed {R F : Finset ℕ} {L p : ℕ}
    (h : R.filter (· ≤ L) = F) (hp : p ∈ R \ F) : L < p := by
  rcases mem_sdiff.mp hp with ⟨hr,hf⟩
  by_contra! small
  apply hf
  rw [← h]
  exact mem_filter.mpr ⟨hr,small⟩



/-- These are the only possible initial segments ending at the given prime. -/
def H1 : Prop :=
  ∀ (p : Nat) (S : Finset Nat), p.Prime → 53≤p →
    (∀r∈S,751<r ∧ r.Prime ∧ r∉({257,331,661} : Finset Nat)) →
    ((2^(8*p)+1)/257)*2^55*(∏r∈S,(r+1))=2^(8*p+1)*70183444046217*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=1 →
    S.filter (·≤3061)={1531,3061} ∨
    S.filter (·≤6007)={1531,3967,6007} ∨
    S.filter (·≤6143)={1531,3967,6143}

/-- Uniform prime-index bound for the tail strictly above 3061. -/
def H2 : Prop :=
  ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
    (∀r∈U,3061<r ∧ r.Prime ∧ r∉({257,331,661} : Finset Nat)) →
    ((2^(8*p)+1)/257)*2^58*(∏r∈U,(r+1))=2^(8*p+1)*560917812599139*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P

/-- Uniform prime-index bound for the tail strictly above 6007. -/
def H3 : Prop :=
  ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
    (∀r∈U,6007<r ∧ r.Prime ∧ r∉({257,331,661} : Finset Nat)) →
    ((2^(8*p)+1)/257)*2^67*(∏r∈U,(r+1))=2^(8*p+1)*287163537350999781*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P

/-- Uniform prime-index bound for the tail strictly above 6143. -/
def H4 : Prop :=
  ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
    (∀r∈U,6143<r ∧ r.Prime ∧ r∉({257,331,661} : Finset Nat)) →
    ((2^(8*p)+1)/257)*2^75*(∏r∈U,(r+1))=2^(8*p+1)*73514136455820483473*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=0 → p≤P

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H2 := by
  rintro cls ⟨A,left⟩ ⟨B,middle⟩ ⟨D,right⟩
  refine ⟨max A (max B D),?_⟩
  intro p S pp big ordinary balance free total
  have reduced {q c z k cost : Nat} {F : Finset Nat}
      (hit : S.filter (·≤q)=F) (pos : 0<c)
      (num : 2^55*(∏r∈F,(r+1))=c*2^z) (den : 70183444046217*(∏r∈F,r)=c*k)
      (budget : (∑r∈F,(r+1).factorization 3)=cost) :
      (∀r∈S\F,q<r ∧ r.Prime ∧ r∉({257,331,661} : Finset Nat)) ∧
      ((2^(8*p)+1)/257)*2^z*(∏r∈S\F,(r+1))=2^(8*p+1)*k*(∏r∈S\F,r) ∧
      (∀r∈S\F,¬257∣r+1) ∧ (∑r∈S\F,(r+1).factorization 3)=1-cost := by
    have sub : F⊆S := by rw [←hit]; exact filter_subset _ _
    refine ⟨fun r m=>⟨below_removed hit m,(ordinary r (mem_sdiff.mp m).1).2⟩,
      pass_balance sub pos num den balance,fun r m=>free r (mem_sdiff.mp m).1,?_⟩
    have s := total
    rw [←sum_sdiff (f:=fun r : Nat => (r+1).factorization 3) sub,budget] at s
    omega
  rcases cls p S pp big ordinary balance free total with h|h|h
  · obtain ⟨pr,bal,no,th⟩ := reduced (c:=586373) (z:=58) (k:=560917812599139) (cost:=0) h
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (left p _ pp big pr bal no th).trans (le_max_left _ _)
  · obtain ⟨pr,bal,no,th⟩ := reduced (c:=8916623) (z:=67) (k:=287163537350999781) (cost:=0) h
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (middle p _ pp big pr bal no th).trans ((le_max_left B D).trans (le_max_right A _))
  · obtain ⟨pr,bal,no,th⟩ := reduced (c:=35619) (z:=75) (k:=73514136455820483473) (cost:=1) h
        (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (right p _ pp big pr bal no th).trans ((le_max_right B D).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1
