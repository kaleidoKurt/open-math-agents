import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! A bounded number of purely unary steps below the source at a prime multiplier
congruent to one modulo six. The source and graph hypotheses are those in
VestigeClub's exponent-eleven normalization. -/
namespace ElevenPrimeTop

def vertex (h k : ℕ) := 2^k*h+1

private theorem down {R : Finset ℕ}
    (cl : ∀r∈R,∀s,s.Prime → s≠2 → s≠3 → s∣r+1 → s∈R)
    {h j d : ℕ} (large : 4≤h)
    (pr : ∀i, j ≤ i → i ≤ j+d → (vertex h i).Prime)
    (top : vertex h (j+d)∈R) : vertex h j∈R := by
  induction d with
  | zero => simpa using top
  | succ d ih =>
    apply ih (fun i l r=>pr i l (by omega))
    have hp := pr (j+d) (by omega) (by omega)
    have po : 0<2^(j+d) := by positivity
    have size : 4<vertex h (j+d) := by unfold vertex; nlinarith
    apply cl _ top _ hp (by omega) (by omega)
    refine ⟨2,?_⟩
    simp only [vertex,show j+(d+1)=j+d+1 by omega,pow_succ]; ring

private theorem parameters (k : ℕ) : ∃h : ℕ, 4≤h ∧ h%13=6 ∧ 257*h+1=2^(48*k+32) := by
  induction k with
  | zero => exact ⟨16711935,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨h,large,rem,he⟩ := ih
    let c : ℕ := (2^48-1)/257
    have hc : 257*c+1=2^48 := by decide
    have rc : c%13=0 := by decide
    refine ⟨2^48*h+c,by omega,?_,?_⟩
    · rw [Nat.add_mod,Nat.mul_mod,rem,rc]; decide
    · rw [show 48*(k+1)+32=(48*k+32)+48 by omega,pow_add,←he]
      nlinarith only [hc]

/-- In the two successive rows of dyadic candidates, at least one of the
first fifteen candidates is composite. In a squarefree closed forest the first
such value splits into at least two distinct ordinary prime factors. -/
theorem first_fork {k S : ℕ} {R : Finset ℕ} (source : S*257=2^(8*(6*k+7))+1)
    (roots : ∀q, q.Prime → q≠2 → q≠3 → q∣S → q∈R)
    (cl : ∀r∈R,∀s,s.Prime → s≠2 → s≠3 → s∣r+1 → s∈R)
    (no7 : 7∉R) :
    ∃h h' : ℕ, S=vertex h 8 ∧ 2*h+2=512*vertex h' 8 ∧
      ((∃i, 1 ≤ i ∧ i ≤ 8 ∧ ¬(vertex h i).Prime) ∨
       (∃i, 2 ≤ i ∧ i ≤ 8 ∧ ¬(vertex h' i).Prime)) := by
  obtain ⟨h',large',rem',e⟩ := parameters k
  let h := 65536*h'+255
  have large : 4≤h := by dsimp [h]; omega
  have shape : S=vertex h 8 := by
    rw [show 8*(6*k+7)=(48*k+32)+24 by omega,pow_add,←e] at source
    dsimp [h,vertex]; norm_num at *; omega
  have link : 2*h+2=512*vertex h' 8 := by simp [h,vertex]; ring
  refine ⟨h,h',shape,link,?_⟩
  by_contra! fail
  obtain ⟨one,two⟩ := fail
  have sSize : 4<S := by rw [shape]; dsimp [vertex]; omega
  have memS : vertex h 8∈R := by
    rw [←shape]; apply roots _ (shape ▸ one 8 (by decide) (by decide)) (by omega) (by omega) dvd_rfl
  have end1 := down cl (j:=1) (d:=7) large (fun i l r=>one i l r) memS
  have s'Size : 4<vertex h' 8 := by dsimp [vertex]; omega
  have memS' : vertex h' 8∈R := by
    apply cl _ end1 _ (two 8 (by decide) (by decide)) (by omega) (by omega)
    use 512
    calc
      vertex h 1+1=2*h+2 := by simp [vertex,Nat.add_assoc]
      _ = 512*vertex h' 8 := link
      _ = _ := Nat.mul_comm ..
  have end2 := down cl (j:=2) (d:=6) large' (fun i l r=>two i l r) memS'
  have forb13 : 13∣vertex h' 2+1 := by
    apply Nat.dvd_of_mod_eq_zero; dsimp [vertex]; omega
  have mem13 := cl _ end2 13 (by decide) (by decide) (by decide) forb13
  exact no7 (cl 13 mem13 7 (by decide) (by decide) (by decide) (by decide))

/-- Clearing the weight of a complete eight-vertex row replaces its source by
its companion two multiplier units below and lowers the binary exponent by sixteen. -/
theorem row_cancellation {h T : ℕ} (link : 2*h+2=512*T) :
    vertex h 8 * (∏ i ∈ Finset.range 8, (vertex h (i+1)+1)) =
      2^16*T*(∏ i ∈ Finset.range 8, vertex h (i+1)) := by
  have first : vertex h 1+1=512*T := by simpa [vertex,Nat.add_assoc] using link
  have step (i : ℕ) : vertex h (i+1)+1=2*vertex h i := by simp only [vertex,pow_succ]; ring
  simp only [Finset.prod_range_succ,Finset.prod_range_zero,Nat.reduceAdd,one_mul]
  rw [first]
  repeat' rw [show vertex h 8+1=2*vertex h 7 from step 7]
  repeat' rw [show vertex h 7+1=2*vertex h 6 from step 6]
  repeat' rw [show vertex h 6+1=2*vertex h 5 from step 5]
  repeat' rw [show vertex h 5+1=2*vertex h 4 from step 4]
  repeat' rw [show vertex h 4+1=2*vertex h 3 from step 3]
  repeat' rw [show vertex h 3+1=2*vertex h 2 from step 2]
  repeat' rw [show vertex h 2+1=2*vertex h 1 from step 1]
  ring

#print axioms row_cancellation
#print axioms first_fork
end ElevenPrimeTop
