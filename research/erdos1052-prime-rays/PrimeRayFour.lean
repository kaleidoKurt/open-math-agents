import PrimeRayCounts

/-! # Separating four prime-chain multipliers by residues modulo five

The phase distinction is due to @ubuwaits. The 3/7 jump obstruction is
kernel-checked in PrimeRayCounts. The single additional hypothesis here
is that a path with jump exponents 1 and 5 cannot consist entirely of primes.
-/
namespace PrimeRayFour

abbrev Step (q r : ℕ) := r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧
  (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r)

def NoOneFive : Prop :=
  ∀ p u : ℕ → ℕ, (∀ i, (p i).Prime) → (∀ i, 2<p i) →
    (∀ i, p (i+1)+1=2^(u i)*p i) → (∀ i, u i=1 ∨ u i=5) → False

theorem noOneFive_of_sieve {m : ℕ} (hm : 0 < m) (test : PrimeRayTransfer.PeriodTest 1 5 m) :
    NoOneFive := by
  intro p u primes lower step jumps
  exact PrimeRayTransfer.no_pair hm test p u primes lower (fun i => by have := jumps i; omega) step jumps

theorem wellFounded_of_noOneFive (h15 : NoOneFive) : WellFounded Step := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨f,hf⟩ => ?_⟩
  have safe n : f n % 5 ≠ 0 := by
    intro h
    have he := ((hf n).1.dvd_iff_eq (by decide : 5≠1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    have := (hf n).2.1
    omega
  have trans n : f (n+1)%5≠4 ∧
      (f n%5=3 → f (n+1)%5=3 ∧ (f (n+1)+1=8*f n ∨ f (n+1)+1=128*f n)) ∧
      (f n%5=2 → f (n+1)%5=3) ∧
      (f n%5=1 → f (n+1)%5=1 → (f (n+1)+1=2*f n ∨ f (n+1)+1=32*f n)) := by
    have := safe n
    have := safe (n+1)
    rcases (hf n).2.2.2.2 with h | h | h | h <;> omega
  by_cases hit : ∃ k, f k%5=3
  · obtain ⟨k,hk⟩ := hit
    have stuck (i : ℕ) : f (k+i)%5=3 := by
      induction i with
      | zero => simpa using hk
      | succ i ih => exact ((trans (k+i)).2.1 ih).1
    let q (i : ℕ) := f (k+i)
    let u (i : ℕ) := if q (i+1)+1=8*q i then 3 else 7
    have pair i : u i=3 ∨ u i=7 := by
      by_cases h : q (i+1)+1=8*q i <;> simp [u,h]
    have step i : q (i+1)+1=2^(u i)*q i := by
      have cases : q (i+1)+1=8*q i ∨ q (i+1)+1=128*q i := ((trans (k+i)).2.1 (stuck i)).2
      dsimp only [u]
      split <;> rename_i h
      · simpa using h
      · simpa using cases.resolve_left h
    exact PrimeRayCounts.no_three_seven q u (fun i => (hf (k+i)).1)
      (fun i => by have := (hf (k+i)).2.1; dsimp [q]; omega) step pair
  · push Not at hit
    have ones n : f (n+1)%5=1 := by
      have h2 : f (n+1)%5≠2 := fun h => hit _ ((trans (n+1)).2.2.1 h)
      have := (trans n).1
      have := safe (n+1)
      have := hit (n+1)
      omega
    let q (i : ℕ) := f (i+1)
    let u (i : ℕ) := if q (i+1)+1=2*q i then 1 else 5
    have pair i : u i=1 ∨ u i=5 := by
      by_cases h : q (i+1)+1=2*q i <;> simp [u,h]
    have step i : q (i+1)+1=2^(u i)*q i := by
      have cases : q (i+1)+1=2*q i ∨ q (i+1)+1=32*q i :=
        (trans (i+1)).2.2.2 (ones i) (ones (i+1))
      dsimp only [u]
      split <;> rename_i h
      · simpa using h
      · simpa using cases.resolve_left h
    exact h15 q u (fun i => (hf (i+1)).1) (fun i => by have := (hf (i+1)).2.1; dsimp [q]; omega)
      step pair

theorem jumps_at_least_nine (h15 : NoOneFive) (p u : ℕ → ℕ) (hp : ∀ i, (p i).Prime)
    (h2 : ∀ i, 2<p i) (hu : ∀ i, 0<u i) (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (odd : ∃ s : ℕ, ∀ i : ℕ, s ≤ i → u i % 2 = 1) : ∀ N, ∃ i, N ≤ i ∧ 9 ≤ u i := by
  intro N
  by_contra! small
  obtain ⟨s,ho⟩ := odd
  let off := max (max s N) 6
  have inc := PrimeRayPeriod.grows p u h2 hu step
  have lower i : i≤p i := by
    induction i with
    | zero => omega
    | succ i ih => exact (Nat.succ_le_succ ih).trans (inc (Nat.lt_succ_self i))
  have hi (i : ℕ) : 5<p (off+i) := by
    have := lower (off+i)
    have : 6≤off := Nat.le_max_right _ _
    omega
  apply (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_of_noOneFive h15)).false
  refine ⟨fun i => p (off+i), fun i => ⟨hp _, hi i, hp _, hi (i+1), ?_⟩⟩
  have base : max s N ≤ off := Nat.le_max_left _ _
  have hs := (Nat.le_max_left s N).trans (base.trans (Nat.le_add_right off i))
  have hn := (Nat.le_max_right s N).trans (base.trans (Nat.le_add_right off i))
  have := ho (off+i) hs
  have := small (off+i) hn
  have := hu (off+i)
  have choice : u (off+i)=1 ∨ u (off+i)=3 ∨ u (off+i)=5 ∨ u (off+i)=7 := by omega
  have edge := step (off+i)
  rcases choice with h|h|h|h <;> rw [h] at edge <;> simp only [Nat.reducePow] at edge <;> tauto

end PrimeRayFour
#print axioms PrimeRayFour.noOneFive_of_sieve
#print axioms PrimeRayFour.wellFounded_of_noOneFive
#print axioms PrimeRayFour.jumps_at_least_nine
