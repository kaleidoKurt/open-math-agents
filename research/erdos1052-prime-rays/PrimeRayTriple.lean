import PrimeRayTransfer

/-! # Three ordinary prime steps

The modulo-five distinction is due to @ubuwaits for steps of sizes one
and three. A jump of size seven has the same action as three modulo five.
An obstruction to the pair three/seven therefore also excludes the full
alphabet one/three/seven for an infinite ray of primes above five.
-/
namespace PrimeRayTriple

abbrev Step (q r : ℕ) : Prop :=
  r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧ (q+1=2*r ∨ q+1=8*r ∨ q+1=128*r)

theorem wellFounded_of_sieve {m : ℕ} (hm : 0 < m) (test : PrimeRayTransfer.PeriodTest 3 7 m) :
    WellFounded Step := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨fun ⟨f,hf⟩ => ?_⟩
  have allowed n : f n % 5 ≠ 0 := fun h => by
    have dvd := Nat.dvd_iff_mod_eq_zero.mpr h
    have eq := ((hf n).1.dvd_iff_eq (by decide : 5≠1)).mp dvd
    have := (hf n).2.1
    omega
  have trans n : f (n+1)%5≠4 ∧
      (f n%5=3 → f (n+1)%5=3 ∧ (f (n+1)+1=8*f n ∨ f (n+1)+1=128*f n)) ∧
      (f n%5=2 → f (n+1)%5=3) ∧
      (f n%5=1 → f (n+1)%5=1 → f (n+1)+1=2*f n) := by
    have := allowed n
    have := allowed (n+1)
    rcases (hf n).2.2.2.2 with h | h | h <;> omega
  by_cases hit : ∃ k, f k%5=3
  · obtain ⟨k,hk⟩ := hit
    have stuck (i : ℕ) : f (k+i)%5=3 := by
      induction i with
      | zero => simpa using hk
      | succ i ih => exact ((trans (k+i)).2.1 ih).1
    let q (i : ℕ) := f (k+i)
    let u (i : ℕ) := if q (i+1)+1=8*q i then 3 else 7
    have pair (i : ℕ) : u i=3 ∨ u i=7 := by
      by_cases h : q (i+1)+1=8*q i <;> simp [u,h]
    have step (i : ℕ) : q (i+1)+1=2^(u i)*q i := by
      have cases : q (i+1)+1=8*q i ∨ q (i+1)+1=128*q i := ((trans (k+i)).2.1 (stuck i)).2
      dsimp only [u]
      split <;> rename_i h
      · simpa using h
      · simpa using cases.resolve_left h
    exact PrimeRayTransfer.no_pair hm test q u (fun i => (hf (k+i)).1)
      (fun i => (by have := (hf (k+i)).2.1;dsimp [q]; omega))
      (fun i => by have := pair i;omega) step pair
  · push Not at hit
    have ones n : f (n+1)%5=1 := by
      have h2 : f (n+1)%5 ≠ 2 := fun h => hit _ ((trans (n+1)).2.2.1 h)
      have := (trans n).1
      have := allowed (n+1)
      have := hit (n+1)
      omega
    apply PrimeRayPeriod.no_eventually_periodic (fun n => f (n+1)) (fun _ => 1)
      (fun i => (hf (i+1)).1) (fun i => by have := (hf (i+1)).2.1;omega) (fun _ => by decide)
    · intro n
      simpa using (trans (n+1)).2.2.2 (ones n) (ones (n+1))
    · exact ⟨0,1,by decide,fun _ => rfl⟩

end PrimeRayTriple
#print axioms PrimeRayTriple.wellFounded_of_sieve
