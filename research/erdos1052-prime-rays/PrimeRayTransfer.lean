import PrimeRayPeriod

/-! # Applying finite modular certificates to prime rays

A prime ray eventually exceeds any fixed modulus. If a sieve forces
periodic jumps at all coprime residues, the prime ray cannot continue.
-/
namespace PrimeRayTransfer

def PeriodTest (b c m : ℕ) : Prop :=
  ∀ u p : ℕ → ℕ, (∀ i, u i=b ∨ u i=c) →
    (∀ i, p (i+1)+1=2^(u i)*p i) → (∀ i, Nat.Coprime (p i) m) →
    ∃ N T, 0<T ∧ ∀ i, u (N+i+T)=u (N+i)

theorem no_pair {b c m : ℕ} (hm : 0 < m) (test : PeriodTest b c m)
    (p u : ℕ → ℕ) (prime : ∀ i, (p i).Prime) (oddPrime : ∀ i, 2<p i)
    (pos : ∀ i, 0<u i) (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (jumps : ∀ i, u i=b ∨ u i=c) : False := by
  have strict := PrimeRayPeriod.grows p u oddPrime pos step
  have lower (i : ℕ) : i≤p i := by
    induction i with
    | zero => omega
    | succ i ih => exact (Nat.succ_le_succ ih).trans (strict (Nat.lt_succ_self i))
  let q (i : ℕ) := p (m+1+i)
  let w (i : ℕ) := u (m+1+i)
  have hstep (i : ℕ) : q (i+1)+1=2^(w i)*q i := by simpa [q,w,Nat.add_assoc] using step (m+1+i)
  have safe (i : ℕ) : Nat.Coprime (q i) m := by
    apply (prime _).coprime_iff_not_dvd.mpr
    intro d
    have le := Nat.le_of_dvd hm d
    have lo := lower (m+1+i)
    omega
  exact PrimeRayPeriod.no_eventually_periodic q w (fun i => prime _) (fun i => oddPrime _)
    (fun i => pos _) hstep (test w q (fun i => jumps _) hstep safe)

theorem long_jumps {b c m r cutoff : ℕ} (hm : 0 < m) (test : PeriodTest b c m)
    (allowed : ∀ k, 0 < k → k % 4 = r → k < cutoff → k = b ∨ k = c)
    (p u : ℕ → ℕ) (prime : ∀ i, (p i).Prime) (oddPrime : ∀ i, 2<p i)
    (pos : ∀ i, 0<u i) (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (phase : ∃ s, ∀ i, s ≤ i → u i % 4 = r) :
    ∀ N, ∃ i, N ≤ i ∧ cutoff ≤ u i := by
  rintro N
  by_contra! small
  obtain ⟨s,stable⟩ := phase
  let off:=max N s
  let q (i : ℕ) := p (off+i)
  let w (i : ℕ) := u (off+i)
  have hstep (i : ℕ) : q (i+1)+1=2^(w i)*q i := by simpa [q,w,Nat.add_assoc] using step (off+i)
  apply no_pair hm test q w (fun i => prime _) (fun i => oddPrime _) (fun i => pos _) hstep
  intro i
  have nle : N≤off+i := (Nat.le_max_left _ _).trans (Nat.le_add_right _ _)
  have sle : s≤off+i := (Nat.le_max_right _ _).trans (Nat.le_add_right _ _)
  exact allowed _ (pos _) (stable _ sle) (small _ nle)

end PrimeRayTransfer
#print axioms PrimeRayTransfer.long_jumps
