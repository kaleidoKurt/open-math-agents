import QuotientSupply

/-! Resultant exclusion for every prime dividing the normalized factor. -/
namespace Erdos396.NormalizedCRT
open Polynomial

/-- A prime dividing b, and hence F(T), cannot divide G(T) whenever
the fixed excluded integer contains |Res(F,G)|. -/
theorem exclusive_root {F G : ℤ[X]} {T b E p : ℕ}
    (hdeg : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0)
    (hf : (b:ℤ) ∣ F.eval (T:ℤ)) (hc : b.Coprime E)
    (hres : (F.resultant G F.natDegree G.natDegree).natAbs ∣ E)
    (hp : p.Prime) (hpb : p∣b) :
    (p:ℤ) ∣ F.eval (T:ℤ) ∧ ¬(p:ℤ) ∣ G.eval (T:ℤ) := by
  have hpf : (p:ℤ)∣F.eval (T:ℤ) := (show (p:ℤ)∣(b:ℤ) by exact_mod_cast hpb).trans hf
  refine ⟨hpf,?_⟩
  intro hpg
  obtain ⟨u,v,_,_,heq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl hdeg
  have he := congrArg (Polynomial.eval (T:ℤ)) heq
  simp only [eval_add,eval_mul,eval_C] at he
  have divides : (p:ℤ) ∣ F.resultant G F.natDegree G.natDegree := he ▸
    dvd_add (dvd_mul_of_dvd_left hpf _) (dvd_mul_of_dvd_left hpg _)
  have hE := (Int.natCast_dvd.mp divides).trans hres
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpb hE) hc

/-- The exact cyclotomic-style application with several competing
polynomials. Coprimality with one prescribed E protects all roots. -/
theorem simple_exclusive_roots {F : ℤ[X]} {others : Finset ℤ[X]} {T b E : ℕ}
    (hdeg : F.natDegree ≠ 0) (hf : (b:ℤ) ∣ F.eval (T:ℤ)) (hc : b.Coprime E)
    (hder : (F.resultant F.derivative F.natDegree F.derivative.natDegree).natAbs ∣ E)
    (hother : ∀ G ∈ others, (F.resultant G F.natDegree G.natDegree).natAbs ∣ E) :
    ∀ p : ℕ, p.Prime → p∣b → (p:ℤ)∣F.eval (T:ℤ) ∧ ¬(p:ℤ)∣F.derivative.eval (T:ℤ) ∧
      ∀ G ∈ others, ¬(p:ℤ)∣G.eval (T:ℤ) := by
  intro p hp hpb
  have h := exclusive_root (Or.inl hdeg) hf hc hder hp hpb
  exact ⟨h.1,h.2,fun G hG => (exclusive_root (Or.inl hdeg) hf hc (hother G hG) hp hpb).2⟩

/-- For exclusion of prime factors of the quotient, E and M may overlap:
the primes shared by E and M are already excluded by the prescribed unit u. -/
theorem positive_quotient_avoiding (F : ℤ[X]) (hzero : F.eval 0=1) (hlc : 0 < F.leadingCoeff)
    {M E : ℕ} (hM : 1<M) (hsq : Squarefree M) (hE : E≠0)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) (A B : ℕ) :
    ∃ T b : ℕ, A<T ∧ B<b ∧ F.eval (T:ℤ)=(M:ℤ)*b ∧
      (b:ℤ) ≡ u [ZMOD (M:ℤ)] ∧ b.Coprime M ∧ b.Coprime E ∧
      ∀ p ∈ M.primeFactors, (F.eval (T:ℤ)).natAbs.factorization p=1 := by
  classical
  let S := E.primeFactors.filter fun p => ¬p∣M
  let C := S.prod id
  have hmc : M.Coprime C := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨he,hn⟩ := Finset.mem_filter.mp hp
    exact ((Nat.mem_primeFactors.mp he).1.coprime_iff_not_dvd.mpr hn).symm
  obtain ⟨T,b,ht,hb,_,hf,hbu,hbM,hbC,hp⟩ := positive_quotient F hzero hlc hM hsq hmc hroot u hu A B
  refine ⟨T,b,ht,hb,hf,hbu,hbM,Nat.coprime_of_dvd ?_,hp⟩
  intro p hprime hpb hpe
  by_cases hpm : p∣M
  · exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hpb hpm) hbM
  · have hm : p∈S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime,hpe,hE⟩,hpm⟩
    have hpc : p∣C := Finset.dvd_prod_of_mem id hm
    exact (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt hpb hpc) hbC

example : 1188^2+1 = 65*21713 ∧ 21713 % 65 = 3 ∧
    Nat.Coprime 21713 65 ∧ Nat.Coprime 21713 6 ∧ 6∣1188 := by decide

#print axioms positive_quotient_avoiding
#print axioms exclusive_root
#print axioms simple_exclusive_roots
end Erdos396.NormalizedCRT
