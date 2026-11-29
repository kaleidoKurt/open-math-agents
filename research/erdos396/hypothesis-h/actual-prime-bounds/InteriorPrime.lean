import ResidueCarry
import HornerDense

/-! Exact evaluated quotient phases for an arbitrary true prime factor of a composite row. -/
open Polynomial
namespace Erdos396.InteriorPrime

/-- No primality or distribution assumption enters the phased remainder test. The
    low and high margins use the actual residue and can therefore be asymmetric. -/
theorem exact_quotient_phase {M A H Q R f b shift : ℤ} {p k n : ℕ}
    (hM : 0<M) (hp : 0<p) (hsite : M*(n:ℤ)=A*f+M*shift)
    (hf : f=Q*H^k+R) (hrow : H=b*(p:ℤ)) :
    let P := (p:ℤ)^k
    let C := A*b^k*Q
    let r := C%M
    let E := A*R+M*shift
    ((n:ℤ)/P=C/M ∧ P≤2*((n:ℤ)%P)) ↔
      P*(M-2*r)≤2*E ∧ E<P*(M-r) := by
  dsimp only
  rw [Erdos396.Hypothesis.exact_margin hM (pow_pos (by exact_mod_cast hp) k)]
  have hd : M*(n:ℤ)-(p:ℤ)^k*(A*b^k*Q)=A*R+M*shift := by
    rw [hsite,hf,hrow,mul_pow];ring
  have hres := Int.emod_add_mul_ediv (A*b^k*Q) M
  rw [hd]
  have hh : A*b^k*Q-M*(A*b^k*Q/M)=A*b^k*Q%M := by omega
  rw [hh]

/-- An interior residue and a nonnegative error shorter than one p^k period
    already suffice. The cofactor b need not be bounded independently of z. -/
theorem positive_error {M A H Q R f b shift : ℤ} {p k n : ℕ}
    (hM : 0<M) (hp : p.Prime) (hk : 0<k) (hsite : M*(n:ℤ)=A*f+M*shift)
    (hf : f=Q*H^k+R) (hrow : H=b*(p:ℤ)) (hphase : M≤2*((A*b^k*Q)%M))
    (hE0 : 0≤A*R+M*shift) (hE1 : A*R+M*shift<(p:ℤ)^k) :
    p^k ≤ 2*(n%p^k) ∧ 1 ≤ n.centralBinom.factorization p := by
  have hP : 0<(p:ℤ)^k := pow_pos (by exact_mod_cast hp.pos) _
  have hlt := Int.emod_lt_of_pos (A*b^k*Q) hM
  have e := (exact_quotient_phase hM hp.pos hsite hf hrow).2 ⟨
    (mul_nonpos_of_nonneg_of_nonpos hP.le (by omega)).trans (by omega),
    hE1.trans_le (le_mul_of_one_le_right hP.le (by omega))⟩
  have hc : p^k ≤ 2*(n%p^k) := by exact_mod_cast e.2
  exact ⟨hc,Erdos396.Hypothesis.supplies_one hp hk hc⟩

end Erdos396.InteriorPrime
#print axioms Erdos396.InteriorPrime.positive_error
