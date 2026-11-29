import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A small sieve for the second exceptional primitive root. -/
namespace Primitive556Second
set_option maxHeartbeats 0
set_option maxRecDepth 3000
def modulus : ℕ := 5^20
def cofactor : ℕ := 67724854023999756013020567673709372648797463653640862653311543052377049045558747777103059718777615428954894874772771820515236206589385859209483830284643786299954652965701941112890996428475617089541037588784315771959421347849253496492170200625611230268277799820573354890349490402756727111661523505136398442112202189097373509504029478450808045481014438852434986969479322492981109375390001
def smallOffset (k : ℕ) : ℕ := (1001^k)%1668
def qval (k j : ℕ) := 2*5^k*(1668*j+smallOffset k)-1
def alive (k lo : ℕ) : Bool := (List.range 64).all fun i =>
  decide (qval k (lo+i)=1 ∨ cofactor%qval k (lo+i)≠0)
private theorem ok0_0 : alive 0 0=true := by decide +kernel
private theorem ok0_64 : alive 0 64=true := by decide +kernel
private theorem ok0_128 : alive 0 128=true := by decide +kernel
private theorem ok0_192 : alive 0 192=true := by decide +kernel
private theorem ok0_256 : alive 0 256=true := by decide +kernel
private theorem ok0_320 : alive 0 320=true := by decide +kernel
private theorem ok0_384 : alive 0 384=true := by decide +kernel
private theorem ok0_448 : alive 0 448=true := by decide +kernel
private theorem ok1_0 : alive 1 0=true := by decide +kernel
private theorem ok1_64 : alive 1 64=true := by decide +kernel
private theorem ok1_128 : alive 1 128=true := by decide +kernel
private theorem ok1_192 : alive 1 192=true := by decide +kernel
private theorem ok1_256 : alive 1 256=true := by decide +kernel
private theorem ok1_320 : alive 1 320=true := by decide +kernel
private theorem ok1_384 : alive 1 384=true := by decide +kernel
private theorem ok1_448 : alive 1 448=true := by decide +kernel
private theorem ok2_0 : alive 2 0=true := by decide +kernel
private theorem ok2_64 : alive 2 64=true := by decide +kernel
private theorem ok2_128 : alive 2 128=true := by decide +kernel
private theorem ok2_192 : alive 2 192=true := by decide +kernel
private theorem ok2_256 : alive 2 256=true := by decide +kernel
private theorem ok2_320 : alive 2 320=true := by decide +kernel
private theorem ok2_384 : alive 2 384=true := by decide +kernel
private theorem ok2_448 : alive 2 448=true := by decide +kernel
private theorem ok3_0 : alive 3 0=true := by decide +kernel
private theorem ok3_64 : alive 3 64=true := by decide +kernel
private theorem ok3_128 : alive 3 128=true := by decide +kernel
private theorem ok3_192 : alive 3 192=true := by decide +kernel
private theorem ok3_256 : alive 3 256=true := by decide +kernel
private theorem ok3_320 : alive 3 320=true := by decide +kernel
private theorem ok3_384 : alive 3 384=true := by decide +kernel
private theorem ok3_448 : alive 3 448=true := by decide +kernel
private theorem ok4_0 : alive 4 0=true := by decide +kernel
private theorem ok4_64 : alive 4 64=true := by decide +kernel
private theorem ok4_128 : alive 4 128=true := by decide +kernel
private theorem ok4_192 : alive 4 192=true := by decide +kernel
private theorem ok4_256 : alive 4 256=true := by decide +kernel
private theorem ok4_320 : alive 4 320=true := by decide +kernel
private theorem ok4_384 : alive 4 384=true := by decide +kernel
private theorem ok4_448 : alive 4 448=true := by decide +kernel
private theorem ok5_0 : alive 5 0=true := by decide +kernel
private theorem ok5_64 : alive 5 64=true := by decide +kernel
private theorem ok5_128 : alive 5 128=true := by decide +kernel
private theorem ok5_192 : alive 5 192=true := by decide +kernel
private theorem ok5_256 : alive 5 256=true := by decide +kernel
private theorem ok5_320 : alive 5 320=true := by decide +kernel
private theorem ok5_384 : alive 5 384=true := by decide +kernel
private theorem ok5_448 : alive 5 448=true := by decide +kernel
private theorem ok6_0 : alive 6 0=true := by decide +kernel
private theorem ok6_64 : alive 6 64=true := by decide +kernel
private theorem ok6_128 : alive 6 128=true := by decide +kernel
private theorem ok6_192 : alive 6 192=true := by decide +kernel
private theorem ok6_256 : alive 6 256=true := by decide +kernel
private theorem ok6_320 : alive 6 320=true := by decide +kernel
private theorem ok6_384 : alive 6 384=true := by decide +kernel
private theorem ok6_448 : alive 6 448=true := by decide +kernel
private theorem ok7_0 : alive 7 0=true := by decide +kernel
private theorem ok7_64 : alive 7 64=true := by decide +kernel
private theorem ok7_128 : alive 7 128=true := by decide +kernel
private theorem ok7_192 : alive 7 192=true := by decide +kernel
private theorem ok7_256 : alive 7 256=true := by decide +kernel
private theorem ok7_320 : alive 7 320=true := by decide +kernel
private theorem ok7_384 : alive 7 384=true := by decide +kernel
private theorem ok7_448 : alive 7 448=true := by decide +kernel
private theorem ok8_0 : alive 8 0=true := by decide +kernel
private theorem ok8_64 : alive 8 64=true := by decide +kernel
private theorem ok8_128 : alive 8 128=true := by decide +kernel
private theorem ok8_192 : alive 8 192=true := by decide +kernel
private theorem ok8_256 : alive 8 256=true := by decide +kernel
private theorem ok8_320 : alive 8 320=true := by decide +kernel
private theorem ok8_384 : alive 8 384=true := by decide +kernel
private theorem ok8_448 : alive 8 448=true := by decide +kernel
private theorem ok9_0 : alive 9 0=true := by decide +kernel
private theorem ok9_64 : alive 9 64=true := by decide +kernel
private theorem ok9_128 : alive 9 128=true := by decide +kernel
private theorem ok9_192 : alive 9 192=true := by decide +kernel
private theorem ok9_256 : alive 9 256=true := by decide +kernel
private theorem ok9_320 : alive 9 320=true := by decide +kernel
private theorem ok9_384 : alive 9 384=true := by decide +kernel
private theorem ok9_448 : alive 9 448=true := by decide +kernel
private theorem ok10_0 : alive 10 0=true := by decide +kernel
private theorem ok10_64 : alive 10 64=true := by decide +kernel
private theorem ok10_128 : alive 10 128=true := by decide +kernel
private theorem ok10_192 : alive 10 192=true := by decide +kernel
private theorem ok10_256 : alive 10 256=true := by decide +kernel
private theorem ok10_320 : alive 10 320=true := by decide +kernel
private theorem ok10_384 : alive 10 384=true := by decide +kernel
private theorem ok10_448 : alive 10 448=true := by decide +kernel
private theorem ok11_0 : alive 11 0=true := by decide +kernel
private theorem ok11_64 : alive 11 64=true := by decide +kernel
private theorem ok11_128 : alive 11 128=true := by decide +kernel
private theorem ok11_192 : alive 11 192=true := by decide +kernel
private theorem ok11_256 : alive 11 256=true := by decide +kernel
private theorem ok11_320 : alive 11 320=true := by decide +kernel
private theorem ok11_384 : alive 11 384=true := by decide +kernel
private theorem ok11_448 : alive 11 448=true := by decide +kernel
private theorem ok12_0 : alive 12 0=true := by decide +kernel
private theorem ok12_64 : alive 12 64=true := by decide +kernel
private theorem ok12_128 : alive 12 128=true := by decide +kernel
private theorem ok12_192 : alive 12 192=true := by decide +kernel
private theorem ok12_256 : alive 12 256=true := by decide +kernel
private theorem ok12_320 : alive 12 320=true := by decide +kernel
private theorem ok12_384 : alive 12 384=true := by decide +kernel
private theorem ok12_448 : alive 12 448=true := by decide +kernel
private theorem ok13_0 : alive 13 0=true := by decide +kernel
private theorem ok13_64 : alive 13 64=true := by decide +kernel
private theorem ok13_128 : alive 13 128=true := by decide +kernel
private theorem ok13_192 : alive 13 192=true := by decide +kernel
private theorem ok13_256 : alive 13 256=true := by decide +kernel
private theorem ok13_320 : alive 13 320=true := by decide +kernel
private theorem ok13_384 : alive 13 384=true := by decide +kernel
private theorem ok13_448 : alive 13 448=true := by decide +kernel
private theorem ok14_0 : alive 14 0=true := by decide +kernel
private theorem ok14_64 : alive 14 64=true := by decide +kernel
private theorem ok14_128 : alive 14 128=true := by decide +kernel
private theorem ok14_192 : alive 14 192=true := by decide +kernel
private theorem ok14_256 : alive 14 256=true := by decide +kernel
private theorem ok14_320 : alive 14 320=true := by decide +kernel
private theorem ok14_384 : alive 14 384=true := by decide +kernel
private theorem ok14_448 : alive 14 448=true := by decide +kernel
private theorem ok15_0 : alive 15 0=true := by decide +kernel
private theorem ok15_64 : alive 15 64=true := by decide +kernel
private theorem ok15_128 : alive 15 128=true := by decide +kernel
private theorem ok15_192 : alive 15 192=true := by decide +kernel
private theorem ok15_256 : alive 15 256=true := by decide +kernel
private theorem ok15_320 : alive 15 320=true := by decide +kernel
private theorem ok15_384 : alive 15 384=true := by decide +kernel
private theorem ok15_448 : alive 15 448=true := by decide +kernel
private theorem ok16_0 : alive 16 0=true := by decide +kernel
private theorem ok16_64 : alive 16 64=true := by decide +kernel
private theorem ok16_128 : alive 16 128=true := by decide +kernel
private theorem ok16_192 : alive 16 192=true := by decide +kernel
private theorem ok16_256 : alive 16 256=true := by decide +kernel
private theorem ok16_320 : alive 16 320=true := by decide +kernel
private theorem ok16_384 : alive 16 384=true := by decide +kernel
private theorem ok16_448 : alive 16 448=true := by decide +kernel
private theorem ok17_0 : alive 17 0=true := by decide +kernel
private theorem ok17_64 : alive 17 64=true := by decide +kernel
private theorem ok17_128 : alive 17 128=true := by decide +kernel
private theorem ok17_192 : alive 17 192=true := by decide +kernel
private theorem ok17_256 : alive 17 256=true := by decide +kernel
private theorem ok17_320 : alive 17 320=true := by decide +kernel
private theorem ok17_384 : alive 17 384=true := by decide +kernel
private theorem ok17_448 : alive 17 448=true := by decide +kernel
private theorem ok18_0 : alive 18 0=true := by decide +kernel
private theorem ok18_64 : alive 18 64=true := by decide +kernel
private theorem ok18_128 : alive 18 128=true := by decide +kernel
private theorem ok18_192 : alive 18 192=true := by decide +kernel
private theorem ok18_256 : alive 18 256=true := by decide +kernel
private theorem ok18_320 : alive 18 320=true := by decide +kernel
private theorem ok18_384 : alive 18 384=true := by decide +kernel
private theorem ok18_448 : alive 18 448=true := by decide +kernel
private theorem ok19_0 : alive 19 0=true := by decide +kernel
private theorem ok19_64 : alive 19 64=true := by decide +kernel
private theorem ok19_128 : alive 19 128=true := by decide +kernel
private theorem ok19_192 : alive 19 192=true := by decide +kernel
private theorem ok19_256 : alive 19 256=true := by decide +kernel
private theorem ok19_320 : alive 19 320=true := by decide +kernel
private theorem ok19_384 : alive 19 384=true := by decide +kernel
private theorem ok19_448 : alive 19 448=true := by decide +kernel
theorem covered (k chunk : ℕ) (hk : k≤19) (hc : chunk<8) : alive k (64*chunk)=true := by
  interval_cases k
  · interval_cases chunk
    · exact ok0_0
    · exact ok0_64
    · exact ok0_128
    · exact ok0_192
    · exact ok0_256
    · exact ok0_320
    · exact ok0_384
    · exact ok0_448
  · interval_cases chunk
    · exact ok1_0
    · exact ok1_64
    · exact ok1_128
    · exact ok1_192
    · exact ok1_256
    · exact ok1_320
    · exact ok1_384
    · exact ok1_448
  · interval_cases chunk
    · exact ok2_0
    · exact ok2_64
    · exact ok2_128
    · exact ok2_192
    · exact ok2_256
    · exact ok2_320
    · exact ok2_384
    · exact ok2_448
  · interval_cases chunk
    · exact ok3_0
    · exact ok3_64
    · exact ok3_128
    · exact ok3_192
    · exact ok3_256
    · exact ok3_320
    · exact ok3_384
    · exact ok3_448
  · interval_cases chunk
    · exact ok4_0
    · exact ok4_64
    · exact ok4_128
    · exact ok4_192
    · exact ok4_256
    · exact ok4_320
    · exact ok4_384
    · exact ok4_448
  · interval_cases chunk
    · exact ok5_0
    · exact ok5_64
    · exact ok5_128
    · exact ok5_192
    · exact ok5_256
    · exact ok5_320
    · exact ok5_384
    · exact ok5_448
  · interval_cases chunk
    · exact ok6_0
    · exact ok6_64
    · exact ok6_128
    · exact ok6_192
    · exact ok6_256
    · exact ok6_320
    · exact ok6_384
    · exact ok6_448
  · interval_cases chunk
    · exact ok7_0
    · exact ok7_64
    · exact ok7_128
    · exact ok7_192
    · exact ok7_256
    · exact ok7_320
    · exact ok7_384
    · exact ok7_448
  · interval_cases chunk
    · exact ok8_0
    · exact ok8_64
    · exact ok8_128
    · exact ok8_192
    · exact ok8_256
    · exact ok8_320
    · exact ok8_384
    · exact ok8_448
  · interval_cases chunk
    · exact ok9_0
    · exact ok9_64
    · exact ok9_128
    · exact ok9_192
    · exact ok9_256
    · exact ok9_320
    · exact ok9_384
    · exact ok9_448
  · interval_cases chunk
    · exact ok10_0
    · exact ok10_64
    · exact ok10_128
    · exact ok10_192
    · exact ok10_256
    · exact ok10_320
    · exact ok10_384
    · exact ok10_448
  · interval_cases chunk
    · exact ok11_0
    · exact ok11_64
    · exact ok11_128
    · exact ok11_192
    · exact ok11_256
    · exact ok11_320
    · exact ok11_384
    · exact ok11_448
  · interval_cases chunk
    · exact ok12_0
    · exact ok12_64
    · exact ok12_128
    · exact ok12_192
    · exact ok12_256
    · exact ok12_320
    · exact ok12_384
    · exact ok12_448
  · interval_cases chunk
    · exact ok13_0
    · exact ok13_64
    · exact ok13_128
    · exact ok13_192
    · exact ok13_256
    · exact ok13_320
    · exact ok13_384
    · exact ok13_448
  · interval_cases chunk
    · exact ok14_0
    · exact ok14_64
    · exact ok14_128
    · exact ok14_192
    · exact ok14_256
    · exact ok14_320
    · exact ok14_384
    · exact ok14_448
  · interval_cases chunk
    · exact ok15_0
    · exact ok15_64
    · exact ok15_128
    · exact ok15_192
    · exact ok15_256
    · exact ok15_320
    · exact ok15_384
    · exact ok15_448
  · interval_cases chunk
    · exact ok16_0
    · exact ok16_64
    · exact ok16_128
    · exact ok16_192
    · exact ok16_256
    · exact ok16_320
    · exact ok16_384
    · exact ok16_448
  · interval_cases chunk
    · exact ok17_0
    · exact ok17_64
    · exact ok17_128
    · exact ok17_192
    · exact ok17_256
    · exact ok17_320
    · exact ok17_384
    · exact ok17_448
  · interval_cases chunk
    · exact ok18_0
    · exact ok18_64
    · exact ok18_128
    · exact ok18_192
    · exact ok18_256
    · exact ok18_320
    · exact ok18_384
    · exact ok18_448
  · interval_cases chunk
    · exact ok19_0
    · exact ok19_64
    · exact ok19_128
    · exact ok19_192
    · exact ok19_256
    · exact ok19_320
    · exact ok19_384
    · exact ok19_448

theorem bound {p k d : ℕ} (hp : p.Prime) (div : p∣cofactor) (small : k≤19)
    (eq : p+1=2*5^k*d) (md : d%1668=smallOffset k) : 854017≤d := by
  have inv : qval k (d/1668)=p := by
    dsimp [qval]
    rw [←md,Nat.add_comm (1668*(d/1668)),Nat.mod_add_div]
    omega
  let j := d/1668
  have ex : 512≤j := by
    by_contra! sm
    have ck := covered k (j/64) small (by omega)
    have z := of_decide_eq_true (List.all_eq_true.mp ck (j%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    rw [Nat.add_comm (64*(j/64)),Nat.mod_add_div] at z
    change qval k (d/1668)=1 ∨ cofactor%qval k (d/1668)≠0 at z
    rw [inv] at z
    exact z.elim hp.ne_one (fun h=>h (Nat.mod_eq_zero_of_dvd div))
  have pos : 0<smallOffset k := by interval_cases k <;> decide
  dsimp [j] at ex
  omega

/-- Check the two possible signs of the residual seed, after all other roots
are shown to have residue −1 modulo the twentieth power of five. -/
def loneCheck : Bool := (List.range 5).all fun k=>(List.range 2).all fun sg=>
  (List.range 132).all fun t=>
    let v := (if sg=0 then cofactor%modulus else modulus-cofactor%modulus)+1+modulus*t
    let mul := 2*5^k
    decide (v%mul≠0 ∨ (v/mul)%1668≠smallOffset k ∨ 10000000000000 ≤ v/mul)

private theorem loneTable : loneCheck=true := by decide +kernel

theorem lone_bound {p k d : ℕ} (hk : k≤4) (eq : p+1=2*5^k*d)
    (md : d%1668=smallOffset k)
    (hs : p%modulus=cofactor%modulus ∨ p%modulus=modulus-cofactor%modulus) :
    10000000000000 ≤ d := by
  by_contra! low
  have bk : 2*5^k≤1250 := by interval_cases k <;> decide
  have bd := Nat.mul_le_mul bk (show d≤9999999999999 by omega)
  have mv : modulus = 95367431640625 := by decide
  have bound : p/modulus<132 := by rw [mv];omega
  obtain ⟨sg,ls,sign⟩ : ∃sg : ℕ, sg<2 ∧ (if sg=0 then cofactor%modulus else modulus-cofactor%modulus)=p%modulus := by
    rcases hs with h|h
    · exact ⟨0,by decide,h.symm⟩
    · exact ⟨1,by decide,h.symm⟩
  obtain ck := List.all_eq_true.mp loneTable k (List.mem_range.mpr (by omega))
  obtain ck' := List.all_eq_true.mp ck sg (List.mem_range.mpr ls)
  obtain c := of_decide_eq_true (List.all_eq_true.mp ck' (p/modulus) (List.mem_range.mpr bound))
  simp only [sign] at c
  have v : p%modulus+1+modulus*(p/modulus)=2*5^k*d := by have := Nat.mod_add_div p modulus;omega
  rw [v,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by positivity : 0<2*5^k)] at c
  exact c.elim (fun z=>z rfl) (fun z=>z.elim (fun wrong=>wrong md) (by omega))

end Primitive556Second
