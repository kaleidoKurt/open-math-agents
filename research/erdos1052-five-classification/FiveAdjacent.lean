import EvenTwoSieve

/-! # Four exclusions for even exponents of five

FactorDB supplied divisors of the primitive cofactors at indices 674, 698,
706 and 718. The kernel checks the divisibilities and the two Lucas-certified
prime chains. The other indices below the resulting bound use the registered sieve.
The registered sieve is by adammcarter and b-ionut-r, and the parity
restriction on seed primes is by PianothShaveck. The arithmetic certificate
uses the verified modular power function from FiveIndexPair.
FactorDB primitive cofactor records (5^(2q)+1)/26:
https://factordb.com/index.php?id=1100000000001421811
https://factordb.com/index.php?id=1100000000000371652
https://factordb.com/index.php?id=1100000000001619456
https://factordb.com/index.php?id=1100000000000301823 -/
namespace FiveAdjacent
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem mod_power {p b t fuel : ℕ} (ht : t<2^fuel) :
    (b : ZMod p)^t = (FiveIndexPair.modPow p b fuel t : ℕ) := by
  rw [←Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (FiveIndexPair.modPow_modEq p b fuel t ht).symm

private theorem certified {p b fuel : ℕ} (fs : List ℕ) (ht : p-1<2^fuel)
    (hp : 1<p) (fac : fs.prod=p-1) (pr : ∀q∈fs, Nat.Prime q)
    (full : FiveIndexPair.modPow p b fuel (p-1)=1)
    (parts : fs.all (fun q => FiveIndexPair.modPow p b fuel ((p-1)/q) != 1) = true) : Nat.Prime p := by
  apply lucas_primality p (b:ZMod p)
  · rw [mod_power ht,full,Nat.cast_one]
  · intro q prime divides
    rw [←fac] at divides
    obtain ⟨t,tm,dt⟩ := (Prime.dvd_prod_iff prime.prime).mp divides
    have qt := (Nat.prime_dvd_prime_iff_eq prime (pr t tm)).mp dt
    subst t
    have check :=  List.all_eq_true.mp parts q tm
    have short := (Nat.div_le_self (p-1) q).trans_lt ht
    rw [mod_power short,←Nat.cast_one (R:=ZMod p)]
    intro bad
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp bad
    change _%p=1%p at eq
    rw [Nat.mod_eq_of_lt (FiveIndexPair.modPow_lt _ _ _ _ (by omega)),Nat.mod_eq_of_lt hp] at eq
    simp [eq] at check

private theorem prime106053317 : Nat.Prime 106053317 := by
  apply certified (b:=2) (fuel:=27) [2, 2, 1061, 24989] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide +kernel
  · decide +kernel

private theorem prime127623647 : Nat.Prime 127623647 := by
  apply certified (b:=5) (fuel:=27) [2, 19, 839, 4003] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide +kernel
  · decide +kernel

private theorem prime5615440469 : Nat.Prime 5615440469 := by
  apply certified (b:=2) (fuel:=33) [2, 2, 11, 127623647] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals first | exact prime127623647 | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime505981162067068145908227086733253 : Nat.Prime 505981162067068145908227086733253 := by
  apply certified (b:=2) (fuel:=109) [2, 2, 3, 337, 547, 1549, 247957, 106053317, 5615440469] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime106053317 | exact prime5615440469 | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime72670906717 : Nat.Prime 72670906717 := by
  apply certified (b:=2) (fuel:=37) [2, 2, 3, 19, 229, 359, 3877] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num
  · decide +kernel
  · decide +kernel

theorem no_674 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p) : e%1348≠674 := by
  intro h
  obtain ⟨next,_,_,_,_,square,seed,_⟩ := facts hP (hK5 e) E
  have div : 1+5^674∣1+5^e := one_add_pow_dvd_of_odd_mul h
  have p := seed 505981162067068145908227086733253 prime505981162067068145908227086733253 (by decide) (by decide)
    ((by decide +kernel : 505981162067068145908227086733253∣1+5^674).trans div)
  have j := next 65719 (by norm_num) (by decide) (by decide) _ p (by decide)
  have k := next 53 (by decide) (by decide) (by decide) _ j (by decide)
  exact square 3 (by decide) (by decide) (by decide) 53 k (by decide)


theorem no_718 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p) : e%1436≠718 := by
  intro h
  obtain ⟨next,_,_,_,_,square,seed,_⟩ := facts hP (hK5 e) E
  have div : 1+5^718∣1+5^e := one_add_pow_dvd_of_odd_mul h
  have p := seed 72670906717 prime72670906717 (by decide) (by decide)
    ((by decide +kernel : 72670906717∣1+5^718).trans div)
  have j := next 647 (by norm_num) (by decide) (by decide) _ p (by decide)
  exact square 3 (by decide) (by decide) (by decide) 647 j (by decide)

private theorem residue_block {w d e : ℕ} (odd : w%2=1) (wm : w%3=2) (divide : w∣1+5^d)
    (residue : ∀p : ℕ,p.Prime → p≠2 → p∣1+5^e → p%3=1) : e%(2*d)≠d := by
  intro h
  obtain ⟨p,pr,pw,pm⟩ := exists_prime_mod3 w wm
  have pn : p≠2 := by rintro rfl;omega
  have lift : 1+5^d∣1+5^e := one_add_pow_dvd_of_odd_mul h
  have := residue p pr pn (pw.trans (divide.trans lift))
  omega

theorem prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : n.factorization 5%4=2) {p : ℕ} (hp : p.Prime) (hd : p∣n.factorization 5/2) :
    421≤p := by
  have old := EvenTwoSieve.prime_divisors hn hs he hp hd
  obtain ⟨hP,_,E⟩ := setup hn hs
  let e := n.factorization 5
  change e%4=2 at he
  change p∣e/2 at hd
  have evenE : Even e := ⟨e/2,by omega⟩
  have res := fun q hq h2 hf =>
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP E evenE (p:=q) hq h2 hf
  have half : e%(2*(2*p))=2*p := by
    calc
      _ = (2*(e/2))%(2*(2*p)) := by congr 1;omega
      _ = 2*((e/2)%(2*p)) := Nat.mul_mod_mul_left _ _ _
      _ = 2*p := by rw [mod_of_dvd_odd hd (by omega)]
  by_contra! small
  have tab : ∀j:Fin 84, (337+j.val).Prime →
    337+j.val ∈ ([337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419] : List ℕ) := by decide +kernel
  have jm : 337+(p-337)=p := by omega
  have mem := tab ⟨p-337,by omega⟩ (by simpa [jm] using hp)
  change 337+(p-337)∈_ at mem
  rw [jm] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_674 hP E half
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.w9_sieve hP E 694 (by decide) half
  · exact residue_block (w:=1534325453) (by decide) (by decide) (by decide +kernel : 1534325453∣1+5^698) res half
  · exact residue_block (w:=236074365365859253218295757) (by decide) (by decide)
      (by decide +kernel : 236074365365859253218295757∣1+5^706) res half
  · exact no_718 hP E half
  all_goals exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.w9_sieve hP E _ (by decide) half

theorem lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : n.factorization 5%4=2) (large : 2<n.factorization 5) :
    842≤n.factorization 5 := by
  let t:=n.factorization 5/2
  have pos : 1<t := by dsimp [t];omega
  have mp := Nat.minFac_prime (by omega : t≠1)
  have lb := prime_divisors hn hs he mp (Nat.minFac_dvd t)
  have le := Nat.le_of_dvd (by omega : 0<t) (Nat.minFac_dvd t)
  have z : 421≤t := lb.trans le
  dsimp [t] at z
  omega

end FiveAdjacent
