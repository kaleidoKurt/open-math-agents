import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-! Exclusions for generalized Fermat valuations of the five-exponent.

Wilfrid Keller's base-five Generalized Fermat Factors table gives the factors.
http://www.prothsearch.com/GFN05.html
The balance and propagation lemmas are due to @adammcarter. The even seed
residue lemma is due to @PianothShaveck. This proof uses the team's checked
binary modular exponentiation (EvenFastBlock). All table entries used below
are rechecked inside Lean.
-/
namespace FiveFermatValuation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]


private theorem mod_power {p b t fuel : ℕ} (ht : t<2^fuel) :
    (b : ZMod p)^t = (modPow p b fuel t : ℕ) := by
  rw [←Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (modPow_modEq p b fuel t ht).symm

private theorem certified {p b fuel : ℕ} (fs : List ℕ) (ht : p-1<2^fuel)
    (hp : 1<p) (fac : fs.prod=p-1) (pr : ∀q∈fs, Nat.Prime q)
    (full : modPow p b fuel (p-1)=1)
    (parts : fs.all (fun q => modPow p b fuel ((p-1)/q) != 1) = true) : Nat.Prime p := by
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
    rw [Nat.mod_eq_of_lt (modPow_lt _ _ _ _ (by omega)),Nat.mod_eq_of_lt hp] at eq
    simp [eq] at check


private theorem seed_div {q r : ℕ} (check : (modPow q 5 (r+1) (2^r)+1)%q=0) :
    q∣1+5^(2^r) := by
  have limit : 2^r<2^(r+1) := by rw [pow_succ]; have := Nat.two_pow_pos r; omega
  have h := (modPow_modEq q 5 (r+1) (2^r) limit).add_right 1
  change (modPow q 5 (r+1) (2^r)+1)%q=(5^(2^r)+1)%q at h
  exact Nat.dvd_of_mod_eq_zero (by rwa [Nat.add_comm,←h])

private theorem bad_factor {e q r : ℕ}
    (res : ∀p:ℕ,p.Prime → p≠2 → p∣1+5^e → p%3=1)
    (odd : ¬2∣q) (rem : q%3=2) (power : (modPow q 5 (r+1) (2^r)+1)%q=0)
    (cls : e%(2*(2^r))=2^r) : False := by
  obtain ⟨p,hp,d,bad⟩ := exists_prime_mod3 q rem
  have seed := (d.trans (seed_div power)).trans (one_add_pow_dvd_of_odd_mul cls)
  have := res p hp (fun eq=>odd (eq ▸ d)) seed
  omega

private theorem prime1639391317 : Nat.Prime 1639391317 := by
  apply certified (b:=2) (fuel:=31) [2, 2, 3, 32077, 4259] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime19988838858438475777 : Nat.Prime 19988838858438475777 := by
  apply certified (b:=10) (fuel:=65) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 19, 1639391317] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime1639391317 | norm_num
  · decide +kernel
  · decide +kernel

theorem excluded_balance {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (even : Even e) :
    ∀r∈([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28] : List ℕ), e%(2*2^r)≠2^r := by
  have res := fun p hp hn hd => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP E even (p:=p) hp hn hd
  obtain ⟨nextP,_,unique,_,_,square,seed,_⟩ := facts hP (hK5 e) E
  intro r hr cls
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad_factor (q:=222098200322834700098885633) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=1503233) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=125960554963956072449) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=163841) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=1367005311397627489855671697409) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=65537) res (by decide) (by decide) (by decide +kernel) cls
  · have root := seed 39714817 (by norm_num) (by decide) (by decide)
      ((seed_div (q:=39714817) (r:=16) (by decide +kernel)).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 138863 (by norm_num) (by decide) (by decide) 39714817 root (by decide)
    exact (by decide : 39714817≠138863) (unique 11 (by decide) (by decide) (by decide) 39714817 root 138863 child (by decide) (by decide))
  · have root := seed 786433 (by norm_num) (by decide) (by decide)
      ((seed_div (q:=786433) (r:=17) (by decide +kernel)).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 35747 (by norm_num) (by decide) (by decide) 786433 root (by decide)
    exact square 3 (by decide) (by decide) (by decide) 35747 child (by decide)
  · have root := seed 14155777 (by norm_num) (by decide) (by decide)
      ((seed_div (q:=14155777) (r:=18) (by decide +kernel)).trans (one_add_pow_dvd_of_odd_mul cls))
    exact square 13 (by decide) (by decide) (by decide) 14155777 root (by decide)
  · exact bad_factor (q:=7340033) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=729938285969318871041) res (by decide) (by decide) (by decide +kernel) cls
  · have root := seed 19988838858438475777 prime19988838858438475777 (by decide) (by decide)
      ((seed_div (q:=19988838858438475777) (r:=21) (by decide +kernel)).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 73009 (by norm_num) (by decide) (by decide) 19988838858438475777 root (by decide)
    exact square 7 (by decide) (by decide) (by decide) 73009 child (by decide)
  · exact bad_factor (q:=167772161) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=2483027969) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=314999075504129) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=2002828612599809) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=7019508791246849) res (by decide) (by decide) (by decide +kernel) cls
  · exact bad_factor (q:=77651902757601281) res (by decide) (by decide) (by decide +kernel) cls

private theorem promote {e d:ℕ} (hd:d∣e) (h:e%(d*2)≠d) : d*2∣e := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.mul_mod_mul_left] at h
  apply Nat.mul_dvd_mul_left
  apply Nat.dvd_of_mod_eq_zero
  by_contra! bad
  have one : t%2=1 := by omega
  exact h (by rw [one,mul_one])

theorem high_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (high : 1024∣n.factorization 5) :
    4194304∣n.factorization 5 ∧
      (n.factorization 5%8388608=4194304 ∨ 536870912∣n.factorization 5) := by
  let e:=n.factorization 5
  obtain ⟨hp,_,E⟩ := setup hn hs
  change 1024∣e at high
  have even : Even e := Nat.even_iff.mpr (by omega)
  have xs:=excluded_balance hp E even
  have s10 : e%2048≠1024 := xs 10 (by decide)
  have d11 : 2048∣e := promote high s10
  have s11 : e%4096≠2048 := xs 11 (by decide)
  have d12 : 4096∣e := promote d11 s11
  have s12 : e%8192≠4096 := xs 12 (by decide)
  have d13 : 8192∣e := promote d12 s12
  have s13 : e%16384≠8192 := xs 13 (by decide)
  have d14 : 16384∣e := promote d13 s13
  have s14 : e%32768≠16384 := xs 14 (by decide)
  have d15 : 32768∣e := promote d14 s14
  have s15 : e%65536≠32768 := xs 15 (by decide)
  have d16 : 65536∣e := promote d15 s15
  have s16 : e%131072≠65536 := xs 16 (by decide)
  have d17 : 131072∣e := promote d16 s16
  have s17 : e%262144≠131072 := xs 17 (by decide)
  have d18 : 262144∣e := promote d17 s17
  have s18 : e%524288≠262144 := xs 18 (by decide)
  have d19 : 524288∣e := promote d18 s18
  have s19 : e%1048576≠524288 := xs 19 (by decide)
  have d20 : 1048576∣e := promote d19 s19
  have s20 : e%2097152≠1048576 := xs 20 (by decide)
  have d21 : 2097152∣e := promote d20 s20
  have s21 : e%4194304≠2097152 := xs 21 (by decide)
  have d22 : 4194304∣e := promote d21 s21
  refine ⟨d22,?_⟩
  by_cases h:e%8388608=4194304
  · exact Or.inl h
  right
  have d23 : 8388608∣e := promote d22 h
  have s23 : e%16777216≠8388608 := xs 23 (by decide)
  have d24 : 16777216∣e := promote d23 s23
  have s24 : e%33554432≠16777216 := xs 24 (by decide)
  have d25 : 33554432∣e := promote d24 s24
  have s25 : e%67108864≠33554432 := xs 25 (by decide)
  have d26 : 67108864∣e := promote d25 s25
  have s26 : e%134217728≠67108864 := xs 26 (by decide)
  have d27 : 134217728∣e := promote d26 s26
  have s27 : e%268435456≠134217728 := xs 27 (by decide)
  have d28 : 268435456∣e := promote d27 s27
  have s28 : e%536870912≠268435456 := xs 28 (by decide)
  have d29 : 536870912∣e := promote d28 s28
  exact d29

end FiveFermatValuation
#print axioms FiveFermatValuation.excluded_balance
#print axioms FiveFermatValuation.high_exponent
