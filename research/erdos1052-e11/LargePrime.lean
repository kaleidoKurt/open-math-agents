import DivisorFamilies


/-! The nine-prime cancellation below reproduces the verified bridge from PR 41536,
which credits studer for the underlying six-prime balance in PR 35627. -/
namespace OMA.ElevenInitial
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  have hd := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) h8
  norm_num [Nat.add_comm 1] at hd
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

theorem nine_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ R : Finset ℕ, R ⊆ n.primeFactors ∧
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ)) ∧
      (∀ p∈R, ¬257 ∣ p+1) ∧
      ((2^(padicValNat 2 n)+1)*2^18*∏ p ∈ R,(p+1) = 2^(padicValNat 2 n+1)*(3^6*257)*∏ p ∈ R,p) ∧
      (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]
  exact ⟨R,fun _ hp => mem_of_mem_erase (mem_filter.mp (sdiff_subset hp)).1,hR,(fun p hp => consumed p (sdiff_subset hp)),E,
    saturated_three_budget (fun q hq => ⟨(hR q hq).1,
      fun eq => (hR q hq).2.2 (mem_insert.mpr (Or.inl eq))⟩) E⟩


end OMA.ElevenInitial

/- A lower bound for the largest residual seed in the exponent-eleven balance. The graph and cancellation use @studer and @npnelson. Mersenne witnesses extend the table of MatriX-. -/

namespace Core243Event

def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega


end Core243Event

namespace Core243Large

def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]

end Core243Large

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace OMA.ElevenSeedCutoff

def Balance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p

def Regular (R : Finset ℕ) : Prop :=
  ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 257

def Parent (R : Finset ℕ) (q p : ℕ) : Prop := p ∈ R ∧ q ∣ p+1

private theorem denom_factors : ∀ q : ℕ, q.Prime → q ∣ 3^6*257 → q ∈ ({3,257}:Finset ℕ) := by
  intro q hp hd
  rcases hp.dvd_mul.mp hd with hh|hh
  · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hh)
    simp [eq]
  · have eq := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp hh
    simp [eq]

theorem source_alternative {a q : ℕ} {R : Finset ℕ} (hR : Regular R)
    (E : Balance a R) (hq : q ∈ R) :
    (q ∣ 2^a+1 ∧ ∀ p, ¬Parent R q p) ∨
      (¬q ∣ 2^a+1 ∧ ∃! p, Parent R q p) := by
  obtain ⟨hp,h2,h3,h257⟩ := hR q hq
  have ordinary (p : ℕ) (h : p∈R) := And.intro (hR p h).1 (hR p h).2.1
  obtain ⟨_,_,uniq,spent,_,_,_,_⟩ := facts ordinary denom_factors E
  have outside : q ∉ ({3,257}:Finset ℕ) := by simp [h3,h257]
  by_cases hit : q ∣ 2^a+1
  · exact Or.inl ⟨hit, fun p ⟨h,hd⟩ => spent q hp h2 outside hit p h hd⟩
  right
  refine ⟨hit,?_⟩
  have dr := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left (2^(a+1)*(3^6*257))
  rw [← E] at dr
  rcases hp.dvd_mul.mp dr with h|h
  · rcases hp.dvd_mul.mp h with bad|bad
    · exact False.elim (hit bad)
    · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow bad)))
  · obtain ⟨p,hm,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact ⟨p,⟨hm,hd⟩,fun y hy => uniq q hp h2 outside y hy.1 p hm hy.2 hd⟩



end OMA.ElevenSeedCutoff

namespace OMA.ElevenHugeSeed
open Finset OMA.ElevenSeedCutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def smallM : Finset ℕ := {31,127,8191,131071,524287,2147483647,2305843009213693951}
private def exps := [2,3,5,7,13,17,19,31,61]
private def ds : List ℕ := Core243Large.mDivisors ++
  [3,7,3,31,3,193707721,3,7,3,228479,3,439,3,7,3,127,3,2687]
private def allowed (k : ℕ) : Bool := decide (k<2) || exps.contains k ||
  Core243Event.divisorReject (2^k-1) (ds[k]?.getD 0)
private theorem check : (List.range 80).all allowed = true := by decide +kernel

private theorem mersenne_mem {p k : ℕ} (pr : p.Prime) (h3 : p≠3) (h7 : p≠7)
    (form : p+1=2^k) (bound : p≤2^79) : p∈smallM := by
  have hk : k<80 := by
    by_contra! hh
    have pow : 2^80 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hh
    omega
  have ok := (List.all_eq_true.mp check) k (List.mem_range.mpr hk)
  simp only [allowed,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at ok
  rcases ok with lt|mem|reject
  · have h2 := pr.two_le
    interval_cases k <;> norm_num at form <;> omega
  · simp only [exps,List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num at form <;> simp only [smallM,mem_insert,mem_singleton] <;> omega
  · have eq : 2^k-1=p := by omega
    rw [eq] at reject
    exact False.elim (Core243Event.divisorReject_sound reject pr)

private theorem divisor_product {a : ℕ} {R : Finset ℕ} (ha : 0<a)
    (prime : ∀p∈R,p.Prime) (bal : Balance a R) :
    2^a+1 ∣ (3^6*257)*∏p∈R.filter (fun p => p∣2^a+1),p := by
  classical
  let M := 2^a+1
  let U := R.filter (fun p => ¬p∣M)
  let S := R.filter (fun p => p∣M)
  have hb : M∣2^(a+1)*(3^6*257)*∏p∈R,p := by
    rw [←bal]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have even : 2∣2^a := dvd_pow_self 2 (by omega)
  have h2 : M.Coprime 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr (by dsimp [M]; omega)).symm
  have co : M.Coprime (2^(a+1)*(∏p∈U,p)) := h2.pow_right _ |>.mul_right
    (Nat.coprime_prod_right_iff.mpr (fun p hp =>
      ((prime p (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm))
  have split : (∏p∈S,p)*(∏p∈U,p) = ∏p∈R,p := prod_filter_mul_prod_filter_not R _ _
  apply co.dvd_of_dvd_mul_left
  rw [←split] at hb
  convert hb using 1
  dsimp [S,M]
  ring

theorem huge_seed {a : ℕ} {R : Finset ℕ} (ha : 1048≤a) (reg : Regular R)
    (no7 : 7∉R) (no257 : ∀p∈R, ¬257∣p+1) (bal : Balance a R)
    (budget : ∑p∈R,(p+1).factorization 3 ≤6) :
    ∃q∈R, q∣2^a+1 ∧ 2^79<q := by
  classical
  by_contra! none
  let S := R.filter (fun q => q∣2^a+1)
  have small {p : ℕ} (hp : p∈R) : p≤2^79 := by
    let top := R.max' ⟨p,hp⟩
    have ht : top∈R := max'_mem _ _
    have ple : p≤top := le_max' _ _ hp
    obtain ⟨hit,_⟩|⟨_,q,hq,_⟩ := source_alternative reg bal ht
    · exact ple.trans (none top ht hit)
    · obtain ⟨rprime,r2,_,_⟩ := reg _ ht
      obtain ⟨qprime,q2,_,_⟩ := reg _ hq.1
      have twice := two_mul_le rprime r2 qprime q2 hq.2
      have qle : q≤top := le_max' _ _ hq.1
      have := rprime.two_le
      omega
  have ordinary (p : ℕ) (hp : p∈R) := And.intro (reg p hp).1 (reg p hp).2.1
  have denom (c : ℕ) (hc : c.Prime) (d : c∣3^6*257) : c∈({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp d with d|d
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow d)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp d]
  obtain ⟨child,_,unique,spent,_,_,_,_⟩ := facts ordinary denom bal
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := R.filter (fun p => g p=1)
  let P := R.filter (fun p => 3∣p+1)
  have gp {p : ℕ} (hp : p∈R\L) :
      (g p).Prime ∧ g p≠2 ∧ g p∉({3,257}:Finset ℕ) := by
    obtain ⟨hr,hl⟩ := mem_sdiff.mp hp
    have gn : g p≠1 := fun eq => hl (mem_filter.mpr ⟨hr,eq⟩)
    obtain ⟨pr,h2,h3⟩ := (hg p).2.2.1 gn
    have h257 : g p≠257 := fun eq => no257 p hr (eq ▸ (hg p).1)
    exact ⟨pr,h2,by simpa using And.intro (by simpa using h3 : g p≠3) h257⟩
  have inj : (R\L).card≤(R\S).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      have hr := (mem_sdiff.mp hp).1
      obtain ⟨pr,h2,exc⟩ := gp hp
      refine mem_sdiff.mpr ⟨child _ pr h2 exc p hr (hg p).1,?_⟩
      intro hs
      exact spent _ pr h2 exc (mem_filter.mp hs).2 p hr (hg p).1
    · intro p hp q hq eq
      obtain ⟨pr,h2,exc⟩ := gp hp
      exact unique _ pr h2 exc p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1
        (hg p).1 (eq ▸ (hg q).1)
  have seed_le : S.card≤L.card := by
    have hL := card_sdiff_add_card_eq_card (show L⊆R from filter_subset _ _)
    have hS := card_sdiff_add_card_eq_card (show S⊆R from filter_subset _ _)
    omega
  have leaves : L⊆P∪smallM := by
    intro p hp
    obtain ⟨hr,hg1⟩ := mem_filter.mp hp
    by_cases h3d : 3∣p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h3d⟩)
    · obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=p+1) (fun c pr h2 d => by
        have eq : c=3 := by simpa using (hg p).2.1 hg1 c pr h2 d
        exact h3d (eq ▸ d))
      obtain ⟨pr,_,h3,_⟩ := reg p hr
      exact mem_union_right _ (mersenne_mem pr h3 (fun eq => no7 (eq ▸ hr)) hk (small hr))
  have pos_budget : P.card≤6 := calc
    P.card = ∑_∈P,(1:ℕ) := by simp
    _ ≤ ∑p∈P,(p+1).factorization 3 := sum_le_sum (fun p hp =>
      (Nat.prime_three.dvd_iff_one_le_factorization (by omega : p+1≠0)).mp (mem_filter.mp hp).2)
    _ ≤ ∑p∈R,(p+1).factorization 3 := sum_le_sum_of_subset_of_nonneg
      (show P⊆R from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ 6 := budget
  have hcnt : S.card≤13 := by
    have h1 := card_le_card leaves
    have h2 := card_union_le P smallM
    have h3 : smallM.card=7 := by decide
    omega
  have prodSmall : (∏p∈S,p)≤(2^79)^13 :=
    (prod_le_pow_card S (fun p => p) (2^79) (fun _ hp => small (mem_filter.mp hp).1)).trans
      (Nat.pow_le_pow_right (by decide) hcnt)
  have div := divisor_product (by omega : 0<a) (fun p hp => (reg p hp).1) bal
  have nonzero : 0<(3^6*257)*(∏p∈S,p) := Nat.mul_pos (by decide)
    (Finset.prod_pos (fun p hp => (reg p (mem_filter.mp hp).1).1.pos))
  have upper := (Nat.le_of_dvd nonzero div).trans (Nat.mul_le_mul_left (3^6*257) prodSmall)
  have lower : 2^1048≤(2:ℕ)^a := Nat.pow_le_pow_right (by decide) ha
  have strict : (3^6*257)*(2^79)^13 < (2:ℕ)^1048 := by decide +kernel
  exact (Nat.not_lt_of_ge (lower.trans (Nat.le_succ _ |>.trans upper))) strict



#print axioms huge_seed

end OMA.ElevenHugeSeed


namespace OMA.ElevenHugeSeed
open Finset OMA.ElevenSeedCutoff

theorem exponent_eleven_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (h8 : padicValNat 2 n%16=8)
    (start : 262≤padicValNat 2 n) (sieve : Sieve (padicValNat 2 n)) :
    ∃q∈n.primeFactors, q∣2^(padicValNat 2 n)+1 ∧ 2^79<q := by
  obtain ⟨R,sub,regular,used,bal,budget⟩ := OMA.ElevenInitial.nine_saturated hn unique he h8
  have reg : Regular R := by
    intro p hp
    obtain ⟨prime,h2,ex⟩ := regular p hp
    refine ⟨prime,h2,?_,?_⟩ <;> rintro rfl <;> exact ex (by decide)
  have no7 : 7∉R := fun mem => (regular 7 mem).2.2 (by decide)
  have large := (OMA.ElevenSeedWindow.lower_bound hn unique he h8 start sieve).1
  obtain ⟨q,hq,hit,big⟩ := huge_seed large reg no7 used bal budget
  exact ⟨q,sub hq,hit,big⟩

#print axioms huge_seed
#print axioms exponent_eleven_seed
end OMA.ElevenHugeSeed


namespace OMA.ElevenExclude131
open Finset OMA.ElevenSeedPrimes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem seed_prime : (1211489:ℕ).Prime := by
  apply OMA.ElevenPratt.certify 1211489 3 21 [2,2,2,2,2,17,17,131]
    (by decide) (by decide +kernel) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact prime_131 | decide +kernel
  · decide +kernel

theorem exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (h8 : padicValNat 2 n%16=8) : ¬131∣(padicValNat 2 n)/8 := by
  intro dvd
  obtain ⟨R,_,pr,_,bal,_⟩ := OMA.ElevenInitial.nine_saturated hn unique he h8
  have ordinary (p : ℕ) (hp : p∈R) := And.intro (pr p hp).1 (pr p hp).2.1
  have denom (c : ℕ) (hc : c.Prime) (d : c∣3^6*257) : c∈({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp d with d|d
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow d)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp d]
  obtain ⟨child,seed,_,_,_,_,_,_⟩ := facts ordinary denom bal
  have residue : padicValNat 2 n%(2*1048)=1048 := by omega
  have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul residue
  have hit := seed 1211489 seed_prime (by decide) (by decide)
    ((show 1211489∣2^1048+1 by decide +kernel).trans divides)
  have forced := child 7 (by decide) (by decide) (by decide) 1211489 hit (by decide)
  exact (pr 7 forced).2.2 (by decide)

theorem new_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (h8 : padicValNat 2 n%16=8)
    (start : 262≤padicValNat 2 n) (sieve : OMA.ElevenSeedCutoff.Sieve (padicValNat 2 n)) :
    1096≤padicValNat 2 n ∧ ∀d, d∣(padicValNat 2 n)/8 → d≠1 → 137≤d := by
  let a := padicValNat 2 n
  have oddBlock := OMA.ElevenSeedWindow.exponent_divisors hn unique he h8
  have h131 := exclude hn unique he h8
  have cutoff (d : ℕ) (hd : d∣a/8) (ne : d≠1) : 137≤d := by
    obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd ne
    have sub := pd.trans hd
    have low := OMA.ElevenSeedWindow.divisor_cutoff h8 start sieve oddBlock sub prime.ne_one
    have dpos := Nat.pos_of_dvd_of_pos hd (show 0<a/8 by dsimp [a]; omega)
    have le := Nat.le_of_dvd dpos pd
    have hne : p≠131 := fun e => h131 (e ▸ sub)
    by_contra! lt
    have table : (List.range 137).all (fun t => decide ((131≤t ∧ t.Prime) → t=131)) = true := by decide +kernel
    have eq := of_decide_eq_true (List.all_eq_true.mp table p (List.mem_range.mpr (by omega)))
    exact hne (eq ⟨low,prime⟩)
  have bound := cutoff (a/8) (dvd_refl _) (by dsimp [a]; omega)
  exact ⟨by dsimp [a] at bound; omega,cutoff⟩

#print axioms exclude
#print axioms new_floor
end OMA.ElevenExclude131
