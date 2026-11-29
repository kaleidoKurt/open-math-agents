import ThresholdTwentyFiveClassification
import OMAReductions.R_Erdos1052_erdos_1052_R13

/-! # Three lower bounds for a unitary perfect number coprime to three

If three does not divide a unitary perfect number, at least 402 factors
of two divide it, counted with multiplicity. Equivalently, every unitary
perfect number with binary exponent below 402 is divisible by three.

The number also has at least 238 distinct odd prime factors and is
strictly greater than 10^770. The count is even. Its odd primary
components are distinct and equal one modulo six, so their product
is at least 6^r times r!, where r counts the odd primes.

Frey, Über unitär perfekte Zahlen (Elemente der Mathematik 33, 1978,
pp. 95–96), gave lower bounds of 144 for the exponent and the odd prime count
and a size bound of 10^440. Here the exact unitary Euler
product also accounts for the twos and fives supplied by each odd
component. The proof splits at v_5(n)=4 and bounds all larger primes
by a single inequality. Each block of 128 smaller bases is checked
with natural arithmetic and upward rounding in the kernel.

The binary balance and rational Euler formula come from @Cameron-Lyons's
registered reduction R13, commit 8f137ac4ae8864598d3affa9ae2382d8a66d7c91.
The earlier finite classification through exponent 13
is included in the public threshold-25 proof by @kaleidoKurt.
The new bound and arithmetic certificate are by @kaleidoKurt with Codex.
Frey's article: https://www.e-periodica.ch/download/edm-001:1978:33/ocr-fulltext
-/

/- A rational majorant for the unitary Euler factors when three is absent.
Control each odd prime by the number of factors of two and five supplied
by its successor. The numerical certificate rounds each upper bound upward. -/
namespace ThreeFreeEnvelope
open Finset

def W : ℕ := 5638
def U : ℕ := 10000000000
def b : ℚ := (W+1:ℕ)/ (W:ℚ)
def t : ℚ := 101/100
def gain (x : ℕ) : ℚ := 1+1/(x:ℚ)

theorem b_one : 1 ≤ b := by norm_num [b,W]
theorem t_one : 1 ≤ t := by norm_num [t]
private theorem upos : (0:ℚ)<U:=by decide
theorem gain_pos (x : ℕ) : 0≤gain x:=by unfold gain;positivity
theorem gain_anti {x y : ℕ} (xp : 0<x) (xy : x≤y) : gain y≤gain x := by
  unfold gain
  apply add_le_add_right
  exact one_div_le_one_div_of_le (by exact_mod_cast xp) (by exact_mod_cast xy)

def ceilBy (v d : ℕ) := v/d+1
theorem ceil_spec (v d : ℕ) (dp : 0<d) : v≤ceilBy v d*d := by
  have m:=Nat.mod_lt v dp
  have bal:=Nat.mod_add_div v d
  dsimp [ceilBy]
  rw [Nat.add_mul,one_mul,Nat.mul_comm (v/d)]
  omega

def ticket (x j k : ℕ) :=
  ceilBy (U*(x+1)*W^j*100^k) (x*(W+1)^j*101^k)

theorem ticket_bound {x : ℕ} (px : 0<x) (j k : ℕ) :
    gain x≤ b^j*t^k*((ticket x j k:ℕ):ℚ)/U := by
  have h:=ceil_spec (U*(x+1)*W^j*100^k) (x*(W+1)^j*101^k) (by positivity)
  change _ ≤ ticket x j k * _ at h
  have q : (U:ℚ)*(x+1)*(W:ℚ)^j*100^k ≤ (ticket x j k:ℚ)*x*((W:ℚ)+1)^j*101^k := by
    have raw : ((U*(x+1)*W^j*100^k:ℕ):ℚ)≤((ticket x j k*(x*(W+1)^j*101^k):ℕ):ℚ) := by exact_mod_cast h
    push_cast at raw
    linarith only [raw]
  have xp : (0:ℚ)<x:=by exact_mod_cast px
  have wp : (0:ℚ)<W:=by decide
  unfold gain b t
  push_cast
  rw [div_pow,div_pow]
  apply (le_div_iff₀ upos).mpr
  field_simp [ne_of_gt xp,ne_of_gt wp]
  linarith only [q]

def flag (high : Bool) (p : ℕ) : ℕ := if high=false ∧ p%5=4 then 1 else 0
def minRepeat (high : Bool) (p : ℕ) := p^(if high=true ∧ p=5 then 4 else 2)

def height : ℕ→ℕ→ℕ
  | 0,n=>n.factorization 2
  | f+1,n=>if n=0 then 0 else if 2∣n then height f (n/2)+1 else 0

theorem height_eq (f n : ℕ) : height f n=n.factorization 2 := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    rw [height]
    split
    next z => simp [z]
    next nz =>
      split
      next d =>
        have back:=Nat.div_mul_cancel d
        have np : n/2≠0:=fun h=>nz (by simpa [h] using back.symm)
        rw [ih,←back,Nat.factorization_mul np (by decide),Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two,back]
      next d => exact (Nat.factorization_eq_zero_of_not_dvd d).symm

def admissible (p : ℕ) : Bool := decide (5≤p ∧ p.Prime)
def weight (high : Bool) (p : ℕ) : ℕ :=
  if p<W ∧ admissible p then
    max U (max (ticket (minRepeat high p) 1 0)
      (if p%3=1 then ticket p (height 16 (p+1)) (flag high p) else 0))
  else U
def score (high : Bool) (p : ℕ) : ℚ := (weight high p:ℚ)/U

theorem score_one (high : Bool) (p : ℕ) : 1 ≤ score high p:=by
  apply (le_div_iff₀ upos).mpr
  rw [one_mul]
  exact_mod_cast (show U≤weight high p by unfold weight;split <;> simp)

def tally (high : Bool) : ℕ→ℕ
  | 0=>U
  | k+1=>ceilBy (tally high k*weight high k) U

theorem tally_bound (high : Bool) (k : ℕ) :
    (∏p∈range k,score high p)≤(tally high k:ℚ)/U := by
  induction k with
  | zero => simp [tally,upos.ne']
  | succ k ih =>
    rw [prod_range_succ,tally]
    have h:=ceil_spec (tally high k*weight high k) U (by decide)
    calc (∏p∈range k,score high p)*score high k
        ≤ ((tally high k:ℚ)/U)*score high k := mul_le_mul_of_nonneg_right ih (by linarith [score_one high k])
      _ ≤ _ := by
        unfold score
        apply (le_div_iff₀ upos).mpr
        rw [mul_assoc,div_mul_cancel₀ _ upos.ne',div_mul_eq_mul_div]
        apply (div_le_iff₀ upos).mpr
        exact_mod_cast h

end ThreeFreeEnvelope

/- Apply the rational bounds to each full component. Each eligible simple
prime contributes a five that must divide the original number. -/
namespace ThreeFreeBalance
open Finset ThreeFreeEnvelope
open OMA.R_Erdos1052_erdos_1052_R13 (rational_unitary_euler two_adic_balance)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def cost (n p : ℕ) := (1+p^(n.factorization p)).factorization 2
def fiveCost (high : Bool) (n p : ℕ) := if n.factorization p=1 then flag high p else 0

private theorem charged {x p j k : ℕ} (high : Bool) (xp : 0<x)
    (le : ticket x j k ≤ weight high p) : gain x ≤ b^j*t^k*score high p := by
  have h:=ticket_bound xp j k
  rw [mul_div_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast le)
    (by decide : (0:ℚ)≤U)) (mul_nonneg (pow_nonneg (zero_le_one.trans b_one) _)
      (pow_nonneg (zero_le_one.trans t_one) _)))

theorem simple_mod {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n)
    (m : p∈n.primeFactors) (one : n.factorization p=1) : p%3=1 := by
  have dv:=Nat.dvd_of_mem_primeFactors m
  have nz : p%3≠0:=fun h=>away ((Nat.dvd_of_mod_eq_zero h).trans dv)
  by_contra no
  have d : 3∣1+p:=by omega
  have tail:=(Finset.dvd_prod_of_mem (fun r:ℕ=>1+r^n.factorization r) m).trans (dvd_of_eq (prod_eq_two_mul hn))
  rw [one,pow_one] at tail
  exact away ((Nat.prime_three.dvd_mul.mp (d.trans tail)).resolve_left (by decide))

theorem factor_bound {n p : ℕ} (high : Bool) (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n)
    (m : p∈n.primeFactors.erase 2) (five : high=true → 4≤n.factorization 5) :
    gain (p^n.factorization p) ≤ b^(cost n p)*t^(fiveCost high n p)*score high p := by
  obtain ⟨p2,mem⟩:=Finset.mem_erase.mp m
  have pp:=Nat.prime_of_mem_primeFactors mem
  have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have odd:=pp.odd_of_ne_two p2
  have p3 : p≠3:=by rintro rfl;exact away (Nat.dvd_of_mem_primeFactors mem)
  have lp : 5≤p:=by have:=pp.two_le;have:=Nat.odd_iff.mp odd;omega
  have step : 1≤cost n p:=Nat.prime_two.factorization_pos_of_dvd (Nat.ne_of_gt (by positivity))
    (even_iff_two_dvd.mp (by simpa only [Nat.add_comm 1] using (show Odd (p^n.factorization p) from odd.pow).add_one))
  have pad : b≤b^(cost n p):=by simpa using (pow_le_pow_right₀ b_one step)
  by_cases small : p<W
  · have gate : p<W ∧ admissible p=true:=⟨small,by simp [admissible,lp,pp]⟩
    by_cases simple : n.factorization p=1
    · have residue:=simple_mod hn away mem simple
      have cap : ticket p (height 16 (p+1)) (flag high p) ≤ weight high p := by
        rw [weight,if_pos gate,if_pos residue]
        exact (le_max_right ..).trans (le_max_right ..)
      simpa only [simple,pow_one,cost,fiveCost,if_pos,height_eq,Nat.add_comm 1] using charged high pp.pos cap
    · have cap : ticket (minRepeat high p) 1 0 ≤ weight high p := by
        rw [weight,if_pos gate]
        exact (le_max_left ..).trans (le_max_right ..)
      have ex : (if high=true ∧ p=5 then 4 else 2)≤n.factorization p:=by
        split
        next pair => exact pair.2 ▸ five pair.1
        next => omega
      have zpos : 0 < minRepeat high p:=pow_pos pp.pos _
      have zle : minRepeat high p≤p^n.factorization p:=Nat.pow_le_pow_right pp.pos ex
      have pr:=charged high zpos cap
      simp only [pow_one,pow_zero,mul_one] at pr
      simp only [fiveCost,if_neg simple,pow_zero,mul_one]
      exact (gain_anti zpos zle).trans (pr.trans
        (mul_le_mul_of_nonneg_right pad (zero_le_one.trans (score_one high p))))
  · have base : W≤p^(n.factorization p):= (by omega : W≤p).trans
      (by simpa only [pow_one] using (Nat.pow_le_pow_right pp.pos (show 1≤n.factorization p by omega)))
    have old:=gain_anti (by decide : 0<W) base
    have identity : gain W=b:=by norm_num [gain,W,b]
    rw [identity] at old
    have paid:=le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans b_one) (cost n p))
      (show 1≤t^(fiveCost high n p) from one_le_pow₀ t_one)
    exact (old.trans (pad.trans paid)).trans (le_mul_of_one_le_right
      (mul_nonneg (pow_nonneg (zero_le_one.trans b_one) _) (pow_nonneg (zero_le_one.trans t_one) _))
      (score_one high p))

theorem five_count {n : ℕ} (high : Bool) (hn : Erdos1052.IsUnitaryPerfect n) :
    (∑p∈n.primeFactors.erase 2,fiveCost high n p)≤n.factorization 5 := by
  have each (p : ℕ) (_ : p∈n.primeFactors.erase 2) : 5^fiveCost high n p ∣ 1+p^n.factorization p := by
    by_cases e : n.factorization p=1
    · rw [fiveCost,if_pos e,e,pow_one]
      by_cases h : high=false ∧ p%5=4
      · rw [flag,if_pos h,pow_one];omega
      · simp [flag,h]
    · simp [fiveCost,e]
  have all:=Finset.prod_dvd_prod_of_dvd _ _ each
  rw [Finset.prod_pow_eq_pow_sum] at all
  have total:=(Finset.prod_dvd_prod_of_subset _ _ (fun p:ℕ=>1+p^n.factorization p)
    (Finset.erase_subset 2 n.primeFactors)).trans (dvd_of_eq (prod_eq_two_mul hn))
  have fdv:=(show Nat.Coprime 5 2 by decide).pow_left (∑p∈n.primeFactors.erase 2,fiveCost high n p)
  exact ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp
    (fdv.dvd_of_dvd_mul_left (all.trans total))

theorem all_scores (high : Bool) (S : Finset ℕ) : (∏p∈S,score high p)≤(tally high W:ℚ)/U := by
  let small:=S.filter (fun p=>p<W)
  have eq : (∏p∈small,score high p)=∏p∈S,score high p:=by
    apply Finset.prod_subset (Finset.filter_subset ..)
    intro p m out
    have big : ¬p<W:=fun h=>out (Finset.mem_filter.mpr ⟨m,h⟩)
    simp [score,weight,big,show (U:ℚ)≠0 by decide]
  rw [←eq]
  have sub : small⊆range W:=fun p m=>mem_range.mpr (mem_filter.mp m).2
  exact (Finset.prod_le_prod_of_subset_of_one_le sub
    (fun p _=>zero_le_one.trans (score_one high p)) (fun p _ _=>score_one high p)).trans (tally_bound high W)

end ThreeFreeBalance

/- Each block verifies a bounded number of sieve entries. Composite
inputs may be admitted by the sieve; this only raises the product. -/
namespace ThreeFreeBlocks
open ThreeFreeEnvelope
def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
def screened (p : ℕ) := decide (5≤p) && divisors.all (fun q=>decide (q=p ∨ p%q≠0))
theorem screen_of_prime {p : ℕ} (lp : 5≤p) (pp : p.Prime) : screened p=true := by
  simp only [screened,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨lp,fun q mem=>?_⟩
  by_contra! bad
  have dv:=(Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero bad.2)
  have ne:= (by decide +kernel : ∀x∈divisors,x≠1) q mem
  exact dv.elim ne bad.1

def upper (high : Bool) (p : ℕ) : ℕ :=
  if p<W ∧ screened p then
    max U (max (ticket (minRepeat high p) 1 0)
      (if p%3=1 then ticket p (height 16 (p+1)) (flag high p) else 0))
  else U

theorem weight_le (high : Bool) (p : ℕ) : weight high p ≤ upper high p := by
  by_cases actual : p<W ∧ admissible p=true
  · obtain ⟨lp,pp⟩:=of_decide_eq_true actual.2
    have kept : p<W ∧ screened p=true:=⟨actual.1,screen_of_prime lp pp⟩
    simp only [weight,upper,if_pos actual,if_pos kept,le_refl]
  · rw [weight,if_neg actual,upper]
    split <;> simp

def block (high : Bool) : ℕ→ℕ→ℕ→ℕ
  | 0,_,v=>v
  | d+1,i,v=> block high d (i+1) (ceilBy (v*upper high i) U)

theorem block_bound (high : Bool) (d i v : ℕ) (h : tally high i ≤ v) :
    tally high (i+d) ≤ block high d i v := by
  induction d generalizing i v with
  | zero => simpa only [Nat.add_zero,block] using h
  | succ d ih =>
    rw [show i+(d+1)=(i+1)+d by omega,block]
    apply ih
    dsimp only [tally,ceilBy]
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (weight_le high i))) 1

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
end ThreeFreeBlocks

/- Integer checkpoints for the Euler product. Each block checks 128 consecutive bases. -/
namespace ThreeFreeChunkTotals
open ThreeFreeEnvelope ThreeFreeBlocks
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000

private theorem false128 : tally false 128≤15741338021 :=
  (block_bound false 128 0 10000000000 (by decide +kernel)).trans_eq (by decide +kernel)

private theorem false256 : tally false 256≤16387840059 :=
  (block_bound false 128 128 15741338021 false128).trans_eq (by decide +kernel)

private theorem false384 : tally false 384≤16810123939 :=
  (block_bound false 128 256 16387840059 false256).trans_eq (by decide +kernel)

private theorem false512 : tally false 512≤17006915229 :=
  (block_bound false 128 384 16810123939 false384).trans_eq (by decide +kernel)

private theorem false640 : tally false 640≤17219021015 :=
  (block_bound false 128 512 17006915229 false512).trans_eq (by decide +kernel)

private theorem false768 : tally false 768≤17369915302 :=
  (block_bound false 128 640 17219021015 false640).trans_eq (by decide +kernel)

private theorem false896 : tally false 896≤17460626023 :=
  (block_bound false 128 768 17369915302 false768).trans_eq (by decide +kernel)

private theorem false1024 : tally false 1024≤17528621396 :=
  (block_bound false 128 896 17460626023 false896).trans_eq (by decide +kernel)

private theorem false1152 : tally false 1152≤17595089622 :=
  (block_bound false 128 1024 17528621396 false1024).trans_eq (by decide +kernel)

private theorem false1280 : tally false 1280≤17651898447 :=
  (block_bound false 128 1152 17595089622 false1152).trans_eq (by decide +kernel)

private theorem false1408 : tally false 1408≤17694629130 :=
  (block_bound false 128 1280 17651898447 false1280).trans_eq (by decide +kernel)

private theorem false1536 : tally false 1536≤17717417972 :=
  (block_bound false 128 1408 17694629130 false1408).trans_eq (by decide +kernel)

private theorem false1664 : tally false 1664≤17747377156 :=
  (block_bound false 128 1536 17717417972 false1536).trans_eq (by decide +kernel)

private theorem false1792 : tally false 1792≤17783972237 :=
  (block_bound false 128 1664 17747377156 false1664).trans_eq (by decide +kernel)

private theorem false1920 : tally false 1920≤17806905584 :=
  (block_bound false 128 1792 17783972237 false1792).trans_eq (by decide +kernel)

private theorem false2048 : tally false 2048≤17829593889 :=
  (block_bound false 128 1920 17806905584 false1920).trans_eq (by decide +kernel)

private theorem false2176 : tally false 2176≤17854946059 :=
  (block_bound false 128 2048 17829593889 false2048).trans_eq (by decide +kernel)

private theorem false2304 : tally false 2304≤17872470059 :=
  (block_bound false 128 2176 17854946059 false2176).trans_eq (by decide +kernel)

private theorem false2432 : tally false 2432≤17883755443 :=
  (block_bound false 128 2304 17872470059 false2304).trans_eq (by decide +kernel)

private theorem false2560 : tally false 2560≤17900633168 :=
  (block_bound false 128 2432 17883755443 false2432).trans_eq (by decide +kernel)

private theorem false2688 : tally false 2688≤17911860388 :=
  (block_bound false 128 2560 17900633168 false2560).trans_eq (by decide +kernel)

private theorem false2816 : tally false 2816≤17919014392 :=
  (block_bound false 128 2688 17911860388 false2688).trans_eq (by decide +kernel)

private theorem false2944 : tally false 2944≤17928219722 :=
  (block_bound false 128 2816 17919014392 false2816).trans_eq (by decide +kernel)

private theorem false3072 : tally false 3072≤17939306414 :=
  (block_bound false 128 2944 17928219722 false2944).trans_eq (by decide +kernel)

private theorem false3200 : tally false 3200≤17944329742 :=
  (block_bound false 128 3072 17939306414 false3072).trans_eq (by decide +kernel)

private theorem false3328 : tally false 3328≤17953545598 :=
  (block_bound false 128 3200 17944329742 false3200).trans_eq (by decide +kernel)

private theorem false3456 : tally false 3456≤17959886351 :=
  (block_bound false 128 3328 17953545598 false3328).trans_eq (by decide +kernel)

private theorem false3584 : tally false 3584≤17965703355 :=
  (block_bound false 128 3456 17959886351 false3456).trans_eq (by decide +kernel)

private theorem false3712 : tally false 3712≤17972620151 :=
  (block_bound false 128 3584 17965703355 false3584).trans_eq (by decide +kernel)

private theorem false3840 : tally false 3840≤17975797215 :=
  (block_bound false 128 3712 17972620151 false3712).trans_eq (by decide +kernel)

private theorem false3968 : tally false 3968≤17978722211 :=
  (block_bound false 128 3840 17975797215 false3840).trans_eq (by decide +kernel)

private theorem false4096 : tally false 4096≤17982450686 :=
  (block_bound false 128 3968 17978722211 false3968).trans_eq (by decide +kernel)

private theorem false4224 : tally false 4224≤17985797522 :=
  (block_bound false 128 4096 17982450686 false4096).trans_eq (by decide +kernel)

private theorem false4352 : tally false 4352≤17988842841 :=
  (block_bound false 128 4224 17985797522 false4224).trans_eq (by decide +kernel)

private theorem false4480 : tally false 4480≤17990640762 :=
  (block_bound false 128 4352 17988842841 false4352).trans_eq (by decide +kernel)

private theorem false4608 : tally false 4608≤17992912113 :=
  (block_bound false 128 4480 17990640762 false4480).trans_eq (by decide +kernel)

private theorem false4736 : tally false 4736≤17994286650 :=
  (block_bound false 128 4608 17992912113 false4608).trans_eq (by decide +kernel)

private theorem false4864 : tally false 4864≤17995900195 :=
  (block_bound false 128 4736 17994286650 false4736).trans_eq (by decide +kernel)

private theorem false4992 : tally false 4992≤17996794853 :=
  (block_bound false 128 4864 17995900195 false4864).trans_eq (by decide +kernel)

private theorem false5120 : tally false 5120≤17998223637 :=
  (block_bound false 128 4992 17996794853 false4992).trans_eq (by decide +kernel)

private theorem false5248 : tally false 5248≤17998741628 :=
  (block_bound false 128 5120 17998223637 false5120).trans_eq (by decide +kernel)

private theorem false5376 : tally false 5376≤17998957526 :=
  (block_bound false 128 5248 17998741628 false5248).trans_eq (by decide +kernel)

private theorem false5504 : tally false 5504≤17999208331 :=
  (block_bound false 128 5376 17998957526 false5376).trans_eq (by decide +kernel)

private theorem false5632 : tally false 5632≤17999355227 :=
  (block_bound false 128 5504 17999208331 false5504).trans_eq (by decide +kernel)

private theorem false5638 : tally false 5638≤17999355233 :=
  (block_bound false 6 5632 17999355227 false5632).trans_eq (by decide +kernel)

private theorem true128 : tally true 128≤15603949395 :=
  (block_bound true 128 0 10000000000 (by decide +kernel)).trans_eq (by decide +kernel)

private theorem true256 : tally true 256≤16498139640 :=
  (block_bound true 128 128 15603949395 true128).trans_eq (by decide +kernel)

private theorem true384 : tally true 384≤17007485475 :=
  (block_bound true 128 256 16498139640 true256).trans_eq (by decide +kernel)

private theorem true512 : tally true 512≤17304169702 :=
  (block_bound true 128 384 17007485475 true384).trans_eq (by decide +kernel)

private theorem true640 : tally true 640≤17542063104 :=
  (block_bound true 128 512 17304169702 true512).trans_eq (by decide +kernel)

private theorem true768 : tally true 768≤17735287758 :=
  (block_bound true 128 640 17542063104 true640).trans_eq (by decide +kernel)

private theorem true896 : tally true 896≤17880740135 :=
  (block_bound true 128 768 17735287758 true768).trans_eq (by decide +kernel)

private theorem true1024 : tally true 1024≤17974957528 :=
  (block_bound true 128 896 17880740135 true896).trans_eq (by decide +kernel)

private theorem true1152 : tally true 1152≤18074147530 :=
  (block_bound true 128 1024 17974957528 true1024).trans_eq (by decide +kernel)

private theorem true1280 : tally true 1280≤18143802562 :=
  (block_bound true 128 1152 18074147530 true1152).trans_eq (by decide +kernel)

private theorem true1408 : tally true 1408≤18191043294 :=
  (block_bound true 128 1280 18143802562 true1280).trans_eq (by decide +kernel)

private theorem true1536 : tally true 1536≤18239016854 :=
  (block_bound true 128 1408 18191043294 true1408).trans_eq (by decide +kernel)

private theorem true1664 : tally true 1664≤18291619122 :=
  (block_bound true 128 1536 18239016854 true1536).trans_eq (by decide +kernel)

private theorem true1792 : tally true 1792≤18348350085 :=
  (block_bound true 128 1664 18291619122 true1664).trans_eq (by decide +kernel)

private theorem true1920 : tally true 1920≤18372011224 :=
  (block_bound true 128 1792 18348350085 true1792).trans_eq (by decide +kernel)

private theorem true2048 : tally true 2048≤18401222008 :=
  (block_bound true 128 1920 18372011224 true1920).trans_eq (by decide +kernel)

private theorem true2176 : tally true 2176≤18432938722 :=
  (block_bound true 128 2048 18401222008 true2048).trans_eq (by decide +kernel)

private theorem true2304 : tally true 2304≤18457809970 :=
  (block_bound true 128 2176 18432938722 true2176).trans_eq (by decide +kernel)

private theorem true2432 : tally true 2432≤18473919322 :=
  (block_bound true 128 2304 18457809970 true2304).trans_eq (by decide +kernel)

private theorem true2560 : tally true 2560≤18492076555 :=
  (block_bound true 128 2432 18473919322 true2432).trans_eq (by decide +kernel)

private theorem true2688 : tally true 2688≤18504068971 :=
  (block_bound true 128 2560 18492076555 true2560).trans_eq (by decide +kernel)

private theorem true2816 : tally true 2816≤18518510276 :=
  (block_bound true 128 2688 18504068971 true2688).trans_eq (by decide +kernel)

private theorem true2944 : tally true 2944≤18528023574 :=
  (block_bound true 128 2816 18518510276 true2816).trans_eq (by decide +kernel)

private theorem true3072 : tally true 3072≤18542272887 :=
  (block_bound true 128 2944 18528023574 true2944).trans_eq (by decide +kernel)

private theorem true3200 : tally true 3200≤18552703558 :=
  (block_bound true 128 3072 18542272887 true3072).trans_eq (by decide +kernel)

private theorem true3328 : tally true 3328≤18564687681 :=
  (block_bound true 128 3200 18552703558 true3200).trans_eq (by decide +kernel)

private theorem true3456 : tally true 3456≤18571244270 :=
  (block_bound true 128 3328 18564687681 true3328).trans_eq (by decide +kernel)

private theorem true3584 : tally true 3584≤18581288160 :=
  (block_bound true 128 3456 18571244270 true3456).trans_eq (by decide +kernel)

private theorem true3712 : tally true 3712≤18590156369 :=
  (block_bound true 128 3584 18581288160 true3584).trans_eq (by decide +kernel)

private theorem true3840 : tally true 3840≤18595077681 :=
  (block_bound true 128 3712 18590156369 true3712).trans_eq (by decide +kernel)

private theorem true3968 : tally true 3968≤18599586706 :=
  (block_bound true 128 3840 18595077681 true3840).trans_eq (by decide +kernel)

private theorem true4096 : tally true 4096≤18603443934 :=
  (block_bound true 128 3968 18599586706 true3968).trans_eq (by decide +kernel)

private theorem true4224 : tally true 4224≤18608112258 :=
  (block_bound true 128 4096 18603443934 true4096).trans_eq (by decide +kernel)

private theorem true4352 : tally true 4352≤18611262942 :=
  (block_bound true 128 4224 18608112258 true4224).trans_eq (by decide +kernel)

private theorem true4480 : tally true 4480≤18613123068 :=
  (block_bound true 128 4352 18611262942 true4352).trans_eq (by decide +kernel)

private theorem true4608 : tally true 4608≤18616263291 :=
  (block_bound true 128 4480 18613123068 true4480).trans_eq (by decide +kernel)

private theorem true4736 : tally true 4736≤18618320069 :=
  (block_bound true 128 4608 18616263291 true4608).trans_eq (by decide +kernel)

private theorem true4864 : tally true 4864≤18620574950 :=
  (block_bound true 128 4736 18618320069 true4736).trans_eq (by decide +kernel)

private theorem true4992 : tally true 4992≤18622435669 :=
  (block_bound true 128 4864 18620574950 true4864).trans_eq (by decide +kernel)

private theorem true5120 : tally true 5120≤18623914120 :=
  (block_bound true 128 4992 18622435669 true4992).trans_eq (by decide +kernel)

private theorem true5248 : tally true 5248≤18624722125 :=
  (block_bound true 128 5120 18623914120 true5120).trans_eq (by decide +kernel)

private theorem true5376 : tally true 5376≤18624945528 :=
  (block_bound true 128 5248 18624722125 true5248).trans_eq (by decide +kernel)

private theorem true5504 : tally true 5504≤18625319615 :=
  (block_bound true 128 5376 18624945528 true5376).trans_eq (by decide +kernel)

private theorem true5632 : tally true 5632≤18625512541 :=
  (block_bound true 128 5504 18625319615 true5504).trans_eq (by decide +kernel)

private theorem true5638 : tally true 5638≤18625512547 :=
  (block_bound true 6 5632 18625512541 true5632).trans_eq (by decide +kernel)

theorem below_two (high : Bool) :
    gain (2^14)*b^401*t^(if high=true then 0 else 3)*((tally high W:ℚ)/U)<2 := by
  cases high
  · have raw:=false5638
    change tally false W≤17999355233 at raw
    have bound : ((tally false W:ℚ)/U) ≤ (17999355233:ℚ)/U :=
      div_le_div_of_nonneg_right (by exact_mod_cast raw) (by decide)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num [gain,b,t,W]))
    norm_num [gain,b,t,W,U,div_pow]
  · have raw:=true5638
    change tally true W≤18625512547 at raw
    have bound : ((tally true W:ℚ)/U) ≤ (18625512547:ℚ)/U :=
      div_le_div_of_nonneg_right (by exact_mod_cast raw) (by decide)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num [gain,b,t,W]))
    norm_num [gain,b,t,W,U,div_pow]
end ThreeFreeChunkTotals

/- Any unitary perfect number coprime to three has binary exponent at
least 402. Frey (Elemente der Mathematik 33, 1978, pp. 95–96) obtained
144 using the least possible odd primary components. Here the product
also charges each component for the twos and fives in its successor. -/
namespace ThreeFreeFourHundred
open Finset ThreeFreeBalance ThreeFreeEnvelope
open OMA.R_Erdos1052_erdos_1052_R13 (two_adic_balance rational_unitary_euler)

private theorem fourteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    14≤n.factorization 2 := by
  by_contra! small
  have m:=(FixedExponentPrefix.through_thirteen n).mp ⟨hn,by omega⟩
  exact away ((by decide +kernel : ∀v∈FixedExponentPrefix.four,3∣v) n m)

theorem cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    400<n.factorization 2 := by
  by_contra! low
  let a:=n.factorization 2
  let high := decide (4≤n.factorization 5)
  let cap:= if high=true then 0 else 3
  let S:=n.primeFactors.erase 2
  have five : high=true → 4≤n.factorization 5:=of_decide_eq_true
  have m5 : (∑p∈S,fiveCost high n p)≤cap:=by
    by_cases h : high=true
    · have nil (p : ℕ) (_ : p∈S) : fiveCost high n p=0:=by simp [fiveCost,flag,h]
      rw [sum_eq_zero nil]
      exact Nat.zero_le _
    · have small : n.factorization 5<4:=by simpa [high] using h
      exact (five_count high hn).trans (by simp only [cap,if_neg h];omega)
  have ap : 0<a:=CensusFamilies.exponent_pos hn
  have m2 : 2∈n.primeFactors:=Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ap.ne',hn.2.ne'⟩
  have bal := two_adic_balance hn (by rwa [←Nat.factorization_def _ Nat.prime_two])
  rw [←Nat.factorization_def _ Nat.prime_two] at bal
  change a+1=∑p∈S,cost n p at bal
  have e2 : gain (2^a)*(∏p∈S,gain (p^n.factorization p))=2 :=
    (Finset.mul_prod_erase n.primeFactors (fun p=>gain (p^n.factorization p)) m2).trans
      (rational_unitary_euler hn)
  have estimate := Finset.prod_le_prod (s:=S) (fun p _=>gain_pos (p^n.factorization p))
    (fun p m=>factor_bound high hn away m five)
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←bal] at estimate
  have aa : a+1≤401:=by dsimp [a];omega
  have bcap:=pow_le_pow_right₀ b_one aa
  have tcap:=pow_le_pow_right₀ t_one m5
  have zpos : 0≤∏p∈S,score high p:=prod_nonneg fun p _=>zero_le_one.trans (score_one high p)
  have bp:=pow_nonneg (zero_le_one.trans b_one) (a+1)
  have tp:=pow_nonneg (zero_le_one.trans t_one) (∑p∈S,fiveCost high n p)
  have combined:=mul_le_mul (mul_le_mul bcap tcap tp (pow_nonneg (zero_le_one.trans b_one) _))
    (all_scores high S) zpos
    (mul_nonneg (pow_nonneg (zero_le_one.trans b_one) _) (pow_nonneg (zero_le_one.trans t_one) _))
  have dyadic:=gain_anti (Nat.two_pow_pos 14) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (fourteen hn away))
  have product:=mul_le_mul dyadic (estimate.trans combined)
    (prod_nonneg fun p _=>gain_pos (p^n.factorization p)) (gain_pos _)
  change gain (2^a)*(∏p∈S,gain (p^n.factorization p)) ≤
    gain (2^14)*(b^401*t^cap*((tally high W:ℚ)/U)) at product
  rw [e2] at product
  have small:=ThreeFreeChunkTotals.below_two high
  change gain (2^14)*b^401*t^cap*((tally high W:ℚ)/U)<2 at small
  linarith only [product,small]

theorem exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    402≤n.factorization 2 := by
  have floor:=cutoff hn away
  have even : Even (n.factorization 2):=by
    by_contra h
    have odd:=Nat.not_even_iff_odd.mp h
    have dv : 3∣OneSuccessor.seed n:=by
      simpa only [OneSuccessor.seed,one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
    exact away (dv.trans (OneSuccessor.seed_dvd_number hn (CensusFamilies.exponent_pos hn)))
  obtain ⟨j,eq⟩:=even
  omega

theorem three_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (small : n.factorization 2<402) :
    3∣n := by by_contra no;have:=exponent hn no;omega

end ThreeFreeFourHundred

/- The odd primary components of a unitary perfect number coprime to
three are distinct and equal one modulo six. Their count is even.
Ordering them gives a factorial lower bound for their product. -/
namespace ThreeFreeDistinct
open Finset CensusFamilies OneSuccessor ComponentCensus
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem residue {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n)
    (m : p∈n.primeFactors) : p^n.factorization p ≡ 1 [MOD 3] := by
  have dv : p^n.factorization p∣n:=Nat.ordProj_dvd n p
  have pos : ¬3∣p^n.factorization p:=fun d=>away (d.trans dv)
  have shift:=(Finset.dvd_prod_of_mem (fun r:ℕ=>1+r^n.factorization r) m).trans (dvd_of_eq (prod_eq_two_mul hn))
  have neg : ¬3∣1+p^n.factorization p :=fun d=>
    away ((Nat.prime_three.dvd_mul.mp (d.trans shift)).resolve_left (by decide))
  change (p^n.factorization p)%3=1
  omega

theorem even_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    Even ((n.primeFactors.erase 2).card) := by
  have each:=fun p m=>residue hn away (p:=p) m
  have n1:=Nat.ModEq.prod_one each
  rw [prod_primeFactors_pow_self hn.2.ne'] at n1
  have up : (∏p∈n.primeFactors,(1+p^n.factorization p)) ≡ ∏_p∈n.primeFactors,2 [MOD 3] :=
    Nat.ModEq.prod (fun p m=>(Nat.ModEq.refl (1:ℕ)).add (each p m))
  rw [prod_eq_two_mul hn,prod_const] at up
  have two : 2*n ≡ 2 [MOD 3]:=by simpa using (Nat.ModEq.refl (2:ℕ)).mul n1
  have ne : ¬Even n.primeFactors.card:=by
    rintro ⟨u,eq⟩
    have sq : 2^n.primeFactors.card ≡ 1 [MOD 3]:=by
      rw [show n.primeFactors.card=2*u by omega,pow_mul]
      simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow u
    exact (by decide : ¬ 2 ≡ 1 [MOD 3]) ((two.symm.trans up).trans sq)
  have m2:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (exponent_pos hn).ne',hn.2.ne'⟩
  have odd:=Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ne)
  rw [Finset.card_erase_of_mem m2]
  apply Nat.even_iff.mpr
  omega

theorem parts_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (parts n).card=(n.primeFactors.erase 2).card := by
  apply Finset.card_image_of_injOn
  intro p pm q qm eq
  have P:=Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase pm)
  have Q:=Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qm)
  have pe:=P.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase pm))
  have qe:=Q.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase qm))
  change p^n.factorization p=q^n.factorization q at eq
  have pp:=Nat.primeFactors_prime_pow pe.ne' P
  rw [eq,Nat.primeFactors_prime_pow qe.ne' Q] at pp
  exact (Finset.singleton_inj.mp pp).symm

private theorem max_bound {S : Finset ℕ} (ne : S.Nonempty)
    (all : ∀x∈S,1<x ∧ x%6=1) : 6*S.card≤S.max' ne := by
  let x:=S.max' ne
  have size : S.card ≤ (range (x/6)).card:=by
    apply Finset.card_le_card_of_injOn (fun y=>y/6-1)
    · intro y m
      have := all y m
      have le : y≤x:=Finset.le_max' S y m
      apply Finset.mem_range.mpr
      change y/6-1<x/6
      have quot : y/6≤x/6:=Nat.div_le_div_right le
      omega
    · intro y my z mz h
      have := all y my
      have := all z mz
      change y/6-1=z/6-1 at h
      omega
  rw [Finset.card_range] at size
  change 6*S.card≤x
  omega

theorem product_floor (k : ℕ) (S : Finset ℕ) (len : S.card=k)
    (all : ∀x∈S,1<x ∧ x%6=1) : 6^k*k.factorial ≤ mass S := by
  induction k generalizing S with
  | zero =>
    have eq:=Finset.card_eq_zero.mp len
    simp [eq,mass]
  | succ k ih =>
    have ne : S.Nonempty:=Finset.card_pos.mp (by omega)
    let x:=S.max' ne
    have xm : x∈S:=Finset.max'_mem S ne
    have tc : (S.erase x).card=k:=by rw [Finset.card_erase_of_mem xm,len];omega
    have lower:=ih (S.erase x) tc (fun y m=>all y (Finset.mem_of_mem_erase m))
    have biggest:=max_bound ne all
    rw [len] at biggest
    calc 6^(k+1)*(k+1).factorial=(6*(k+1))*(6^k*k.factorial):=by rw [pow_succ,Nat.factorial_succ];ring
         _ ≤ x*mass (S.erase x):=Nat.mul_le_mul biggest lower
         _ = mass S:=Finset.mul_prod_erase S id xm

theorem size_floor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    let r:=(n.primeFactors.erase 2).card
    2^(n.factorization 2)*6^r*r.factorial≤n := by
  obtain ⟨info,_,eq,_,_⟩:=data hn
  have eligible (x : ℕ) (m : x∈parts n) : 1<x ∧ x%6=1:=by
    have hx:=info x m
    refine ⟨hx.1,?_⟩
    have odd:=Nat.odd_iff.mp hx.2.1
    obtain ⟨p,pm,er⟩:=Finset.mem_image.mp m
    have mod3:=residue hn away (Finset.mem_of_mem_erase pm)
    change p^n.factorization p=x at er
    change p^n.factorization p%3=1 at mod3
    rw [er] at mod3
    omega
  have floor:=product_floor _ _ (parts_card hn) eligible
  calc _ = 2^(n.factorization 2)*(6^(n.primeFactors.erase 2).card*(n.primeFactors.erase 2).card.factorial):=by ring
       _ ≤ 2^(n.factorization 2)*mass (parts n):=Nat.mul_le_mul_left _ floor
       _ = n:=eq.symm

end ThreeFreeDistinct

/- Charge one unit for each odd prime, with the same extra charge on
simple primes whose successor supplies a five. -/
namespace ThreeFreeCount
open Finset ThreeFreeEnvelope ThreeFreeBalance
def C : ℕ := 3319
def price : ℚ := (C+1:ℕ)/(C:ℚ)
theorem price_one : 1≤price:=by norm_num [price,C]

def entry (x k : ℕ) := ceilBy (U*(x+1)*C*100^k) (x*(C+1)*101^k)
def weightC (high : Bool) (p : ℕ) : ℕ :=
  if p<C ∧ ThreeFreeBlocks.screened p then
    max U (max (entry (minRepeat high p) 0)
      (if p%3=1 then entry p (flag high p) else 0))
  else U
def qweight (high : Bool) (p : ℕ) : ℚ := (weightC high p:ℚ)/U
theorem one_q (high : Bool) (p : ℕ) : 1 ≤ qweight high p := by
  apply (le_div_iff₀ (by decide : (0:ℚ)<U)).mpr
  rw [one_mul]
  exact_mod_cast (show U≤weightC high p by unfold weightC;split <;> simp)

private theorem accounted {x p k : ℕ} (high : Bool) (xp : 0<x) (le : entry x k≤weightC high p) :
    gain x ≤ price*t^k*qweight high p := by
  have z:=ceil_spec (U*(x+1)*C*100^k) (x*(C+1)*101^k) (by positivity)
  have h:=z.trans (Nat.mul_le_mul_right _ le)
  have raw : ((U*(x+1)*C*100^k:ℕ):ℚ) ≤ ((weightC high p*(x*(C+1)*101^k):ℕ):ℚ):=by exact_mod_cast h
  push_cast at raw
  have pos : (0:ℚ)<x:=by exact_mod_cast xp
  unfold gain price t qweight
  push_cast
  rw [div_pow]
  field_simp [pos.ne',show (C:ℚ)≠0 by decide,show (U:ℚ)≠0 by decide]
  apply (le_div_iff₀ (by norm_num [C,U])).mpr
  linarith only [raw]

theorem factor {n p : ℕ} (high : Bool) (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n)
    (m : p∈n.primeFactors.erase 2) (five : high=true → 4≤n.factorization 5) :
    gain (p^n.factorization p) ≤ price*t^(fiveCost high n p)*qweight high p := by
  obtain ⟨p2,mem⟩:=Finset.mem_erase.mp m
  have pp:=Nat.prime_of_mem_primeFactors mem
  have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have p3 : p≠3:=by rintro rfl;exact away (Nat.dvd_of_mem_primeFactors mem)
  have lp : 5≤p:=by have:=pp.two_le;have:=Nat.odd_iff.mp (pp.odd_of_ne_two p2);omega
  by_cases small : p<C
  · have gate : p<C ∧ ThreeFreeBlocks.screened p=true:=⟨small,ThreeFreeBlocks.screen_of_prime lp pp⟩
    by_cases simple : n.factorization p=1
    · have residue:=simple_mod hn away mem simple
      have cap : entry p (flag high p)≤weightC high p:=by
        simp only [weightC,if_pos gate,if_pos residue]
        exact (le_max_right ..).trans (le_max_right ..)
      simpa only [simple,pow_one,fiveCost,if_pos] using accounted high pp.pos cap
    · have cap : entry (minRepeat high p) 0≤weightC high p:=by
        simp only [weightC,if_pos gate]
        exact (le_max_left ..).trans (le_max_right ..)
      have ex : (if high=true ∧ p=5 then 4 else 2)≤n.factorization p:=by
        split
        next pair => exact pair.2 ▸ five pair.1
        next => omega
      have zpos : 0 < minRepeat high p:=pow_pos pp.pos _
      have zb : minRepeat high p≤p^n.factorization p:=Nat.pow_le_pow_right pp.pos ex
      simpa only [fiveCost,if_neg simple] using (gain_anti zpos zb).trans (accounted high zpos cap)
  · have base : C≤p^(n.factorization p):=(by omega : C≤p).trans
      (by simpa only [pow_one] using (Nat.pow_le_pow_right pp.pos (show 1≤n.factorization p by omega)))
    have old:=gain_anti (by decide : 0<C) base
    rw [show gain C=price by norm_num [gain,price,C]] at old
    exact (old.trans (le_mul_of_one_le_right (zero_le_one.trans price_one) (one_le_pow₀ t_one))).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans price_one)
        (pow_nonneg (zero_le_one.trans t_one) _)) (one_q high p))

def block (high : Bool) : ℕ→ℕ→ℕ→ℕ
  | 0,_,v=>v
  | d+1,i,v=>block high d (i+1) (ceilBy (v*weightC high i) U)

def within (high : Bool) (i v : ℕ) := (∏p∈range i,qweight high p) ≤ (v:ℚ)/U
theorem start (high : Bool) : within high 0 U:=by simp [within,show (U:ℚ)≠0 by decide]
theorem checked (high : Bool) (d i v : ℕ) (h : within high i v) :
    within high (i+d) (block high d i v) := by
  induction d generalizing i v with
  | zero => simpa only [Nat.add_zero,block] using h
  | succ d ih =>
    rw [show i+(d+1)=(i+1)+d by omega,block]
    apply ih
    have pos : (0:ℚ)<U:=by decide
    unfold within at h ⊢
    rw [prod_range_succ]
    have z:=ceil_spec (v*weightC high i) U (by decide)
    calc _ ≤ ((v:ℚ)/U)*qweight high i:=mul_le_mul_of_nonneg_right h (zero_le_one.trans (one_q high i))
         _ ≤ _ := by
           unfold qweight
           apply (le_div_iff₀ pos).mpr
           rw [mul_assoc,div_mul_cancel₀ _ pos.ne',div_mul_eq_mul_div]
           apply (div_le_iff₀ pos).mpr
           exact_mod_cast z

theorem global {high : Bool} {v : ℕ} (h : within high C v) (S : Finset ℕ) :
    (∏p∈S,qweight high p)≤(v:ℚ)/U := by
  let small:=S.filter (fun p=>p<C)
  have eq : (∏p∈small,qweight high p)=∏p∈S,qweight high p:=by
    apply Finset.prod_subset (Finset.filter_subset ..)
    intro p m out
    have big : ¬p<C:=fun l=>out (mem_filter.mpr ⟨m,l⟩)
    simp [qweight,weightC,big,show (U:ℚ)≠0 by decide]
  rw [←eq]
  have sub : small⊆range C:=fun p m=>mem_range.mpr (mem_filter.mp m).2
  exact (Finset.prod_le_prod_of_subset_of_one_le sub (fun p _=>zero_le_one.trans (one_q high p))
    (fun p _ _=>one_q high p)).trans h

end ThreeFreeCount

/- Count the odd prime factors using exact integer bounds. -/
namespace ThreeFreeCountTotals
open ThreeFreeEnvelope ThreeFreeCount
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2000

private theorem false128 : within false 128 15754161432 := by
  have h:=checked false 128 0 10000000000 (start false)
  rwa [show block false 128 0 10000000000=15754161432 by decide +kernel] at h

private theorem false256 : within false 256 16408205315 := by
  have h:=checked false 128 128 15754161432 false128
  rwa [show block false 128 128 15754161432=16408205315 by decide +kernel] at h

private theorem false384 : within false 384 16839113095 := by
  have h:=checked false 128 256 16408205315 false256
  rwa [show block false 128 256 16408205315=16839113095 by decide +kernel] at h

private theorem false512 : within false 512 17038686455 := by
  have h:=checked false 128 384 16839113095 false384
  rwa [show block false 128 384 16839113095=17038686455 by decide +kernel] at h

private theorem false640 : within false 640 17259489791 := by
  have h:=checked false 128 512 17038686455 false512
  rwa [show block false 128 512 17038686455=17259489791 by decide +kernel] at h

private theorem false768 : within false 768 17415096829 := by
  have h:=checked false 128 640 17259489791 false640
  rwa [show block false 128 640 17259489791=17415096829 by decide +kernel] at h

private theorem false896 : within false 896 17508553562 := by
  have h:=checked false 128 768 17415096829 false768
  rwa [show block false 128 768 17415096829=17508553562 by decide +kernel] at h

private theorem false1024 : within false 1024 17585492312 := by
  have h:=checked false 128 896 17508553562 false896
  rwa [show block false 128 896 17508553562=17585492312 by decide +kernel] at h

private theorem false1152 : within false 1152 17662493554 := by
  have h:=checked false 128 1024 17585492312 false1024
  rwa [show block false 128 1024 17585492312=17662493554 by decide +kernel] at h

private theorem false1280 : within false 1280 17718917907 := by
  have h:=checked false 128 1152 17662493554 false1152
  rwa [show block false 128 1152 17662493554=17718917907 by decide +kernel] at h

private theorem false1408 : within false 1408 17767508386 := by
  have h:=checked false 128 1280 17718917907 false1280
  rwa [show block false 128 1280 17718917907=17767508386 by decide +kernel] at h

private theorem false1536 : within false 1536 17808072640 := by
  have h:=checked false 128 1408 17767508386 false1408
  rwa [show block false 128 1408 17767508386=17808072640 by decide +kernel] at h

private theorem false1664 : within false 1664 17847983941 := by
  have h:=checked false 128 1536 17808072640 false1536
  rwa [show block false 128 1536 17808072640=17847983941 by decide +kernel] at h

private theorem false1792 : within false 1792 17881963090 := by
  have h:=checked false 128 1664 17847983941 false1664
  rwa [show block false 128 1664 17847983941=17881963090 by decide +kernel] at h

private theorem false1920 : within false 1920 17903457361 := by
  have h:=checked false 128 1792 17881963090 false1792
  rwa [show block false 128 1792 17881963090=17903457361 by decide +kernel] at h

private theorem false2048 : within false 2048 17925307684 := by
  have h:=checked false 128 1920 17903457361 false1920
  rwa [show block false 128 1920 17903457361=17925307684 by decide +kernel] at h

private theorem false2176 : within false 2176 17946786054 := by
  have h:=checked false 128 2048 17925307684 false2048
  rwa [show block false 128 2048 17925307684=17946786054 by decide +kernel] at h

private theorem false2304 : within false 2304 17962085132 := by
  have h:=checked false 128 2176 17946786054 false2176
  rwa [show block false 128 2176 17946786054=17962085132 by decide +kernel] at h

private theorem false2432 : within false 2432 17975382396 := by
  have h:=checked false 128 2304 17962085132 false2304
  rwa [show block false 128 2304 17962085132=17975382396 by decide +kernel] at h

private theorem false2560 : within false 2560 17987790220 := by
  have h:=checked false 128 2432 17975382396 false2432
  rwa [show block false 128 2432 17975382396=17987790220 by decide +kernel] at h

private theorem false2688 : within false 2688 17996035847 := by
  have h:=checked false 128 2560 17987790220 false2560
  rwa [show block false 128 2560 17987790220=17996035847 by decide +kernel] at h

private theorem false2816 : within false 2816 18003756969 := by
  have h:=checked false 128 2688 17996035847 false2688
  rwa [show block false 128 2688 17996035847=18003756969 by decide +kernel] at h

private theorem false2944 : within false 2944 18008013651 := by
  have h:=checked false 128 2816 18003756969 false2816
  rwa [show block false 128 2816 18003756969=18008013651 by decide +kernel] at h

private theorem false3072 : within false 3072 18011302906 := by
  have h:=checked false 128 2944 18008013651 false2944
  rwa [show block false 128 2944 18008013651=18011302906 by decide +kernel] at h

private theorem false3200 : within false 3200 18012374852 := by
  have h:=checked false 128 3072 18011302906 false3072
  rwa [show block false 128 3072 18011302906=18012374852 by decide +kernel] at h

private theorem false3319 : within false 3319 18012795784 := by
  have h:=checked false 119 3200 18012374852 false3200
  rwa [show block false 119 3200 18012374852=18012795784 by decide +kernel] at h

private theorem true128 : within true 128 15614726137 := by
  have h:=checked true 128 0 10000000000 (start true)
  rwa [show block true 128 0 10000000000=15614726137 by decide +kernel] at h

private theorem true256 : within true 256 16519244325 := by
  have h:=checked true 128 128 15614726137 true128
  rwa [show block true 128 128 15614726137=16519244325 by decide +kernel] at h

private theorem true384 : within true 384 17036236092 := by
  have h:=checked true 128 256 16519244325 true256
  rwa [show block true 128 256 16519244325=17036236092 by decide +kernel] at h

private theorem true512 : within true 512 17338687414 := by
  have h:=checked true 128 384 17036236092 true384
  rwa [show block true 128 384 17036236092=17338687414 by decide +kernel] at h

private theorem true640 : within true 640 17586453517 := by
  have h:=checked true 128 512 17338687414 true512
  rwa [show block true 128 512 17338687414=17586453517 by decide +kernel] at h

private theorem true768 : within true 768 17783364937 := by
  have h:=checked true 128 640 17586453517 true640
  rwa [show block true 128 640 17586453517=17783364937 by decide +kernel] at h

private theorem true896 : within true 896 17928297784 := by
  have h:=checked true 128 768 17783364937 true768
  rwa [show block true 128 768 17783364937=17928297784 by decide +kernel] at h

private theorem true1024 : within true 1024 18033672563 := by
  have h:=checked true 128 896 17928297784 true896
  rwa [show block true 128 896 17928297784=18033672563 by decide +kernel] at h

private theorem true1152 : within true 1152 18146694882 := by
  have h:=checked true 128 1024 18033672563 true1024
  rwa [show block true 128 1024 18033672563=18146694882 by decide +kernel] at h

private theorem true1280 : within true 1280 18222503985 := by
  have h:=checked true 128 1152 18146694882 true1152
  rwa [show block true 128 1152 18146694882=18222503985 by decide +kernel] at h

private theorem true1408 : within true 1408 18280028849 := by
  have h:=checked true 128 1280 18222503985 true1280
  rwa [show block true 128 1280 18222503985=18280028849 by decide +kernel] at h

private theorem true1536 : within true 1536 18342888049 := by
  have h:=checked true 128 1408 18280028849 true1408
  rwa [show block true 128 1408 18280028849=18342888049 by decide +kernel] at h

private theorem true1664 : within true 1664 18402318323 := by
  have h:=checked true 128 1536 18342888049 true1536
  rwa [show block true 128 1536 18342888049=18402318323 by decide +kernel] at h

private theorem true1792 : within true 1792 18457821296 := by
  have h:=checked true 128 1664 18402318323 true1664
  rwa [show block true 128 1664 18402318323=18457821296 by decide +kernel] at h

private theorem true1920 : within true 1920 18484273542 := by
  have h:=checked true 128 1792 18457821296 true1792
  rwa [show block true 128 1792 18457821296=18484273542 by decide +kernel] at h

private theorem true2048 : within true 2048 18514058399 := by
  have h:=checked true 128 1920 18484273542 true1920
  rwa [show block true 128 1920 18484273542=18514058399 by decide +kernel] at h

private theorem true2176 : within true 2176 18539529599 := by
  have h:=checked true 128 2048 18514058399 true2048
  rwa [show block true 128 2048 18514058399=18539529599 by decide +kernel] at h

private theorem true2304 : within true 2304 18563541403 := by
  have h:=checked true 128 2176 18539529599 true2176
  rwa [show block true 128 2176 18539529599=18563541403 by decide +kernel] at h

private theorem true2432 : within true 2432 18579462183 := by
  have h:=checked true 128 2304 18563541403 true2304
  rwa [show block true 128 2304 18563541403=18579462183 by decide +kernel] at h

private theorem true2560 : within true 2560 18594007369 := by
  have h:=checked true 128 2432 18579462183 true2432
  rwa [show block true 128 2432 18579462183=18594007369 by decide +kernel] at h

private theorem true2688 : within true 2688 18603921666 := by
  have h:=checked true 128 2560 18594007369 true2560
  rwa [show block true 128 2560 18594007369=18603921666 by decide +kernel] at h

private theorem true2816 : within true 2816 18615616722 := by
  have h:=checked true 128 2688 18603921666 true2688
  rwa [show block true 128 2688 18603921666=18615616722 by decide +kernel] at h

private theorem true2944 : within true 2944 18620018064 := by
  have h:=checked true 128 2816 18615616722 true2816
  rwa [show block true 128 2816 18615616722=18620018064 by decide +kernel] at h

private theorem true3072 : within true 3072 18624473272 := by
  have h:=checked true 128 2944 18620018064 true2944
  rwa [show block true 128 2944 18620018064=18624473272 by decide +kernel] at h

private theorem true3200 : within true 3200 18626663510 := by
  have h:=checked true 128 3072 18624473272 true3072
  rwa [show block true 128 3072 18624473272=18626663510 by decide +kernel] at h

private theorem true3319 : within true 3319 18627358472 := by
  have h:=checked true 119 3200 18626663510 true3200
  rwa [show block true 119 3200 18626663510=18627358472 by decide +kernel] at h

def total (high : Bool) : ℕ := if high then 18627358472 else 18012795784
theorem bound (high : Bool) : within high C (total high) := by
  cases high
  · exact false3319
  · exact true3319

theorem below_two (high : Bool) :
    gain (2^402)*price^236*t^(if high=true then 0 else 3)*((total high:ℚ)/U)<2 := by
  cases high <;> norm_num [gain,price,t,total,U,C,div_pow]
end ThreeFreeCountTotals

/- A unitary perfect number coprime to three requires at least
238 different odd primes and at least 771 decimal digits. -/
namespace ThreeFreeMagnitude
open Finset ThreeFreeEnvelope ThreeFreeBalance ThreeFreeCount ThreeFreeCountTotals
open OMA.R_Erdos1052_erdos_1052_R13 (rational_unitary_euler)
set_option exponentiation.threshold 2000

theorem odd_prime_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) :
    238≤(n.primeFactors.erase 2).card := by
  by_contra! small
  have even:=ThreeFreeDistinct.even_count hn away
  obtain ⟨j,ej⟩:=even
  let S:=n.primeFactors.erase 2
  have low : S.card≤236:=by dsimp [S];omega
  let high:=decide (4≤n.factorization 5)
  let cap:=if high=true then 0 else 3
  have five : high=true → 4≤n.factorization 5:=of_decide_eq_true
  have m5 : (∑p∈S,fiveCost high n p)≤cap:=by
    by_cases h : high=true
    · have nil (p : ℕ) (_ : p∈S) : fiveCost high n p=0:=by simp [fiveCost,flag,h]
      rw [sum_eq_zero nil]
      exact Nat.zero_le _
    · have small5 : n.factorization 5<4:=by simpa [high] using h
      exact (five_count high hn).trans (by simp only [cap,if_neg h];omega)
  have m2:=Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (CensusFamilies.exponent_pos hn).ne',hn.2.ne'⟩
  have e2 : gain (2^n.factorization 2)*(∏p∈S,gain (p^n.factorization p))=2 :=
    (Finset.mul_prod_erase n.primeFactors (fun p=>gain (p^n.factorization p)) m2).trans
      (rational_unitary_euler hn)
  have prod:=Finset.prod_le_prod (s:=S) (fun p _=>gain_pos (p^n.factorization p))
    (fun p m=>ThreeFreeCount.factor high hn away m five)
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_const] at prod
  have cost:=mul_le_mul (pow_le_pow_right₀ price_one low) (pow_le_pow_right₀ t_one m5)
    (pow_nonneg (zero_le_one.trans t_one) _) (pow_nonneg (zero_le_one.trans price_one) _)
  have mass:=mul_le_mul cost (ThreeFreeCount.global (ThreeFreeCountTotals.bound high) S)
    (prod_nonneg fun p _=>zero_le_one.trans (one_q high p))
    (mul_nonneg (pow_nonneg (zero_le_one.trans price_one) _) (pow_nonneg (zero_le_one.trans t_one) _))
  have first:=gain_anti (Nat.two_pow_pos 402)
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (ThreeFreeFourHundred.exponent hn away))
  have all:=mul_le_mul first (prod.trans mass) (prod_nonneg fun p _=>gain_pos (p^n.factorization p)) (gain_pos _)
  rw [e2] at all
  have below:=ThreeFreeCountTotals.below_two high
  change gain (2^402)*price^236*t^cap*((total high:ℚ)/U)<2 at below
  linarith only [all,below]

theorem magnitude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (away : ¬3∣n) : 10^770<n := by
  let r:=(n.primeFactors.erase 2).card
  have rp : 238≤r:=odd_prime_count hn away
  have a:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (ThreeFreeFourHundred.exponent hn away)
  have b:=Nat.pow_le_pow_right (by decide : 0<(6:ℕ)) rp
  have c:=Nat.factorial_le rp
  have digits : 10^770 < 2^402*6^238*Nat.factorial 238:=by decide +kernel
  exact (digits.trans_le (Nat.mul_le_mul (Nat.mul_le_mul a b) c)).trans_le (ThreeFreeDistinct.size_floor hn away)

end ThreeFreeMagnitude

#print axioms ThreeFreeChunkTotals.below_two
#print axioms ThreeFreeFourHundred.exponent
#print axioms ThreeFreeFourHundred.three_dvd
#print axioms ThreeFreeCountTotals.below_two
#print axioms ThreeFreeDistinct.size_floor
#print axioms ThreeFreeMagnitude.odd_prime_count
#print axioms ThreeFreeMagnitude.magnitude
