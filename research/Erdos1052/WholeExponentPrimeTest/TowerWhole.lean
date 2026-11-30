import TowerUnitary

/-! Reconstruct the residual prime set without first deciding whether 37
occurs. This walk uses Pixelstorm44's successor recursion from PR 91041.
Stopping at 19 keeps both sides of the split in PR 43647 in one equation. -/
namespace OMA.ElevenWhole
open Finset ElevenUnitaryWitness

abbrev stops : Finset ℕ := {2,3,19,257}
abbrev admitted (r : ℕ) := r.Prime ∧ r≠2 ∧ r∉ElevenTowerMass.exclusions

def tree (p : ℕ) : List ℕ :=
  p :: (if _h : 2<p ∧ p∉stops then
    2 :: (((p+1)/2).primeFactorsList.attach.flatMap (fun q=>tree q.val))
    else [])
termination_by p
decreasing_by
  have := Nat.le_of_mem_primeFactorsList q.property
  omega

def walk (x : ℕ) := x.primeFactorsList.flatMap tree
def count (r x : ℕ) := (walk x).count r
def candidate (a : ℕ) := (walk (2^a+1)).toFinset.filter admitted
def passes (a : ℕ) : Prop := Balance a (candidate a)
instance (a : ℕ) : Decidable (passes a) := inferInstanceAs (Decidable (Balance a (candidate a)))

private theorem mul (r x y : ℕ) (hx : x≠0) (hy : y≠0) :
    count r (x*y)=count r x+count r y := by
  have h:=(List.Perm.flatMap_right tree (Nat.perm_primeFactorsList_mul hx hy)).count_eq r
  simpa [count,walk] using h

private theorem prime {p : ℕ} (hp : p.Prime) : walk p=tree p := by simp [walk,Nat.primeFactorsList_prime hp]

private theorem stop (r p : ℕ) (mem : p∈stops) :
    count r p=if r=p then 1 else 0 := by
  have pr : p.Prime := by
    simp only [stops,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> norm_num
  rw [count,prime pr,tree]
  by_cases same : r=p
  · subst r; simp [mem]
  · simp [mem,same,Ne.symm same]

private theorem ordinary (r p : ℕ) (hp : admitted p) :
    count r p=count r (p+1)+(if r=p then 1 else 0) := by
  have off : p∉stops := by
    obtain ⟨_,two,ex⟩:=hp
    simp only [ElevenTowerMass.exclusions,stops,mem_insert,mem_singleton,not_or] at ex ⊢
    tauto
  have odd:=Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2.1)
  have hgt : 2<p := by have :=hp.1.two_le; have :=hp.2.1;omega
  have eq : p+1=2*((p+1)/2) := by omega
  conv_rhs => rw [eq,mul _ _ _ (by decide) (by omega),stop r 2 (by decide)]
  rw [count,prime hp.1,tree]
  by_cases same : r=p <;> by_cases two : r=2
  all_goals simp [hgt,off,List.count_cons,count,walk,same,two,eq_comm (a:=p) (b:=r),
    eq_comm (a:=2) (b:=r),hp.2.1,Ne.symm hp.2.1,add_comm,add_left_comm]

private theorem powers (r x : ℕ) (px : x≠0) (n : ℕ) :
    count r (x^n)=n*count r x := by
  induction n with
  | zero => simp [count,walk]
  | succ n ih => rw [pow_succ,mul _ _ _ (pow_ne_zero _ px) px,ih,Nat.succ_mul]

private theorem products (r : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (pos : ∀s∈S,f s≠0) :
    count r (∏s∈S,f s)=∑s∈S,count r (f s) := by
  induction S using Finset.induction_on with
  | empty => simp [count,walk]
  | insert p P fresh ih =>
    have rest : ∀s∈P,f s≠0 := fun s hs=>pos s (mem_insert_of_mem hs)
    rw [prod_insert fresh,sum_insert fresh,mul _ _ _ (pos p (mem_insert_self ..)) (prod_ne_zero_iff.mpr rest),ih rest]

theorem multiplicity {a r : ℕ} {T : Finset ℕ} (support : Support T) (bal : Balance a T)
    (hr : admitted r) : count r (2^a+1)=if r∈T then 1 else 0 := by
  have pos (p : ℕ) (hp : p∈T) := (support p hp).1.ne_zero
  have succ (p : ℕ) (_ : p∈T) : p+1≠0 := by omega
  have eq:=congrArg (count r) bal
  rw [mul _ _ _ (by positivity) (prod_ne_zero_iff.mpr succ),mul _ _ _ (by positivity) (by positivity),
      mul _ _ _ (by positivity) (prod_ne_zero_iff.mpr pos),mul _ _ _ (by positivity) (by decide),
      mul _ _ _ (by decide) (by decide),mul _ _ _ (by decide) (by decide),
      powers _ _ (by decide),powers _ _ (by decide),powers _ _ (by decide),
      stop r 2 (by decide),stop r 3 (by decide),stop r 257 (by decide),stop r 19 (by decide),
      products _ _ _ succ,products _ _ _ pos] at eq
  have cancel : (∑p∈T,count r p)=(∑p∈T,count r (p+1))+(if r∈T then 1 else 0) := by
    calc _ = ∑p∈T,(count r (p+1)+(if p=r then 1 else 0)) := by
               apply sum_congr rfl
               intro p mem
               simpa only [eq_comm] using ordinary r p (support p mem)
         _ = _ := by simp [sum_add_distrib]
  obtain ⟨_,two,off⟩:=hr
  have three : r≠3 := fun h=>off (h ▸ (by decide))
  have f19 : r≠19 := fun h=>off (h ▸ (by decide))
  have f257 : r≠257 := fun h=>off (h ▸ (by decide))
  simp only [if_neg two,if_neg three,if_neg f19,if_neg f257,mul_zero,add_zero,zero_add,cancel] at eq
  omega

theorem recover {a : ℕ} {T : Finset ℕ} (pr : Support T) (bal : Balance a T) : candidate a=T := by
  ext r
  rw [candidate,mem_filter,List.mem_toFinset,←List.count_pos_iff]
  change (0<count r (2^a+1) ∧ admitted r) ↔ r∈T
  constructor
  · rintro ⟨pos,hr⟩
    by_contra off
    rw [multiplicity pr bal hr,if_neg off] at pos
    omega
  · intro mem
    exact ⟨by rw [multiplicity pr bal (pr r mem),if_pos mem]; decide,pr r mem⟩

theorem candidate_support (a : ℕ) : Support (candidate a) := fun _ h=>(mem_filter.mp h).2

theorem passes_iff (a : ℕ) : passes a ↔ ∃T : Finset ℕ, Support T ∧ Balance a T := by
  constructor
  · exact fun yes=>⟨candidate a,candidate_support a,yes⟩
  · rintro ⟨T,pr,bal⟩
    simpa only [passes,recover pr bal] using bal

theorem unique_support {a : ℕ} {T U : Finset ℕ} (tp : Support T) (te : Balance a T)
    (up : Support U) (ue : Balance a U) : T=U := (recover tp te).symm.trans (recover up ue)

end OMA.ElevenWhole
#print axioms OMA.ElevenWhole.multiplicity
#print axioms OMA.ElevenWhole.recover
#print axioms OMA.ElevenWhole.passes_iff
#print axioms OMA.ElevenWhole.unique_support
