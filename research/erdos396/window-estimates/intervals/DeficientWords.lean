import CarryDigits

/-! The exact digit-cost language containing all deficient sites, and its
finite transfer bound for a positive vector of weights. -/
namespace Erdos396.DeficientWords
open Erdos396.IntervalDeficiency Finset

def low (p b : ℕ) := (p+1-b)/2

def prependDigits (D : Finset ℕ) (W : Finset (List ℕ)) := D.biUnion (fun d => W.image (d::·))

def words (p : ℕ) (b : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => insert [] ((range (low p b)).image (fun d => [d]))
  | k+2 => insert [] (prependDigits (range (low p b)) (words p 0 (k+1)) ∪
      prependDigits (Ico (low p b) p) (words p 1 k))

private theorem length_le_cost (p b : ℕ) (l : List ℕ) : l.length ≤ cost p b l := by
  induction l generalizing b with
  | nil => simp [cost]
  | cons d l ih => simp only [List.length_cons,cost]; have := ih (out p b d); omega

theorem mem_words {p b k : ℕ} (hp : 2≤p) (hb : b≤1) (l : List ℕ)
    (hd : ∀ d∈l, d<p) (hc : cost p b l ≤ k) : l∈words p b k := by
  induction l generalizing b k with
  | nil => cases k with
    | zero => simp [words]
    | succ k => cases k <;> simp [words]
  | cons d l ih =>
    have hd' := hd d List.mem_cons_self
    have htl (d' : ℕ) (hm : d'∈l) := hd d' (List.mem_cons_of_mem _ hm)
    simp only [cost] at hc
    cases k with
    | zero => omega
    | succ k => cases k with
      | zero =>
        have ho : out p b d=0 := by omega
        have le := length_le_cost p (out p b d) l
        have hl : l=[] := List.length_eq_zero_iff.mp (by omega)
        have hdl : d<low p b := by simp [out] at ho; dsimp [low]; omega
        subst l; exact mem_insert_of_mem (mem_image.mpr ⟨d,mem_range.mpr hdl,rfl⟩)
      | succ k =>
        apply mem_insert_of_mem
        by_cases h : p ≤ 2*d+b
        · have ho : out p b d=1 := by simp [out,h]
          rw [ho] at hc
          apply mem_union_right
          apply mem_biUnion.mpr
          refine ⟨d,mem_Ico.mpr ⟨?_,hd'⟩,mem_image.mpr ⟨l,ih (by decide) htl (by omega),rfl⟩⟩
          dsimp [low]; omega
        · have ho : out p b d=0 := by simp [out,h]
          rw [ho] at hc
          apply mem_union_left
          apply mem_biUnion.mpr
          refine ⟨d,mem_range.mpr ?_,mem_image.mpr ⟨l,ih (by decide) htl (by omega),rfl⟩⟩
          dsimp [low]; omega

private theorem prependDigits_count (D : Finset ℕ) (W : Finset (List ℕ)) :
    (prependDigits D W).card ≤ D.card*W.card := by
  apply card_biUnion_le.trans
  simpa using (D.sum_le_card_nsmul (fun d => (W.image (d::·)).card) W.card (fun _ _ => card_image_le))

theorem words_count_step (p b k : ℕ) :
    (words p b (k+2)).card ≤ 1+low p b*(words p 0 (k+1)).card + (p-low p b)*(words p 1 k).card := by
  let W₀ := prependDigits (range (low p b)) (words p 0 (k+1))
  let W₁ := prependDigits (Ico (low p b) p) (words p 1 k)
  have hu : (words p b (k+2)).card ≤ (W₀ ∪ W₁).card + 1 := card_insert_le _ _
  have hu' := card_union_le W₀ W₁
  have h0 : W₀.card ≤ low p b*(words p 0 (k+1)).card := by simpa [W₀] using prependDigits_count (range (low p b)) (words p 0 (k+1))
  have h1 : W₁.card ≤ (p-low p b)*(words p 1 k).card := by simpa [W₁] using prependDigits_count (Ico (low p b) p) (words p 1 k)
  omega

def deficient (p X : ℕ) := (range X).filter (fun r => carries p r < r.factorization p)

private def encode (p D n : ℕ) := word p (D-n.factorization p) (n/p^n.factorization p)

private theorem encode_spec {p D n : ℕ} (hp : p.Prime) (hn : n∈deficient p (p^D)) :
    n.factorization p ≤ D ∧ Nat.ofDigits p (encode p D n)=n/p^n.factorization p ∧
      encode p D n∈words p 0 D := by
  obtain ⟨hl,hc⟩ := mem_filter.mp hn
  have hlt := mem_range.mp hl
  have hn0 : n≠0 := by rintro rfl; simp at hc
  let e := n.factorization p
  let u := n/p^e
  have he : e≤D := Nat.factorization_le_of_le_pow hlt.le
  have hfac : p^e*u=n := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
  have hsmall : u < p^(D-e) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p^e)
    rw [hfac,←pow_add,Nat.add_sub_of_le he]; exact hlt
  have hs := carries_scale hp e u
  rw [hfac] at hs
  refine ⟨he,word_value hp.pos hsmall,mem_words hp.two_le (by decide) _ (fun _ h => word_digit_lt hp.pos h) ?_⟩
  change cost p 0 (word p (D-e) u) ≤ D
  rw [word_cost hp (by decide) hsmall]; simp [incoming]
  change carries p n < e at hc
  omega

theorem deficient_le_word_count {p : ℕ} (hp : p.Prime) (D : ℕ) :
    (deficient p (p^D)).card ≤ (words p 0 D).card := by
  apply card_le_card_of_injOn (encode p D)
  · exact fun _ hn => (encode_spec hp hn).2.2
  · intro n hn m hm heq
    obtain ⟨he1,hv1,_⟩ := encode_spec hp hn
    obtain ⟨he2,hv2,_⟩ := encode_spec hp hm
    have hlen := congrArg List.length heq
    simp only [encode,word_length] at hlen
    have he : n.factorization p = m.factorization p := by omega
    have hval := congrArg (Nat.ofDigits p) heq
    rw [hv1,hv2] at hval
    have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have h2 := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    rw [←hval,←he] at h2
    omega

end Erdos396.DeficientWords
#print axioms Erdos396.DeficientWords.deficient_le_word_count
#print axioms Erdos396.DeficientWords.words_count_step
