import OMAReductions.R_oeis_a252486_R1

namespace A252486Intervals


/-- Positive summands, with the number of terms bounded above. -/
def Rep (h x : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ k ∈ l, 0 < k) ∧ l.length ≤ h ∧ (l.map (· ^ 6)).sum = x

private theorem weaken {h x : ℕ} (hr : Rep h x) : Rep (h+1) x := by
  obtain ⟨l,pos,len,val⟩ := hr
  exact ⟨l,pos,by omega,val⟩

private theorem adjoin {h x : ℕ} (hr : Rep h x) (k : ℕ) (hk : 0 < k) :
    Rep (h+1) (k^6+x) := by
  obtain ⟨l,pos,len,val⟩ := hr
  refine ⟨k::l,?_,by simpa using len,by simp [val]⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hk
  · exact pos t ht

private def choices (v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => choices v k ||| (v <<< (k+1)^6)

private def mask : ℕ → ℕ
  | 0 => 1
  | h+1 => choices (mask h) 10 % 2^1000001

private theorem choices_sound {h v : ℕ} (hv : ∀ x, v.testBit x = true → Rep h x)
    (k x : ℕ) (hx : (choices v k).testBit x = true) : Rep (h+1) x := by
  induction k with
  | zero => exact weaken (hv x hx)
  | succ k ih =>
    simp only [choices,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at hx
    rcases hx with h | ⟨hle,hit⟩
    · exact ih h
    · have hr := adjoin (hv _ hit) (k+1) (by omega)
      rwa [Nat.add_sub_of_le hle] at hr

private theorem mask_sound (h x : ℕ) (hx : (mask h).testBit x = true) : Rep h x := by
  induction h generalizing x with
  | zero =>
    have hx0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx
    exact ⟨[],by simp,by simp,by simp [hx0]⟩
  | succ h ih =>
    rw [mask,Nat.testBit_mod_two_pow] at hx
    simp only [Bool.and_eq_true] at hx
    exact choices_sound ih 10 x hx.2

def Covers (h A B : ℕ) : Prop := ∀ x, A ≤ x → x ≤ B → Rep h x

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem seed_block : Covers 26 518805 1000000 := by
  have cert :
      ((mask 26 >>> 518805) % 2^481196) = 2^481196-1 := by decide +kernel
  intro x hlo hhi
  have b := congrArg (fun u : ℕ => u.testBit (x-518805)) cert
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at b
  have zs : x-518805 < 481196 := by omega
  have eq : 518805+(x-518805) = x := by omega
  apply mask_sound
  simpa [zs,eq] using b

private def gap (k : ℕ) := 6*k^5+15*k^4+20*k^3+15*k^2+6*k+1

private theorem gap_eq (k : ℕ) : (k+1)^6 = k^6 + gap k := by unfold gap; ring

private theorem gap_mono {j k : ℕ} (h : j ≤ k) : gap j ≤ gap k := by
  unfold gap
  gcongr

/-- Translates by consecutive sixth powers fill the entire larger interval. -/
theorem lift_block {h A B : ℕ} (prev : Covers h A B) (K : ℕ)
    (bound : A + gap (K-1) ≤ B+1) : Covers (h+1) A (B+K^6) := by
  have fill (k : ℕ) (hk : k ≤ K) : Covers (h+1) A (B+k^6) := by
    induction k with
    | zero => simpa [Covers] using fun x h₁ h₂ => weaken (prev x h₁ h₂)
    | succ k ih =>
      intro x hx hb
      by_cases hold : x ≤ B+k^6
      · exact ih (by omega) x hx hold
      · have g := gap_mono (show k ≤ K-1 by omega)
        have e := gap_eq k
        have low : A ≤ x-(k+1)^6 := by omega
        have high : x-(k+1)^6 ≤ B := by omega
        have hr := adjoin (prev _ low high) (k+1) (by omega)
        rwa [Nat.add_sub_of_le (show (k+1)^6 ≤ x by omega)] at hr
  exact fill K le_rfl

private def endPoint (B : ℕ) : List ℕ → ℕ
  | [] => B
  | k::ks => endPoint (B+k^6) ks

private def fits (A B : ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => decide (A + gap (k-1) ≤ B+1) && fits A (B+k^6) ks

private theorem chain {h A B : ℕ} (prev : Covers h A B) (ks : List ℕ)
    (ok : fits A B ks = true) : Covers (h+ks.length) A (endPoint B ks) := by
  induction ks generalizing h B with
  | nil => simpa [endPoint] using prev
  | cons k ks ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    have step := ih (lift_block prev k ok.1) ok.2
    change Covers (h+(ks.length+1)) A (endPoint (B+k^6) ks)
    rwa [show h+(ks.length+1) = h+1+ks.length by omega]

private def spans : List ℕ := [
  10,
  12,
  15,
  19,
  25,
  35,
  51,
  80,
  136,
  256,
  545,
  1346,
  3977,
  14587,
  69369,
  450584,
  4255022,
  62958163,
  1596732685,
  77312267100,
  8133319638312,
  2171156645994356,
  1771736531225865671,
  5526481465499233805868,
  86160500152902883030608163,
  9262742766403358647261721408005,
  10103161008360007686354682525783142855,
  177712705612324952841080920771637046973950847,
  87908713538098870487417926820415534853962105553655476,
  2383461051515083526021264868228949700162795318698891986122390193,
  7888953955340789292672637373590176244543595471106421992742965821337281701701,
  8332840239520042330701699956376581778732084751633084112741515532248588638082812225127999008,
  8898594491685761964817110957892763589295514437873100163581075173241507872680067235526216169727027010992732725,
  38331467796486369674538143329360671945573310032518049705356677701764378060609176372620056331757450484458872811135958780841242513853,
  3504582512328283868422401483027563164919498964029500515990185517355453368608797561923354727328898848081121229857571131875145237454460793802732393932147547066,
  49880787041168169241973212533204136277043075765639163173696225594202530902153595196831550488452379185529823602712909004655917423463641558841932546619987970468934144677901485849746103589063,
  1207507138128380338518048871067102471817111258647869757689032324537262711581636303925230589392348462979109314955967112729440095008066821880847063408609470102415901998702603578544447342128570596401715841085689913750758485505880]

set_option maxRecDepth 18000 in
theorem full_interval : Covers 63 518805 ((10^200)^6) := by
  have ht : fits 518805 1000000 spans = true := by decide +kernel
  have len : 26+spans.length = 63 := by decide
  have goalSize : (10^200)^6 ≤ endPoint 1000000 spans := by decide +kernel
  have proven := chain seed_block spans ht
  rw [len] at proven
  exact fun x lo hi => proven x lo (hi.trans goalSize)

end A252486Intervals

theorem OMA.solution : OMA.R_oeis_a252486_R1.H1 := A252486Intervals.full_interval
