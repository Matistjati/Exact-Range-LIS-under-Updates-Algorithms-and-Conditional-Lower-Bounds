import RangeLIS.Lower.ChainRun

/-!
# HKNS15's chain: the search (Lemma 2.10) and the loops over blocks (Lemma 2.11)

Proof file for `Chain.lean`. For an abstract oracle `q` with an invariant `P`:
* `descend`: returns an element of `S` (any answers); with correct answers, a witness.
* `listW`: with correct answers, exactly the witnesses in `S`; whatever the answers, the found
  rows are in `S`, disjoint from what is left, and the amortised cost is `D·(1 + L·#found)`.
* `colLoop`, `rowLoop`: the rows found, and the amortised cost over all blocks.
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

section Search

variable {σ : Type} (q : σ → (ℕ → Bool) → (Bool × σ) × ℕ)

/-- `q` preserves `P`. -/
def Pres (P : σ → Prop) : Prop := ∀ st u, P st → P (q st u).1.2

/-- `q` answers whether the indicator of a list contains an element with `w` (under `P`). -/
def Truth (P : σ → Prop) (w : ℕ → Bool) : Prop :=
  ∀ st S, P st → (q st (ind S)).1.1 = S.any w

/-- `q` preserves `P` and `N·cost + Ψ' ≤ Ψ + D`. -/
def Amort (P : σ → Prop) (Ψ : σ → ℝ) (N D : ℝ) : Prop :=
  ∀ st u, P st → P (q st u).1.2 ∧ N * ((q st u).2 : ℝ) + Ψ (q st u).1.2 ≤ Ψ st + D

theorem descend_succ (f : ℕ) (st : σ) (S : List ℕ) (h : ¬ S.length ≤ 1) :
    descend q (f + 1) st S =
      ((descend q f (q st (ind (S.take (S.length / 2)))).1.2
        (if (q st (ind (S.take (S.length / 2)))).1.1 then S.take (S.length / 2)
          else S.drop (S.length / 2))).1,
        (q st (ind (S.take (S.length / 2)))).2 +
          (descend q f (q st (ind (S.take (S.length / 2)))).1.2
            (if (q st (ind (S.take (S.length / 2)))).1.1 then S.take (S.length / 2)
              else S.drop (S.length / 2))).2) := by
  simp [descend, h]

theorem descend_short (f : ℕ) (st : σ) (S : List ℕ) (h : S.length ≤ 1) :
    descend q f st S = ((S.headD 0, st), 0) := by
  cases f <;> simp [descend, h]

theorem headD_mem {S : List ℕ} (h : S ≠ []) : S.headD 0 ∈ S := by
  cases S with
  | nil => exact absurd rfl h
  | cons x xs => simp

theorem short_wit {S : List ℕ} {w : ℕ → Bool} (hl : S.length ≤ 1) (ha : S.any w = true) :
    w (S.headD 0) = true := by
  match S, hl, ha with
  | [x], _, ha => simpa using ha

/-- The two halves are non-empty and shorter. -/
theorem halves {S : List ℕ} (h : ¬ S.length ≤ 1) :
    1 ≤ (S.take (S.length / 2)).length ∧ (S.take (S.length / 2)).length + 1 ≤ S.length ∧
    1 ≤ (S.drop (S.length / 2)).length ∧ (S.drop (S.length / 2)).length + 1 ≤ S.length := by
  simp only [List.length_take, List.length_drop]
  omega

theorem descend_P (P : σ → Prop) (hq : Pres q P) :
    ∀ f st S, P st → P (descend q f st S).1.2
  | 0, st, S, h => by simpa [descend] using h
  | f + 1, st, S, h => by
    by_cases hl : S.length ≤ 1
    · rw [descend_short q _ st S hl]; exact h
    · rw [descend_succ q f st S hl]; exact descend_P P hq f _ _ (hq _ _ h)

/-- `descend` returns an element of a non-empty list, whatever the answers. -/
theorem descend_mem : ∀ f st (S : List ℕ), S ≠ [] → (descend q f st S).1.1 ∈ S
  | 0, st, S, h => by simpa [descend] using headD_mem h
  | f + 1, st, S, h => by
    by_cases hl : S.length ≤ 1
    · rw [descend_short q _ st S hl]; exact headD_mem h
    · rw [descend_succ q f st S hl]
      obtain ⟨h1, h2, h3, h4⟩ := halves hl
      split_ifs
      · exact List.mem_of_mem_take (descend_mem f _ _ (List.ne_nil_of_length_pos (by omega)))
      · exact List.mem_of_mem_drop (descend_mem f _ _ (List.ne_nil_of_length_pos (by omega)))

/-- With correct answers, `descend` returns a witness (fuel `≥ |S| − 1`). -/
theorem descend_wit (P : σ → Prop) (w : ℕ → Bool) (hq : Pres q P) (hT : Truth q P w) :
    ∀ f st (S : List ℕ), P st → S.any w = true → S.length ≤ f + 1 →
      w (descend q f st S).1.1 = true
  | 0, st, S, _, ha, hl => by simpa [descend] using short_wit (by omega) ha
  | f + 1, st, S, hP, ha, hl => by
    by_cases hs : S.length ≤ 1
    · rw [descend_short q _ st S hs]; exact short_wit hs ha
    · rw [descend_succ q f st S hs]
      obtain ⟨h1, h2, h3, h4⟩ := halves hs
      have ht := hT st (S.take (S.length / 2)) hP
      have hP1 := hq st (ind (S.take (S.length / 2))) hP
      split_ifs with hb
      · exact descend_wit P w hq hT f _ _ hP1 (by rw [← ht]; exact hb) (by omega)
      · have hd : (S.drop (S.length / 2)).any w = true := by
          have e : (S.take (S.length / 2) ++ S.drop (S.length / 2)).any w = true := by
            rw [List.take_append_drop]; exact ha
          rw [List.any_append] at e
          rw [ht] at hb
          simpa [hb] using e
        exact descend_wit P w hq hT f _ _ hP1 hd (by omega)

theorem amort_arith {N D c1 c2 Ψ0 Ψ1 Ψ2 : ℝ} {m s : ℕ} (hD : 0 ≤ D)
    (h1 : N * c1 + Ψ1 ≤ Ψ0 + D) (h2 : N * c2 + Ψ2 ≤ Ψ1 + D * ((m - 1 : ℕ) : ℝ))
    (hm : 1 ≤ m) (hms : m + 1 ≤ s) : N * (c1 + c2) + Ψ2 ≤ Ψ0 + D * ((s - 1 : ℕ) : ℝ) := by
  have : ((m - 1 : ℕ) : ℝ) + 1 ≤ ((s - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m - 1 + 1 ≤ s - 1)
  nlinarith [mul_le_mul_of_nonneg_left this hD]

/-- Amortised cost of `descend`: `D·(|S| − 1)`. -/
theorem descend_cost (P : σ → Prop) (Ψ : σ → ℝ) (N D : ℝ) (hA : Amort q P Ψ N D)
    (hD : 0 ≤ D) : ∀ f st (S : List ℕ), P st →
      N * ((descend q f st S).2 : ℝ) + Ψ (descend q f st S).1.2 ≤
        Ψ st + D * ((S.length - 1 : ℕ) : ℝ)
  | 0, st, S, _ => by simp [descend]; exact mul_nonneg hD (Nat.cast_nonneg _)
  | f + 1, st, S, hP => by
    by_cases hs : S.length ≤ 1
    · rw [descend_short q _ st S hs]; simp; exact mul_nonneg hD (Nat.cast_nonneg _)
    · rw [descend_succ q f st S hs]
      obtain ⟨h1, h2, h3, h4⟩ := halves hs
      obtain ⟨hP1, hc1⟩ := hA st (ind (S.take (S.length / 2))) hP
      push_cast
      split_ifs
      · exact amort_arith hD hc1 (descend_cost P Ψ N D hA hD f _ _ hP1) h1 h2
      · exact amort_arith hD hc1 (descend_cost P Ψ N D hA hD f _ _ hP1) h3 h4

/-! ### Listing all witnesses -/

theorem listW_zero (st : σ) (S : List ℕ) : listW q 0 st S = (([], st), 0) := by
  cases S <;> rfl

theorem listW_nil (f : ℕ) (st : σ) : listW q (f + 1) st [] = (([], st), 0) := rfl

theorem listW_false (f : ℕ) (st : σ) (S : List ℕ) (hS : S ≠ [])
    (hb : (q st (ind S)).1.1 = false) :
    listW q (f + 1) st S = (([], (q st (ind S)).1.2), (q st (ind S)).2) := by
  match S, hS with
  | x :: xs, _ => simp [listW, hb]

theorem listW_true (f : ℕ) (st : σ) (S : List ℕ) (hS : S ≠ [])
    (hb : (q st (ind S)).1.1 = true) :
    listW q (f + 1) st S =
      (((descend q S.length (q st (ind S)).1.2 S).1.1 ::
          (listW q f (descend q S.length (q st (ind S)).1.2 S).1.2
            (S.filter (fun y => y != (descend q S.length (q st (ind S)).1.2 S).1.1))).1.1,
        (listW q f (descend q S.length (q st (ind S)).1.2 S).1.2
            (S.filter (fun y => y != (descend q S.length (q st (ind S)).1.2 S).1.1))).1.2),
        (q st (ind S)).2 + (descend q S.length (q st (ind S)).1.2 S).2 +
          (listW q f (descend q S.length (q st (ind S)).1.2 S).1.2
            (S.filter (fun y => y != (descend q S.length (q st (ind S)).1.2 S).1.1))).2) := by
  match S, hS with
  | x :: xs, _ => simp [listW, hb]

theorem filter_ne_lt {S : List ℕ} {d : ℕ} (h : d ∈ S) :
    (S.filter (fun y => y != d)).length + 1 ≤ S.length := by
  have : (S.filter (fun y => y != d)).length < S.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨d, h, by simp⟩
  omega

theorem listW_P (P : σ → Prop) (hq : Pres q P) :
    ∀ f st (S : List ℕ), P st → P (listW q f st S).1.2
  | 0, st, S, h => by rw [listW_zero]; exact h
  | f + 1, st, S, h => by
    rcases eq_or_ne S [] with rfl | hS
    · exact h
    · cases hb : (q st (ind S)).1.1
      · rw [listW_false q f st S hS hb]; exact hq _ _ h
      · rw [listW_true q f st S hS hb]
        exact listW_P P hq f _ _ (descend_P q P hq _ _ _ (hq _ _ h))

/-- The rows found are in `S` (whatever the answers). -/
theorem listW_sub : ∀ f st (S : List ℕ), ∀ r ∈ (listW q f st S).1.1, r ∈ S
  | 0, st, S, r, h => by simp [listW_zero] at h
  | f + 1, st, S, r, h => by
    rcases eq_or_ne S [] with rfl | hS
    · simp [listW_nil] at h
    · cases hb : (q st (ind S)).1.1
      · rw [listW_false q f st S hS hb] at h; simp at h
      · rw [listW_true q f st S hS hb, List.mem_cons] at h
        rcases h with rfl | h
        · exact descend_mem q _ _ _ hS
        · exact (List.mem_filter.mp (listW_sub f _ _ r h)).1

/-- The rows found and the rows left are at most `|S|` together (whatever the answers). -/
theorem listW_len : ∀ f st (S : List ℕ),
    (listW q f st S).1.1.length + (S.filter (fun x => !(listW q f st S).1.1.contains x)).length ≤
      S.length
  | 0, st, S => by simp [listW_zero]
  | f + 1, st, S => by
    rcases eq_or_ne S [] with rfl | hS
    · simp [listW_nil]
    · cases hb : (q st (ind S)).1.1
      · rw [listW_false q f st S hS hb]; simp
      · rw [listW_true q f st S hS hb]
        generalize hd : descend q S.length (q st (ind S)).1.2 S = d
        have hm : d.1.1 ∈ S := hd ▸ descend_mem q _ _ _ hS
        have ih := listW_len f d.1.2 (S.filter (fun y => y != d.1.1))
        have e : S.filter (fun x => !(d.1.1 :: (listW q f d.1.2
              (S.filter (fun y => y != d.1.1))).1.1).contains x) =
            (S.filter (fun y => y != d.1.1)).filter
              (fun x => !(listW q f d.1.2 (S.filter (fun y => y != d.1.1))).1.1.contains x) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro a _
          simp only [List.contains_cons, bne]
          cases a == d.1.1 <;> simp
        rw [e, List.length_cons]
        have := filter_ne_lt hm
        omega

/-- With correct answers and enough fuel, `listW` finds exactly the witnesses in `S`. -/
theorem listW_correct (P : σ → Prop) (w : ℕ → Bool) (hq : Pres q P) (hT : Truth q P w) :
    ∀ f st (S : List ℕ), P st → S.length + 1 ≤ f →
      ∀ r, r ∈ (listW q f st S).1.1 ↔ r ∈ S ∧ w r = true
  | 0, st, S, _, hf, r => by omega
  | f + 1, st, S, hP, hf, r => by
    rcases eq_or_ne S [] with rfl | hS
    · simp [listW_nil]
    · have ht := hT st S hP
      cases hb : (q st (ind S)).1.1
      · rw [listW_false q f st S hS hb]
        rw [hb] at ht
        simp only [List.not_mem_nil, false_iff, not_and]
        intro hr hw
        have : S.any w = true := List.any_eq_true.mpr ⟨r, hr, hw⟩
        rw [← ht] at this; exact Bool.false_ne_true this
      · rw [listW_true q f st S hS hb]
        have hP1 := hq st (ind S) hP
        have hwd := descend_wit q P w hq hT S.length _ S hP1 (by rw [← ht, hb]) (by omega)
        generalize hd : descend q S.length (q st (ind S)).1.2 S = d at hwd
        have hm : d.1.1 ∈ S := hd ▸ descend_mem q _ _ _ hS
        have hPd : P d.1.2 := hd ▸ descend_P q P hq _ _ _ hP1
        have hl := filter_ne_lt hm
        rw [List.mem_cons, listW_correct P w hq hT f _ _ hPd (by omega) r, List.mem_filter]
        constructor
        · rintro (rfl | ⟨⟨h1, _⟩, h2⟩)
          · exact ⟨hm, hwd⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases e : r = d.1.1
          · exact Or.inl e
          · exact Or.inr ⟨⟨h1, by simpa using e⟩, h2⟩

/-- Amortised cost of `listW` on a list of length `≤ L`: `D·(1 + L·#found)` (any answers). -/
theorem listW_cost (P : σ → Prop) (Ψ : σ → ℝ) (N D : ℝ) (L : ℕ) (hA : Amort q P Ψ N D)
    (hD : 0 ≤ D) : ∀ f st (S : List ℕ), P st → S.length ≤ L →
      N * ((listW q f st S).2 : ℝ) + Ψ (listW q f st S).1.2 ≤
        Ψ st + D * (1 + L * ((listW q f st S).1.1.length : ℝ))
  | 0, st, S, _, _ => by simp [listW_zero]; exact hD
  | f + 1, st, S, hP, hL => by
    have hq : Pres q P := fun st u h => (hA st u h).1
    rcases eq_or_ne S [] with rfl | hS
    · simp [listW_nil]; exact hD
    · obtain ⟨hP1, hc1⟩ := hA st (ind S) hP
      cases hb : (q st (ind S)).1.1
      · rw [listW_false q f st S hS hb]; simp; linarith
      · rw [listW_true q f st S hS hb]
        have hdc := descend_cost q P Ψ N D hA hD S.length _ S hP1
        have hPd := descend_P q P hq S.length _ S hP1
        generalize descend q S.length (q st (ind S)).1.2 S = d at hdc hPd
        have ih := listW_cost P Ψ N D L hA hD f d.1.2 (S.filter (fun y => y != d.1.1)) hPd
          ((List.length_filter_le _ _).trans hL)
        generalize listW q f d.1.2 (S.filter (fun y => y != d.1.1)) = t at ih
        have hS1 : 1 ≤ S.length := List.length_pos_iff.mpr hS
        have : ((S.length - 1 : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (by omega : S.length - 1 + 1 ≤ L)
        simp only [List.length_cons]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left this hD]

end Search

end RangeLIS.Lower.Infer
