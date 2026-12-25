import RangeLIS.StaticDefs
import RangeLIS.BSearch
import RangeLIS.Transpose

/-!
# Sorting, the points of an array, the merge-sort tree

Blueprint: `BLUEPRINT_2.md` §K6. Proof package **E** (independent of the product).
-/

namespace RangeLIS

/-- K6a. `msort` permutes (any fuel). -/
theorem msort_perm {α : Type} (le : α → α → Bool) (fuel : ℕ) (L : List α) :
    (msort le fuel L).1.Perm L := by
  induction fuel generalizing L with
  | zero => simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs
    · exact List.Perm.refl _
    · refine (List.merge_perm_append le).trans ?_
      refine ((ih _).append (ih _)).trans ?_
      rw [List.take_append_drop]

/-- K6b. With enough fuel the points come out sorted by key. -/
theorem msort_keyLe_pairwise (fuel : ℕ) (L : List Pt) (hf : L.length ≤ fuel) :
    (msort keyLe fuel L).1.Pairwise (fun p q => key p ≤ key q) := by
  suffices h : (msort keyLe fuel L).1.Pairwise (fun p q => keyLe p q = true) from
    h.imp (fun h' => by simpa [keyLe] using h')
  induction fuel generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs with h1
    · match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [keyLe, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · intro a b
        simp only [keyLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
      · exact ih _ (by simp; omega)
      · exact ih _ (by simp; omega)

/-- `sPts` with an offset: the point list of a suffix starting at grid position `k`. -/
theorem zipIdx_filterMap_eq (a : Arr) (k : ℕ) :
    (a.zipIdx k).filterMap (fun x => x.1.map (fun v => (x.2, v))) =
      (List.range' k a.length).filterMap (fun i => (get a (i - k)).map (fun v => (i, v))) := by
  induction a generalizing k with
  | nil => simp
  | cons x a ih =>
    rw [List.zipIdx_cons, List.length_cons, List.range'_succ, List.filterMap_cons,
      List.filterMap_cons, ih (k + 1)]
    have hx : get (x :: a) (k - k) = x := by simp [get]
    have htail : (List.range' (k + 1) a.length).filterMap
          (fun i => (get a (i - (k + 1))).map (fun v => (i, v))) =
        (List.range' (k + 1) a.length).filterMap
          (fun i => (get (x :: a) (i - k)).map (fun v => (i, v))) := by
      apply List.filterMap_congr
      intro i hi
      rw [List.mem_range'_1] at hi
      have : i - k = (i - (k + 1)) + 1 := by omega
      rw [this]; simp [get]
    rw [htail, hx]

/-- K6c. `sPts` lists the present points of the whole array, as the specification's `pts`. -/
theorem sPts_eq (a : Arr) : (sPts a).1 = pts a 0 (a.length - 1) := by
  rcases a with _ | ⟨x, a⟩
  · rfl
  · unfold sPts pts
    simp only
    rw [zipIdx_filterMap_eq]
    simp

/-- K6d. The values returned by `mtBuild` are the values of the points, sorted. -/
theorem mtBuild_vals (fuel : ℕ) (P : List (ℕ × ℕ)) (hf : P.length ≤ fuel) :
    (mtBuild fuel P).1.2.Pairwise (· ≤ ·) ∧ (mtBuild fuel P).1.2.Perm (P.map Prod.snd) := by
  induction fuel generalizing P with
  | zero =>
    have : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [mtBuild]
  | succ f ih =>
    match P, hf with
    | [], _ => simp [mtBuild]
    | [p], _ => simp [mtBuild]
    | p :: q :: rest, hf =>
      have hl : rest.length + 2 ≤ f + 1 := by simpa using hf
      unfold mtBuild
      simp only
      obtain ⟨h1, h2⟩ := ih ((p :: q :: rest).take ((p :: q :: rest).length / 2))
        (by simp only [List.length_take, List.length_cons]; omega)
      obtain ⟨h3, h4⟩ := ih ((p :: q :: rest).drop ((p :: q :: rest).length / 2))
        (by simp only [List.length_drop, List.length_cons]; omega)
      refine ⟨?_, ?_⟩
      · have := List.pairwise_merge (le := fun x y : ℕ => decide (x ≤ y))
          (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
          (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
          _ _ (h1.imp (fun h => by simpa using h)) (h3.imp (fun h => by simpa using h))
        exact this.imp (fun h => by simpa using h)
      · refine (List.merge_perm_append _).trans ?_
        refine (h2.append h4).trans ?_
        rw [← List.map_append, List.take_append_drop]

theorem getD_eq_getElem' {l : List ℕ} {i d : ℕ} (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- A count by a threshold `b` (everything from `b` on passes, nothing before). -/
theorem filter_len_of_threshold (rv : List ℕ) (t b : ℕ) (hb : b ≤ rv.length)
    (hlo : ∀ i, i < b → ¬ t < rv.getD i 0) (hhi : ∀ i, b ≤ i → i < rv.length → t < rv.getD i 0) :
    (rv.filter (fun v => decide (t < v))).length = rv.length - b := by
  induction rv generalizing b with
  | nil => simp
  | cons x xs ih =>
    rcases b with _ | b
    · rw [List.filter_eq_self.2]
      · simp
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have := hhi i (Nat.zero_le _) hi
        rw [getD_eq_getElem' hi] at this
        simpa using this
    · have hx : ¬ t < x := by simpa using hlo 0 (by omega)
      rw [List.filter_cons_of_neg (by simpa using hx), ih b (by simp at hb; omega)]
      · simp
      · intro i hi; simpa using hlo (i + 1) (by omega)
      · intro i h1 h2; simpa using hhi (i + 1) (by omega) (by simp; omega)

/-- The binary search of `mtQuery` counts the values above `t` in a sorted list. -/
theorem bsearch_count (rv : List ℕ) (hs : rv.Pairwise (· ≤ ·)) (t : ℕ) :
    rv.length - (bsearch (fun i => decide (t < rv.getD i 0)) 0 rv.length).1 =
      (rv.filter (fun v => decide (t < v))).length := by
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y < rv.length →
      decide (t < rv.getD x 0) = true → decide (t < rv.getD y 0) = true := by
    intro x y _ hxy hy hx
    simp only [decide_eq_true_eq] at hx ⊢
    rw [getD_eq_getElem' (by omega)] at hx
    rw [getD_eq_getElem' hy]
    rcases Nat.lt_or_ge x y with h | h
    · exact lt_of_lt_of_le hx (List.pairwise_iff_getElem.1 hs x y (by omega) hy h)
    · have : x = y := by omega
      subst this; exact hx
  obtain ⟨_, h2, h3, h4⟩ := bsearch_spec (fun i => decide (t < rv.getD i 0)) (Nat.zero_le _) hmono
  set b := (bsearch (fun i => decide (t < rv.getD i 0)) 0 rv.length).1
  rw [filter_len_of_threshold rv t b h2]
  · intro i hi; simpa using h4 i (Nat.zero_le _) hi
  · intro i hbi hi
    have hb : b < rv.length := by omega
    have := hmono b i (Nat.zero_le _) hbi hi (h3 hb)
    simpa using this

/-- The same on the array that the tree stores. -/
theorem bsearch_count_arr (rv : List ℕ) (hs : rv.Pairwise (· ≤ ·)) (t : ℕ) :
    rv.toArray.size - (bsearch (fun i => decide (t < rv.toArray.getD i 0)) 0 rv.toArray.size).1 =
      (rv.filter (fun v => decide (t < v))).length := by
  have h : (fun i => decide (t < rv.toArray.getD i 0)) = (fun i => decide (t < rv.getD i 0)) := by
    funext i
    simp only [Array.getD, List.size_toArray, List.getElem_toArray, List.getD_eq_getElem?_getD]
    split_ifs with hi
    · simp [List.getElem?_eq_getElem hi]
    · simp [List.getElem?_eq_none (by omega : rv.length ≤ i)]
  rw [h, List.size_toArray]
  exact bsearch_count rv hs t

/-- K6e (`mtQuery_spec`). The tree counts the points with `row > l` and `value > t`. -/
theorem mtQuery_spec (fuel : ℕ) (P : List (ℕ × ℕ)) (hP : (P.map Prod.fst).Pairwise (· < ·))
    (hf : P.length ≤ fuel) (l t : ℕ) :
    (mtQuery (mtBuild fuel P).1.1 l t).1 =
      (P.filter (fun p => decide (l < p.1) && decide (t < p.2))).length := by
  induction fuel generalizing P with
  | zero =>
    have : P = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [mtBuild, mtQuery]
  | succ f ih =>
    match P, hf, hP with
    | [], _, _ => simp [mtBuild, mtQuery]
    | [p], _, _ =>
      simp only [mtBuild, mtQuery, List.filter_cons, List.filter_nil]
      by_cases h : l < p.1 ∧ t < p.2 <;> simp [h]
    | p :: q :: rest, hf, hP =>
      simp only [mtBuild, mtQuery]
      set P := p :: q :: rest with hPdef
      have hsplit : P = P.take (P.length / 2) ++ P.drop (P.length / 2) :=
        (List.take_append_drop _ _).symm
      set Pl := P.take (P.length / 2)
      set Pr := P.drop (P.length / 2)
      have hlen : P.length = rest.length + 2 := by simp [hPdef]
      have hPr : Pr ≠ [] := by
        intro h; have := congrArg List.length h; simp [Pr] at this; omega
      have hP' := hP
      rw [hsplit, List.map_append, List.pairwise_append] at hP'
      obtain ⟨hPl, hPr', hcross⟩ := hP'
      have ihl := ih Pl hPl (by simp [Pl]; omega)
      have ihr := ih Pr hPr' (by simp [Pr]; omega)
      obtain ⟨x0, Pr0, hPr0⟩ := List.exists_cons_of_ne_nil hPr
      have hsp : ((Pr.head?.map Prod.fst).getD 0) = x0.1 := by rw [hPr0]; rfl
      -- rows of `Pr` are `≥ x0.1`, rows of `Pl` are `< x0.1`
      have hrowR : ∀ y ∈ Pr, x0.1 ≤ y.1 := by
        intro y hy
        rw [hPr0] at hy hPr'
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · simp only [List.map_cons, List.pairwise_cons] at hPr'
          exact le_of_lt (hPr'.1 _ (List.mem_map_of_mem hy))
      have hrowL : ∀ y ∈ Pl, y.1 < x0.1 := by
        intro y hy
        exact hcross _ (List.mem_map_of_mem hy) _
          (List.mem_map_of_mem (by rw [hPr0]; exact List.mem_cons_self))
      have hcount : (P.filter (fun p => decide (l < p.1) && decide (t < p.2))).length =
          (Pl.filter (fun p => decide (l < p.1) && decide (t < p.2))).length +
          (Pr.filter (fun p => decide (l < p.1) && decide (t < p.2))).length := by
        conv_lhs => rw [hsplit]
        rw [List.filter_append, List.length_append]
      rw [hcount, hsp]
      split_ifs with hl
      · simp only
        rw [ihl, bsearch_count_arr _ (mtBuild_vals f Pr (by simp [Pr]; omega)).1]
        have hperm := (mtBuild_vals f Pr (by simp [Pr]; omega)).2
        rw [(hperm.filter _).length_eq, List.filter_map, List.length_map]
        have : (Pr.filter (fun p => decide (l < p.1) && decide (t < p.2))) =
            Pr.filter ((fun v => decide (t < v)) ∘ Prod.snd) := by
          apply List.filter_congr
          intro y hy
          have := hrowR y hy
          simp only [Function.comp]
          by_cases ht : t < y.2 <;> simp [ht]; omega
        rw [this]; omega
      · simp only
        rw [ihr]
        have : (Pl.filter (fun p => decide (l < p.1) && decide (t < p.2))) = [] := by
          apply List.filter_eq_nil_iff.2
          intro y hy
          have := hrowL y hy
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
          intro h; omega
        rw [this]; simp

end RangeLIS
