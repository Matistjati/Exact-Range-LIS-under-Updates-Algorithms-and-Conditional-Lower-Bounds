import RangeLIS.GapLay

/-!
# One insertion, one deletion, one search in the slots: values, moves, steps
-/

namespace RangeLIS.Gap

open Steps SqrtIndel

theorem half_pow (j : ℕ) : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega

theorem spread_spec {s j : ℕ} {t : Lay} (hg : Good s j t) (off i : ℕ) (y : ℤ) (hc : t.cnt + 1 ≤ 2 ^ j * (s - j)) :
    let R := spread s j (2 ^ j) off t.cnt i y t
    Good s j R.val.1 ∧ elems R.val.1 = (elems t).take i ++ y :: (elems t).drop i ∧ R.val.1.cnt = t.cnt + 1 ∧
      Turns off (slots s t) (slots s R.val.1) R.val.2 ∧ R.val.2.length = s * 2 ^ j ∧ pot s j R.val.1 = 0 ∧
      R.cost ≤ 16 * (s * 2 ^ j) := by
  intro R
  obtain ⟨a1, a2⟩ := flatLay_spec [] hg
  rw [List.append_nil] at a1
  obtain ⟨b1, b2⟩ := insL_spec y i (elems t)
  have hl : (elems t).length = t.cnt := hg.cnt_eq.symm
  have hL : ((elems t).take i ++ y :: (elems t).drop i).length = t.cnt + 1 := by simp; omega
  obtain ⟨c1, c2, -, c4, c5, c6⟩ := mkLay_spec (s := s) j (t.cnt + 1) _ hL.ge hc
  rw [← hL, List.take_length] at c2
  rw [hL] at c2
  obtain ⟨d1, d2⟩ := writeLay_spec off [] c1
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hc
    · exact h
  have hR : R = spread s j (2 ^ j) off t.cnt i y t := rfl
  simp only [spread, a1, b1] at hR
  rw [hR]
  simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, b1, d1, List.append_nil]
  refine ⟨c1, c2, c4, Turns.all (by rw [hg.length_slots, c1.length_slots]), by rw [length_wr, c1.length_slots], c5, ?_⟩
  have h1 : 2 ^ j * (s - j) ≤ s * 2 ^ j := by rw [Nat.mul_comm s]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ j ≤ s * 2 ^ j := Nat.le_mul_of_pos_left _ hs
  have h3 : (s + 4) * 2 ^ j = s * 2 ^ j + 4 * 2 ^ j := by ring
  omega

/-- **Insertion.** `2 s pot` pays for all moves but `(2 j + 1) s`. -/
theorem insLay_spec {s : ℕ} (y : ℤ) : ∀ {t : Lay} {j : ℕ} (off i : ℕ), Good s j t → i ≤ t.cnt →
    t.cnt + 1 ≤ 2 ^ j * (s - j) →
    let R := insLay s y j (2 ^ j) off i t
    Good s j R.val.1 ∧ elems R.val.1 = (elems t).take i ++ y :: (elems t).drop i ∧ R.val.1.cnt = t.cnt + 1 ∧
      Turns off (slots s t) (slots s R.val.1) R.val.2 ∧
      R.val.2.length + 2 * s * pot s j R.val.1 ≤ 2 * s * pot s j t + (2 * j + 1) * s ∧
      s ≤ R.val.2.length ∧ R.cost ≤ 16 * R.val.2.length + j
  | .leaf m xs, 0, off, i, hg, hi, hc => by
    intro R
    obtain ⟨b1, b2⟩ := insL_spec y i xs
    have hm : m = xs.length := hg.1
    have hc' : m + 1 ≤ s := by simpa [Lay.cnt] using hc
    have hL : (xs.take i ++ y :: xs.drop i).length = m + 1 := by simp; omega
    obtain ⟨d1, d2⟩ := leafS_spec (xs.take i ++ y :: xs.drop i) off s [] (by omega)
    have hR : R = insLay s y 0 (2 ^ 0) off i (.leaf m xs) := rfl
    simp only [insLay] at hR
    rw [hR]
    simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, b1, d1, d2, List.append_nil, length_wr, elems, slots,
      Lay.cnt, pot, length_leafCells (hL.le.trans hc')]
    refine ⟨⟨hL.symm, hc'⟩, trivial, trivial, Turns.all ?_, by omega, le_rfl, by omega⟩
    rw [length_leafCells (hL.le.trans hc'), length_leafCells (by omega)]
  | .node m l r, j + 1, off, i, hg, hi, hc => by
    intro R
    have hs : j + 1 < s := by
      by_contra h
      have : s - (j + 1) = 0 := by omega
      rw [this] at hc; omega
    have hm : m = l.cnt + r.cnt := hg.1
    have hc' : m + 1 ≤ 2 ^ (j + 1) * (s - (j + 1)) := hc
    have hp : 2 ^ j * (s - j) = 2 ^ j * (s - (j + 1)) + 2 ^ j := by
      rw [show s - j = s - (j + 1) + 1 by omega]; ring
    have hll := hg.2.2.1.cnt_eq
    have hlr := hg.2.2.2.cnt_eq
    -- the case in which everything below this node is spread
    have big : ∀ c : ℕ, 2 ^ j * (s - j) ≤ c → c - 2 ^ j * (s - (j + 1)) ≤ pot s (j + 1) (.node m l r) →
        let R := spread s (j + 1) (2 ^ (j + 1)) off m i y (.node m l r)
        Good s (j + 1) R.val.1 ∧ elems R.val.1 = (elems (.node m l r)).take i ++ y :: (elems (.node m l r)).drop i ∧
          R.val.1.cnt = m + 1 ∧ Turns off (slots s (.node m l r)) (slots s R.val.1) R.val.2 ∧
          R.val.2.length + 2 * s * pot s (j + 1) R.val.1 ≤ 2 * s * pot s (j + 1) (.node m l r) + (2 * (j + 1) + 1) * s ∧
          s ≤ R.val.2.length ∧ R.cost ≤ 16 * R.val.2.length + j := by
      intro c h1 h2 R
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := spread_spec hg off i y hc
      refine ⟨a1, a2, a3, a4, ?_, ?_, ?_⟩
      · rw [show R.val.2.length = s * 2 ^ (j + 1) from a5, show pot s (j + 1) R.val.1 = 0 from a6]
        have h3 : 2 * s * 2 ^ j ≤ 2 * s * pot s (j + 1) (.node m l r) := Nat.mul_le_mul_left _ (by omega)
        have h4 : s * 2 ^ (j + 1) = 2 * s * 2 ^ j := by ring
        omega
      · rw [show R.val.2.length = s * 2 ^ (j + 1) from a5]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      · rw [show R.val.2.length = s * 2 ^ (j + 1) from a5]
        exact (show R.cost ≤ _ from a7).trans (by omega)
    have hR : R = insLay s y (j + 1) (2 ^ (j + 1)) off i (.node m l r) := rfl
    simp only [insLay, half_pow, Nat.add_sub_cancel] at hR
    rw [hR]
    have hpot : pot s (j + 1) (.node m l r) =
      (l.cnt - 2 ^ j * (s - (j + 1))) + (r.cnt - 2 ^ j * (s - (j + 1))) + pot s j l + pot s j r := rfl
    by_cases h1 : i ≤ l.cnt
    · by_cases h2 : l.cnt < 2 ^ j * (s - j)
      · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := insLay_spec y off i hg.2.2.1 h1 h2
        simp only [h1, h2, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        refine ⟨⟨by rw [a3]; omega, hc', a1, hg.2.2.2⟩, ?_, rfl, ?_, ?_, a6, by omega⟩
        · rw [elems, elems, a2, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
          simp
        · exact a4.left _
        · simp only [pot, a3]
          have h5 : 2 * s * (l.cnt + 1 - 2 ^ j * (s - (j + 1))) ≤ 2 * s * (l.cnt - 2 ^ j * (s - (j + 1))) + 2 * s := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          simp only [Nat.mul_add, Nat.add_mul] at a5 h5 ⊢
          omega
      · simp only [h1, h2, if_true, if_false, val_bind, cost_bind, cost_tick]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := big l.cnt (by omega) (by omega)
        exact ⟨a1, a2, a3, a4, a5, a6, by omega⟩
    · by_cases h2 : r.cnt < 2 ^ j * (s - j)
      · have hi' : i ≤ m := hi
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := insLay_spec y (off + s * 2 ^ j) (i - l.cnt) hg.2.2.2 (by omega) h2
        simp only [h1, h2, if_true, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
        refine ⟨⟨by rw [a3]; omega, hc', hg.2.2.1, a1⟩, ?_, rfl, ?_, ?_, a6, by omega⟩
        · rw [elems, elems, a2, List.take_append, List.drop_append, List.take_of_length_le (l := elems l) (by omega),
            List.drop_eq_nil_of_le (as := elems l) (by omega), hll]
          simp
        · refine Turns.right _ ?_
          rwa [hg.2.2.1.length_slots]
        · simp only [pot, a3]
          have h5 : 2 * s * (r.cnt + 1 - 2 ^ j * (s - (j + 1))) ≤ 2 * s * (r.cnt - 2 ^ j * (s - (j + 1))) + 2 * s := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          simp only [Nat.mul_add, Nat.add_mul] at a5 h5 ⊢
          omega
      · simp only [h1, h2, if_false, val_bind, cost_bind, cost_tick]
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := big r.cnt (by omega) (by omega)
        exact ⟨a1, a2, a3, a4, a5, a6, by omega⟩
  | .leaf .., j + 1, _, _, h, _, _ => h.elim
  | .node .., 0, _, _, h, _, _ => h.elim

/-- **Deletion.** The slots of one leaf change. -/
theorem delLay_spec {s : ℕ} : ∀ {t : Lay} {j : ℕ} (off i : ℕ), Good s j t → i < t.cnt →
    let R := delLay s (2 ^ j) off i t
    Good s j R.val.1 ∧ elems R.val.1 = (elems t).take i ++ (elems t).drop (i + 1) ∧ R.val.1.cnt = t.cnt - 1 ∧
      Turns off (slots s t) (slots s R.val.1) R.val.2 ∧ pot s j R.val.1 ≤ pot s j t ∧
      R.val.2.length = s ∧ R.cost ≤ 6 * s + j
  | .leaf m xs, 0, off, i, hg, hi => by
    intro R
    have hm : m = xs.length := hg.1
    have hi' : i < m := hi
    have hms : m ≤ s := hg.2
    obtain ⟨z, b1, -, b2⟩ := delL_spec i xs (by omega)
    have hL : (xs.take i ++ xs.drop (i + 1)).length = m - 1 := by simp; omega
    obtain ⟨d1, d2⟩ := leafS_spec (xs.take i ++ xs.drop (i + 1)) off s [] (by omega)
    have hR : R = delLay s (2 ^ 0) off i (.leaf m xs) := rfl
    simp only [delLay] at hR
    rw [hR]
    simp only [val_bind, val_pure, cost_bind, cost_tick, cost_pure, b1, d1, d2, List.append_nil, length_wr, elems, slots,
      Lay.cnt, pot, length_leafCells (show (xs.take i ++ xs.drop (i + 1)).length ≤ s by omega)]
    refine ⟨⟨hL.symm, by omega⟩, trivial, trivial, Turns.all ?_, le_rfl, trivial, by omega⟩
    rw [length_leafCells (by omega), length_leafCells (by omega)]
  | .node m l r, j + 1, off, i, hg, hi => by
    intro R
    have hm : m = l.cnt + r.cnt := hg.1
    have hi' : i < m := hi
    have hcap := hg.2.1
    have hll := hg.2.2.1.cnt_eq
    have hR : R = delLay s (2 ^ (j + 1)) off i (.node m l r) := rfl
    simp only [delLay, half_pow] at hR
    rw [hR]
    by_cases h1 : i < l.cnt
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := delLay_spec off i hg.2.2.1 h1
      simp only [h1, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨by rw [a3]; omega, by omega, a1, hg.2.2.2⟩, ?_, rfl, a4.left _, ?_, a6, by omega⟩
      · rw [elems, elems, a2, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
        simp
      · simp only [pot, a3]; omega
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := delLay_spec (off + s * 2 ^ j) (i - l.cnt) hg.2.2.2 (by omega)
      simp only [h1, if_false, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨⟨by rw [a3]; omega, by omega, hg.2.2.1, a1⟩, ?_, rfl, ?_, ?_, a6, by omega⟩
      · rw [elems, elems, a2, List.take_append, List.drop_append, List.take_of_length_le (l := elems l) (by omega),
          List.drop_eq_nil_of_le (as := elems l) (by omega), ← hll, show i + 1 - l.cnt = i - l.cnt + 1 by omega]
        simp
      · refine Turns.right _ ?_
        rwa [hg.2.2.1.length_slots]
      · simp only [pot, a3]; omega
  | .leaf .., j + 1, _, _, h, _ => h.elim
  | .node .., 0, _, _, h, _ => h.elim

/-- **Search.** The slot found has the element, and `i` elements lie before it. -/
theorem findLay_spec {s : ℕ} : ∀ {t : Lay} {j : ℕ} (off i : ℕ), Good s j t → i < t.cnt →
    (∃ A x B, slots s t = A ++ some x :: B ∧ vals A = (elems t).take i ∧ (findLay s (2 ^ j) off i t).val = off + A.length) ∧
      (findLay s (2 ^ j) off i t).cost ≤ j + 1
  | .leaf m xs, 0, off, i, hg, hi => by
    have hi' : i < xs.length := hg.1 ▸ hi
    refine ⟨⟨(xs.take i).map some, xs[i], (xs.drop (i + 1)).map some ++ List.replicate (s - xs.length) none, ?_, ?_, ?_⟩, ?_⟩
    · rw [slots, leafCells]
      have e : xs.take i ++ xs[i] :: xs.drop (i + 1) = xs := by
        rw [← List.drop_eq_getElem_cons hi', List.take_append_drop]
      calc _ = (xs.take i ++ xs[i] :: xs.drop (i + 1)).map some ++ List.replicate (s - xs.length) none := by rw [e]
        _ = _ := by rw [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    · rw [vals_map_some]; rfl
    · simp [findLay]; omega
    · simp [findLay]
  | .node m l r, j + 1, off, i, hg, hi => by
    have hm : m = l.cnt + r.cnt := hg.1
    have hi' : i < m := hi
    have hll := hg.2.2.1.cnt_eq
    simp only [findLay, half_pow]
    by_cases h1 : i < l.cnt
    · obtain ⟨⟨A, x, B, a1, a2, a3⟩, a4⟩ := findLay_spec off i hg.2.2.1 h1
      simp only [h1, if_true, val_bind, cost_bind, cost_tick]
      refine ⟨⟨A, x, B ++ slots s r, by rw [slots, a1]; simp, ?_, a3⟩, by omega⟩
      rw [a2, elems, List.take_append_of_le_length (by omega)]
    · obtain ⟨⟨A, x, B, a1, a2, a3⟩, a4⟩ := findLay_spec (off + s * 2 ^ j) (i - l.cnt) hg.2.2.2 (by omega)
      simp only [h1, if_false, val_bind, cost_bind, cost_tick]
      refine ⟨⟨slots s l ++ A, x, B, by rw [slots, a1]; simp, ?_, ?_⟩, by omega⟩
      · rw [vals_append, vals_slots, a2, elems, List.take_append, List.take_of_length_le (l := elems l) (by omega), hll]
      · rw [a3, List.length_append, hg.2.2.1.length_slots]; omega
  | .leaf .., j + 1, _, _, h, _ => h.elim
  | .node .., 0, _, _, h, _ => h.elim

end RangeLIS.Gap
