import RangeLIS.TreeAlgStoreX

/-!
# The point tree of a kernel: changing a death, and the crossing rows

Proofs.
* `delX_spec`, `insX_spec`, `moveX_spec`: taking a point out, putting one in, changing the death of one row; each is
  one path of the halving tree with one operation on a search tree per level, so `O(log² n)` steps.
* `crossX_spec`: the rows `s ≤ K < φ s`, in increasing order. A node is opened only if it has a point with death
  `> K` and a row `≤ K`; then it has a reported row, or its interval contains the rows `K` and `K + 1`. There is at
  most one node of the second kind on each level, so `O(log² n)` steps for each reported row and `O(log² n)` more.
-/

namespace RangeLIS.TreeAlg

namespace Store

open Steps SqrtAlg DynLIS

/-! ### Taking a point out -/

theorem delX_spec {M n s d' : ℕ} {φ : ℕ → ℕ} (hd' : d' ≤ s) (hφ : s < φ s) : ∀ {t : XT} {lo len : ℕ} (d : ℕ),
    XOK M φ t lo len → lo ≤ s → s < lo + len → lo + len ≤ M → len ≤ n → len ≤ 2 ^ d →
    XOK M (Function.update φ s d') (delX M s (φ s) t lo len).val lo len ∧
      (delX M s (φ s) t lo len).cost ≤ d * (3 * lgn n + 8) + 1
  | .nil, lo, len, d, h, h1, h2, _, _, _ => by
    have := h s h1 h2
    omega
  | .leaf y, lo, len, d, h, h1, h2, _, _, _ => by
    obtain ⟨rfl, -, -⟩ := h
    refine ⟨fun s' h3 h4 => ?_, by simp [delX]⟩
    obtain rfl : s' = s := by omega
    rw [Function.update_self]; exact hd'
  | .node ys l r, lo, len, d, h, h1, h2, hM, hn, hd => by
    obtain ⟨h3, hv, hm, hl, hr⟩ := h
    have hm : Nums M φ ys lo len := hm
    obtain _ | d := d
    · simp at hd; omega
    rw [pow_succ] at hd
    obtain ⟨e1, e2, e3⟩ := erase_spec (n := n) hv ((hm.size_le hv).trans hn) (code M (φ s) s)
    have hm' : Nums M (Function.update φ s d') (eraseS (code M (φ s) s) ys).val lo len := by
      intro z
      rw [e2, Finset.mem_erase, hm z]
      constructor
      · rintro ⟨a, s', b, c, e, f⟩
        have : s' ≠ s := by rintro rfl; exact a f
        exact ⟨s', b, c, by rwa [Function.update_of_ne this], by rwa [Function.update_of_ne this]⟩
      · rintro ⟨s', b, c, e, f⟩
        have : s' ≠ s := by rintro rfl; rw [Function.update_self] at e; omega
        rw [Function.update_of_ne this] at e f
        refine ⟨?_, s', b, c, e, f⟩
        rw [f]
        exact fun g => this (code_inj (by omega) (by omega) g)
    simp only [delX, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, Nat.add_mul, Nat.one_mul]
    by_cases hc : s < lo + len / 2
    · obtain ⟨a1, a2⟩ := delX_spec (n := n) hd' hφ d hl h1 hc (by omega) (by omega) (by omega)
      simp only [hc, ↓reduceIte]
      refine ⟨⟨h3, e1, hm', a1, XOK_congr' hr fun s' b _ => Or.inl ?_⟩, by omega⟩
      rw [Function.update_of_ne (by omega)]
    · obtain ⟨a1, a2⟩ := delX_spec (n := n) (lo := lo + len / 2) (len := len - len / 2) hd' hφ d hr (by omega)
        (by omega) (by omega) (by omega) (by omega)
      simp only [hc, ↓reduceIte]
      refine ⟨⟨h3, e1, hm', XOK_congr' hl fun s' _ b => Or.inl ?_, a1⟩, by omega⟩
      rw [Function.update_of_ne (by omega)]

/-! ### Putting a point in -/

/-- The parts of a tree over at least two rows. -/
theorem parts_ok {M : ℕ} {φ : ℕ → ℕ} {t : XT} {lo len : ℕ} (h : XOK M φ t lo len) (h2 : 2 ≤ len) :
    Ordnode.Valid t.parts.1 ∧ Nums M φ t.parts.1 lo len ∧ XOK M φ t.parts.2.1 lo (len / 2) ∧
      XOK M φ t.parts.2.2 (lo + len / 2) (len - len / 2) := by
  cases t with
  | nil =>
    refine ⟨Ordnode.valid_nil, fun z => ?_, fun s a b => h s a (by omega), fun s a b => h s (by omega) (by omega)⟩
    simp only [XT.parts, tset_nil, Finset.notMem_empty, false_iff]
    rintro ⟨s, a, b, c, -⟩
    have := h s a b
    omega
  | leaf y => have := h.1; omega
  | node ys l r => exact h.2

theorem insX_spec {M n s d' : ℕ} {φ : ℕ → ℕ} (hd' : s < d') (hφ : φ s ≤ s) : ∀ (d : ℕ) {t : XT} {lo len : ℕ},
    XOK M φ t lo len → lo ≤ s → s < lo + len → lo + len ≤ M → len ≤ n → len ≤ 2 ^ d →
    XOK M (Function.update φ s d') (insX M s d' t lo len).val lo len ∧
      (insX M s d' t lo len).cost ≤ d * (3 * lgn n + 7) + 1 := by
  intro d
  induction d with
  | zero =>
    intro t lo len h h1 h2 hM hn hd
    rw [pow_zero] at hd
    obtain rfl : len = 1 := by omega
    obtain rfl : s = lo := by omega
    rw [insX]
    exact ⟨⟨rfl, by rw [Function.update_self], hd'⟩, by simp⟩
  | succ d ih =>
    intro t lo len h h1 h2 hM hn hd
    by_cases h3 : len ≤ 1
    · obtain rfl : len = 1 := by omega
      obtain rfl : s = lo := by omega
      rw [insX]
      exact ⟨⟨rfl, by rw [Function.update_self], hd'⟩, by simp⟩
    obtain ⟨hv, hm, hl, hr⟩ := parts_ok h (by omega)
    rw [pow_succ] at hd
    obtain ⟨e1, e2, e3⟩ := insert_spec (n := n) hv ((hm.size_le hv).trans hn) (code M d' s)
    have hm' : Nums M (Function.update φ s d') (insertS (code M d' s) t.parts.1).val lo len := by
      intro z
      rw [e2, Finset.mem_insert, hm z]
      constructor
      · rintro (a | ⟨s', b, c, e, f⟩)
        · exact ⟨s, h1, h2, by rw [Function.update_self]; exact hd', by rw [Function.update_self]; exact a⟩
        · have : s' ≠ s := by rintro rfl; omega
          exact ⟨s', b, c, by rwa [Function.update_of_ne this], by rwa [Function.update_of_ne this]⟩
      · rintro ⟨s', b, c, e, f⟩
        by_cases this : s' = s
        · subst this
          rw [Function.update_self] at f
          exact Or.inl f
        · rw [Function.update_of_ne this] at e f
          exact Or.inr ⟨s', b, c, e, f⟩
    rw [insX]
    simp only [h3, ↓reduceDIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure, Nat.add_mul,
      Nat.one_mul]
    by_cases hc : s < lo + len / 2
    · obtain ⟨a1, a2⟩ := ih hl h1 hc (by omega) (by omega) (by omega)
      simp only [hc, ↓reduceIte]
      refine ⟨⟨by omega, e1, hm', a1, XOK_congr' hr fun s' b _ => Or.inl ?_⟩, by omega⟩
      rw [Function.update_of_ne (by omega)]
    · obtain ⟨a1, a2⟩ := ih (lo := lo + len / 2) (len := len - len / 2) hr (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [hc, ↓reduceIte]
      refine ⟨⟨by omega, e1, hm', XOK_congr' hl fun s' _ b => Or.inl ?_, a1⟩, by omega⟩
      rw [Function.update_of_ne (by omega)]

/-! ### The crossing rows -/

/-- The rows `s ≤ K < φ s` of an interval, with their deaths. -/
def crossL (K : ℕ) (φ : ℕ → ℕ) (lo len : ℕ) : List (ℕ × ℕ) :=
  ((List.range' lo len).filter (fun s => decide (s ≤ K ∧ K < φ s))).map (fun s => (s, φ s))

theorem crossL_half (K : ℕ) (φ : ℕ → ℕ) (lo len : ℕ) :
    crossL K φ lo len = crossL K φ lo (len / 2) ++ crossL K φ (lo + len / 2) (len - len / 2) := by
  unfold crossL
  rw [← List.map_append, ← List.filter_append, List.range'_append_1, Nat.add_sub_cancel' (Nat.div_le_self _ _)]

theorem crossL_nil {K : ℕ} {φ : ℕ → ℕ} {lo len : ℕ} (h : ∀ s, lo ≤ s → s < lo + len → s ≤ K → φ s ≤ K) :
    crossL K φ lo len = [] := by
  unfold crossL
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro s hs
  rw [List.mem_range'_1] at hs
  have := h s hs.1 hs.2
  simp only [decide_eq_true_eq]
  omega

theorem crossL_pos {K : ℕ} {φ : ℕ → ℕ} {lo len s : ℕ} (h1 : lo ≤ s) (h2 : s < lo + len) (h3 : s ≤ K) (h4 : K < φ s) :
    1 ≤ (crossL K φ lo len).length := by
  refine List.length_pos_of_mem (a := (s, φ s)) (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩)
  · exact List.mem_range'_1.2 ⟨h1, h2⟩
  · simp only [decide_eq_true_eq]; exact ⟨h3, h4⟩

/-- `1` if the interval contains the rows `K` and `K + 1`. -/
def strad (K lo len : ℕ) : ℕ := if lo ≤ K ∧ K + 1 < lo + len then 1 else 0

theorem strad_half (K lo len : ℕ) : strad K lo (len / 2) + strad K (lo + len / 2) (len - len / 2) ≤ strad K lo len := by
  unfold strad
  split_ifs <;> omega

/-- The cost of an opened node, from the costs of its children. -/
theorem cross_arith {B d x y w a b : ℕ} (hw : 1 ≤ w) (hxy : x + y ≤ w) (ha : a ≤ B * (1 + 2 * d * x))
    (hb : b ≤ B * (1 + 2 * d * y)) : B + (b + a) ≤ B * (1 + 2 * (d + 1) * w) := by
  have h1 : B * (1 + 2 * d * x) + B * (1 + 2 * d * y) = 2 * B + 2 * B * d * (x + y) := by ring
  have h2 : B * (1 + 2 * (d + 1) * w) = B + 2 * B * w + 2 * B * d * w := by ring
  have h3 : 2 * B * d * (x + y) ≤ 2 * B * d * w := Nat.mul_le_mul_left _ hxy
  have h4 : 2 * B * 1 ≤ 2 * B * w := Nat.mul_le_mul_left _ hw
  omega

theorem crossX_aux {M n K : ℕ} {φ : ℕ → ℕ} : ∀ {t : XT} {lo len : ℕ} (d : ℕ) (acc : List (ℕ × ℕ)),
    XOK M φ t lo len → lo + len ≤ M → len ≤ n → len ≤ 2 ^ d →
    (crossX M K t lo len acc).val = crossL K φ lo len ++ acc ∧
      (crossX M K t lo len acc).cost ≤
        (3 * lgn n + 8) * (1 + 2 * d * ((crossL K φ lo len).length + strad K lo len))
  | .nil, lo, len, d, acc, h, _, _, _ => by
    refine ⟨?_, ?_⟩
    · rw [crossL_nil fun s h1 h2 h3 => (h s h1 h2).trans h3]; rfl
    · simp only [crossX, cost_bind, cost_tick, cost_pure]
      exact Nat.mul_pos (by omega) (by omega)
  | .leaf y, lo, len, d, acc, h, _, _, _ => by
    obtain ⟨rfl, h2, h3⟩ := h
    refine ⟨?_, ?_⟩
    · simp only [crossX, val_bind, val_pure, crossL, List.range'_one, List.filter_cons, List.filter_nil, ← h2,
        decide_eq_true_eq]
      split_ifs <;> simp
    · simp only [crossX, cost_bind, cost_tick, cost_pure]
      exact Nat.mul_pos (by omega) (by omega)
  | .node ys l r, lo, len, d, acc, h, hM, hn, hd => by
    obtain ⟨a1, a2⟩ := countAll_spec (n := n) (b := K) h hM hn
    obtain ⟨h2, -, -, hl, hr⟩ := h
    obtain _ | d := d
    · simp at hd; omega
    rw [pow_succ] at hd
    have hB : 3 * lgn n + 8 ≤ (3 * lgn n + 8) * (1 + 2 * (d + 1) * ((crossL K φ lo len).length + strad K lo len)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    simp only [crossX, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases hc : K < lo
    · simp only [hc, ↓reduceIte]
      exact ⟨by rw [crossL_nil fun s h1 _ h3 => by omega]; rfl, by omega⟩
    simp only [hc, ↓reduceIte]
    by_cases h0 : (countAll M K (.node ys l r)).val = 0
    · simp only [h0, ↓reduceIte]
      rw [a1, cnt_eq_zero] at h0
      refine ⟨?_, by omega⟩
      rw [crossL_nil fun s h1 h4 h3 => ?_]
      · rfl
      · have := h0 s h1 h4; omega
    · simp only [h0, ↓reduceIte]
      obtain ⟨b1, b2⟩ := crossX_aux (n := n) (K := K) (lo := lo + len / 2) (len := len - len / 2) d acc hr (by omega)
        (by omega) (by omega)
      obtain ⟨c1, c2⟩ := crossX_aux (n := n) (K := K) (lo := lo) (len := len / 2) d
        (crossX M K r (lo + len / 2) (len - len / 2) acc).val hl (by omega) (by omega) (by omega)
      refine ⟨by rw [c1, b1, crossL_half K φ lo len, List.append_assoc], ?_⟩
      have hw : 1 ≤ (crossL K φ lo len).length + strad K lo len := by
        rw [a1, cnt_eq_zero] at h0
        push Not at h0
        obtain ⟨s, h3, h4, h5, h6⟩ := h0
        by_cases h7 : s ≤ K
        · have := crossL_pos h3 h4 h7 h6; omega
        · have : strad K lo len = 1 := ite_eq_left (by omega)
          omega
      have hs := strad_half K lo len
      have hlen := congrArg List.length (crossL_half K φ lo len)
      rw [List.length_append] at hlen
      have := cross_arith hw (by omega) c2 b2
      omega

end Store

open Steps SqrtAlg DynLIS Store

set_option linter.unusedVariables false in
/-- Changing the death of one row. -/
theorem moveX_spec {n : ℕ} {φ : ℕ → ℕ} {t : XT} (h : XOK (n + 2) φ t 1 n) (hφ : ∀ s, 1 ≤ s → s ≤ n → φ s ≤ n + 1)
    {s d : ℕ} (h1 : 1 ≤ s) (hs : s ≤ n) (hd : d ≤ n + 1) :
    XOK (n + 2) (Function.update φ s d) (moveX (n + 2) n s (if s < φ s then some (φ s) else none) d t).val 1 n ∧
      (moveX (n + 2) n s (if s < φ s then some (φ s) else none) d t).cost ≤ cMove * lgn n ^ 2 := by
  have hp := lt_pow_lgn n
  have hL := two_le_lgn n
  have hsq : 2 * lgn n ≤ lgn n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hL
  have hc : ∀ x y, x ≤ lgn n * (3 * lgn n + 8) + 1 → y ≤ lgn n * (3 * lgn n + 7) + 1 →
      1 + (x + y) ≤ cMove * lgn n ^ 2 := by
    intro x y hx hy
    have e : lgn n * (3 * lgn n + 8) + lgn n * (3 * lgn n + 7) = 6 * lgn n ^ 2 + 15 * lgn n := by ring
    unfold cMove; omega
  by_cases hlt : s < φ s
  · obtain ⟨a1, a2⟩ := delX_spec (n := n) (d' := min s d) (min_le_left _ _) hlt (lgn n) h h1 (by omega) (by omega)
      le_rfl (by omega)
    simp only [moveX, hlt, ↓reduceIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases hsd : s < d
    · obtain ⟨b1, b2⟩ := insX_spec (n := n) (φ := Function.update φ s (min s d)) hsd
        (by rw [Function.update_self]; omega) (lgn n) a1 h1 (by omega) (by omega) le_rfl (by omega)
      rw [Function.update_idem] at b1
      simp only [hsd, ↓reduceIte]
      exact ⟨b1, hc _ _ a2 b2⟩
    · rw [min_eq_right (by omega)] at a1
      simp only [hsd, ↓reduceIte]
      exact ⟨a1, hc _ _ a2 (by omega)⟩
  · simp only [moveX, hlt, ↓reduceIte, val_bind, cost_bind, cost_tick, val_ite, cost_ite, val_pure, cost_pure]
    by_cases hsd : s < d
    · obtain ⟨b1, b2⟩ := insX_spec (n := n) hsd (by omega) (lgn n) h h1 (by omega) (by omega) le_rfl (by omega)
      simp only [hsd, ↓reduceIte]
      exact ⟨b1, hc _ _ (by omega) b2⟩
    · simp only [hsd, ↓reduceIte]
      refine ⟨XOK_congr' h fun s' _ _ => ?_, hc _ _ (by omega) (by omega)⟩
      by_cases e : s' = s
      · subst e; rw [Function.update_self]; omega
      · exact Or.inl (by rw [Function.update_of_ne e])

set_option linter.unusedVariables false in
/-- The crossing rows, in increasing order, with their deaths. -/
theorem crossX_spec {n : ℕ} {φ : ℕ → ℕ} {t : XT} (h : XOK (n + 2) φ t 1 n) (hφ : ∀ s, 1 ≤ s → s ≤ n → φ s ≤ n + 1)
    {K : ℕ} (hK : K ≤ n) :
    (crossX (n + 2) K t 1 n []).val =
        ((List.range' 1 K).filter (fun s => decide (K < φ s))).map (fun s => (s, φ s)) ∧
      (crossX (n + 2) K t 1 n []).cost ≤
        cCross * (((List.range' 1 K).filter (fun s => decide (K < φ s))).length + 1) * lgn n ^ 2 := by
  have hp := lt_pow_lgn n
  have hL := two_le_lgn n
  obtain ⟨a1, a2⟩ := crossX_aux (n := n) (K := K) (lgn n) [] h (by omega) le_rfl (by omega)
  have e : crossL K φ 1 n = ((List.range' 1 K).filter (fun s => decide (K < φ s))).map (fun s => (s, φ s)) := by
    unfold crossL
    have e1 : List.range' 1 n = List.range' 1 K ++ List.range' (1 + K) (n - K) := by
      rw [List.range'_append_1, Nat.add_sub_cancel' hK]
    have e2 : (List.range' (1 + K) (n - K)).filter (fun s => decide (s ≤ K ∧ K < φ s)) = [] :=
      List.filter_eq_nil_iff.2 fun s hs => by
        rw [List.mem_range'_1] at hs
        simp only [decide_eq_true_eq]; omega
    rw [e1, List.filter_append, e2, List.append_nil]
    congr 1
    refine List.filter_congr fun s hs => ?_
    rw [List.mem_range'_1] at hs
    simp only [decide_eq_decide]; omega
  rw [e, List.length_map] at a2
  refine ⟨by rw [a1, e, List.append_nil], a2.trans ?_⟩
  generalize ((List.range' 1 K).filter (fun s => decide (K < φ s))).length = m
  have hst : strad K 1 n ≤ 1 := by unfold strad; split_ifs <;> omega
  calc (3 * lgn n + 8) * (1 + 2 * lgn n * (m + strad K 1 n))
      ≤ (7 * lgn n) * (3 * lgn n * (m + 1)) := by
        refine Nat.mul_le_mul (by omega) ?_
        have h1 : 2 * lgn n * (m + strad K 1 n) ≤ 2 * lgn n * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        have h2 : lgn n * 1 ≤ lgn n * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 3 * lgn n * (m + 1) = 2 * lgn n * (m + 1) + lgn n * (m + 1) := by ring
        omega
    _ = 21 * (m + 1) * lgn n ^ 2 := by ring
    _ ≤ cCross * (m + 1) * lgn n ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold cCross; norm_num))

end RangeLIS.TreeAlg
