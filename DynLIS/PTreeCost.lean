import DynLIS.OrdSearch

/-!
# Counted probe-tree operations: results and costs (P19, part 2)

PLAN.md §9, milestone C1. The counted operations of `CostPrims.lean` (`evalC`, `queryC`,
`thrC`, `rangeAddC`, `buildC`) compute the uncounted ones of `PTree.lean`, under the
hypotheses of the corresponding correctness theorems (`thrOf_spec`, `rangeAdd_spec`,
`build_spec`) plus a valid breakpoint tree `WT` holding `W`; and their costs are bounded
explicitly in the probe-tree height, `hgt WT` and `cM`.

The cost bounds need no hypothesis on `M`, `W` or `WT` (only `queryC_cost` needs a sorted
tree, for the "at most two partial nodes per level" argument).

`thrC` is correct because the predicate `c ↦ E_L(c) ≤ E_R(c)` is upward closed on
`c ≥ umax r` (Lemma 6.3, `val_crossing`), so the descent `firstC` finds the least breakpoint
`> umax r` satisfying it (`firstC_fst`).
-/

namespace DynLIS

namespace PTree

/-! ### `evalC` -/

theorem evalC_fst (M : ℤ → ℤ → ℤ) (cM : ℕ) :
    ∀ (t : PTree) (v : ℤ), (evalC M cM t v).1 = eval M t v
  | leaf u G, v => rfl
  | node thr tag l r, v => by
    simp only [evalC, eval]
    split_ifs <;> simp [evalC_fst M cM l v, evalC_fst M cM r v]

theorem evalC_cost (M : ℤ → ℤ → ℤ) (cM : ℕ) :
    ∀ (t : PTree) (v : ℤ), (evalC M cM t v).2 ≤ t.height + cM + 1
  | leaf u G, v => by simp [evalC, height]
  | node thr tag l r, v => by
    have hl := evalC_cost M cM l v
    have hr := evalC_cost M cM r v
    simp only [evalC, height]
    split_ifs <;> simp only <;> omega

/-! ### `queryC` -/

theorem queryC_fst (M : ℤ → ℤ → ℤ) (cM : ℕ) :
    ∀ (t : PTree) (l r' v : ℤ), (queryC M cM t l r' v).1 = query M t l r' v
  | leaf u G, l, r', v => by
    simp only [queryC, query]
    split_ifs <;> rfl
  | node thr tag lt rt, l, r', v => by
    simp only [queryC, query]
    split_ifs
    · rw [evalC_fst]
    · rfl
    · rw [queryC_fst M cM lt, queryC_fst M cM rt]

/-- A node disjoint from `[l, r']` costs one visit. -/
theorem queryC_cost_disj (M : ℤ → ℤ → ℤ) (cM : ℕ) (t : PTree) (hs : t.Sorted) (l r' v : ℤ)
    (h : r' < umin t ∨ umax t < l) : (queryC M cM t l r' v).2 = 1 := by
  have h1 := umin_le_umax t hs
  cases t with
  | leaf u G =>
    have h' : ¬ (l ≤ u ∧ u ≤ r') := by simp only [umin, umax] at h; omega
    simp [queryC, h']
  | node thr tag lt rt =>
    simp only [umin, umax] at h h1
    have hc : ¬ (l ≤ umin lt ∧ umax rt ≤ r') := by omega
    simp [queryC, hc, h]

/-- A node inside `[l, r']` costs one evaluation. -/
theorem queryC_cost_cov (M : ℤ → ℤ → ℤ) (cM : ℕ) (t : PTree) (l r' v : ℤ)
    (h : l ≤ umin t ∧ umax t ≤ r') : (queryC M cM t l r' v).2 ≤ t.height + cM + 1 := by
  cases t with
  | leaf u G =>
    simp only [umin, umax] at h
    simp [queryC, h, height]
  | node thr tag lt rt =>
    have h' : l ≤ umin lt ∧ umax rt ≤ r' := h
    simp only [queryC, h', and_self, ↓reduceIte]
    exact evalC_cost M cM _ v

/-- One boundary path: with no left boundary inside `t`, the query costs at most
`(height t + 1) · (H + cM + 1)`: per level one canonical evaluation or one disjoint visit,
plus the partial node itself. -/
theorem queryC_cost_left (M : ℤ → ℤ → ℤ) (cM H : ℕ) (l r' v : ℤ) :
    ∀ t : PTree, t.Sorted → l ≤ umin t → t.height ≤ H →
      (queryC M cM t l r' v).2 ≤ (t.height + 1) * (H + cM + 1)
  | leaf u G, hs, hl, _ => by
    by_cases h : u ≤ r'
    · have := queryC_cost_cov M cM (leaf u G) l r' v ⟨hl, h⟩
      simp only [height] at this ⊢
      omega
    · have := queryC_cost_disj M cM (leaf u G) hs l r' v (Or.inl (by simp only [umin]; omega))
      simp only [height]
      omega
  | node thr tag lt rt, hs, hl, hH => by
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hlr' : umax lt < umin rt := hlr _ (umax_mem lt) _ (umin_mem rt)
    have h1 := umin_le_umax lt hsl
    have h2 := umin_le_umax rt hsr
    have hl' : l ≤ umin lt := hl
    have hev := evalC_cost M cM (node thr tag lt rt) v
    simp only [height] at hH hev ⊢
    simp only [queryC]
    have e : (max lt.height rt.height + 1 + 1) * (H + cM + 1) =
        (max lt.height rt.height + 1) * (H + cM + 1) + (H + cM + 1) := by ring
    have hX : H + cM + 1 ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    split_ifs with c1 c2
    · omega
    · omega
    · simp only
      by_cases hc : umax lt ≤ r'
      · have ha := queryC_cost_cov M cM lt l r' v ⟨hl', hc⟩
        have hb := queryC_cost_left M cM H l r' v rt hsr (by omega) (by omega)
        have hm : (rt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have ha := queryC_cost_left M cM H l r' v lt hsl hl' (by omega)
        have hb := queryC_cost_disj M cM rt hsr l r' v (Or.inl (by omega))
        have hm : (lt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

/-- The other boundary path. -/
theorem queryC_cost_right (M : ℤ → ℤ → ℤ) (cM H : ℕ) (l r' v : ℤ) :
    ∀ t : PTree, t.Sorted → umax t ≤ r' → t.height ≤ H →
      (queryC M cM t l r' v).2 ≤ (t.height + 1) * (H + cM + 1)
  | leaf u G, hs, hr, _ => by
    by_cases h : l ≤ u
    · have := queryC_cost_cov M cM (leaf u G) l r' v ⟨h, hr⟩
      simp only [height] at this ⊢
      omega
    · have := queryC_cost_disj M cM (leaf u G) hs l r' v (Or.inr (by simp only [umax]; omega))
      simp only [height]
      omega
  | node thr tag lt rt, hs, hr, hH => by
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hlr' : umax lt < umin rt := hlr _ (umax_mem lt) _ (umin_mem rt)
    have h1 := umin_le_umax lt hsl
    have h2 := umin_le_umax rt hsr
    have hr' : umax rt ≤ r' := hr
    have hev := evalC_cost M cM (node thr tag lt rt) v
    simp only [height] at hH hev ⊢
    simp only [queryC]
    have e : (max lt.height rt.height + 1 + 1) * (H + cM + 1) =
        (max lt.height rt.height + 1) * (H + cM + 1) + (H + cM + 1) := by ring
    have hX : H + cM + 1 ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    split_ifs with c1 c2
    · omega
    · omega
    · simp only
      by_cases hc : l ≤ umin rt
      · have hb := queryC_cost_cov M cM rt l r' v ⟨hc, hr'⟩
        have ha := queryC_cost_right M cM H l r' v lt hsl (by omega) (by omega)
        have hm : (lt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hb := queryC_cost_right M cM H l r' v rt hsr hr' (by omega)
        have ha := queryC_cost_disj M cM lt hsl l r' v (Or.inr (by omega))
        have hm : (rt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega

theorem queryC_cost_aux (M : ℤ → ℤ → ℤ) (cM H : ℕ) (l r' v : ℤ) :
    ∀ t : PTree, t.Sorted → t.height ≤ H →
      (queryC M cM t l r' v).2 ≤ 2 * ((t.height + 1) * (H + cM + 1))
  | leaf u G, hs, _ => by
    by_cases h : l ≤ u ∧ u ≤ r'
    · have := queryC_cost_cov M cM (leaf u G) l r' v h
      simp only [height] at this ⊢
      omega
    · have := queryC_cost_disj M cM (leaf u G) hs l r' v (by simp only [umin, umax]; omega)
      simp only [height]
      omega
  | node thr tag lt rt, hs, hH => by
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hlr' : umax lt < umin rt := hlr _ (umax_mem lt) _ (umin_mem rt)
    have h1 := umin_le_umax lt hsl
    have h2 := umin_le_umax rt hsr
    have hev := evalC_cost M cM (node thr tag lt rt) v
    simp only [height] at hH hev ⊢
    simp only [queryC]
    have e : (max lt.height rt.height + 1 + 1) * (H + cM + 1) =
        (max lt.height rt.height + 1) * (H + cM + 1) + (H + cM + 1) := by ring
    have hX : H + cM + 1 ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hml : (lt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmr : (rt.height + 1) * (H + cM + 1) ≤ (max lt.height rt.height + 1) * (H + cM + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    split_ifs with c1 c2
    · omega
    · omega
    · simp only
      by_cases hA : r' < umin rt
      · have hb := queryC_cost_disj M cM rt hsr l r' v (Or.inl hA)
        have ha := queryC_cost_aux M cM H l r' v lt hsl (by omega)
        omega
      · by_cases hB : umax lt < l
        · have ha := queryC_cost_disj M cM lt hsl l r' v (Or.inr hB)
          have hb := queryC_cost_aux M cM H l r' v rt hsr (by omega)
          omega
        · have ha := queryC_cost_right M cM H l r' v lt hsl (by omega) (by omega)
          have hb := queryC_cost_left M cM H l r' v rt hsr (by omega) (by omega)
          omega

/-- **Query cost.** On a sorted tree, at most two partially covered nodes per level, each
child of which is evaluated (`evalC`) or disjoint. -/
theorem queryC_cost (M : ℤ → ℤ → ℤ) (cM : ℕ) (t : PTree) (hs : t.Sorted) (l r' v : ℤ) :
    (queryC M cM t l r' v).2 ≤ 2 * (t.height + 1) * (t.height + cM + 1) := by
  have := queryC_cost_aux M cM t.height l r' v t hs le_rfl
  rw [mul_assoc]
  exact this

/-! ### `thrC` -/

/-- The cost bound of one threshold repair whose children have height `≤ H`:
`hgt WT + 2` predicate evaluations (the test at `m` and one per level of `WT`), each two
descents of cost `≤ H + cM + 1`, plus the nodes of `WT` visited. -/
def thrBound (cM : ℕ) (WT : Ordnode ℤ) (H : ℕ) : ℕ :=
  (hgt WT + 2) * (2 * (H + cM + 1) + 1)

theorem thrBound_mono (cM : ℕ) (WT : Ordnode ℤ) {H H' : ℕ} (h : H ≤ H') :
    thrBound cM WT H ≤ thrBound cM WT H' :=
  Nat.mul_le_mul_left _ (by omega)

/-- The descent predicate of `thrC` is upward closed above `umax r` (Lemma 6.3). -/
theorem thrC_pred_mono (M : ℤ → ℤ → ℤ) (hM : MongeTri M) (l r : PTree) (hl : l.Sorted)
    (hr : r.Sorted) (hvl : Valid M l) (hvr : Valid M r)
    (hlr : ∀ a ∈ l.leaves.map Prod.fst, ∀ b ∈ r.leaves.map Prod.fst, a < b)
    (x y : ℤ) (hx : umax r ≤ x) (hxy : x ≤ y) (h : eval M l x ≤ eval M r x) :
    eval M l y ≤ eval M r y := by
  have hml : umax l ≤ umax r := (hlr _ (umax_mem l) _ (umax_mem r)).le
  rw [eval_eq_val M hM l hl hvl x (by omega), eval_eq_val M hM r hr hvr x hx] at h
  rw [eval_eq_val M hM l hl hvl y (by omega), eval_eq_val M hM r hr hvr y (by omega)]
  have := val_crossing M hM l r (fun a ha b hb => (hlr a ha b hb).le) x y
    (fun b hb => (le_umax r hr b hb).trans hx) hxy
  omega

/-- **Threshold repair by descent is exact**: under the hypotheses of `thrOf_spec` (the
piecewise-constancy `PieceConstV` is not needed for this equality), with `WT` a valid
search tree holding `W`, `thrC` returns `thrOf`. -/
theorem thrC_fst (M : ℤ → ℤ → ℤ) (cM : ℕ) (W : Finset ℤ) (WT : Ordnode ℤ)
    (hM : MongeTri M) (hWT : WT.Valid) (hWTW : tset WT = W)
    (l r : PTree) (hl : l.Sorted) (hr : r.Sorted) (hvl : Valid M l) (hvr : Valid M r)
    (hlr : ∀ a ∈ l.leaves.map Prod.fst, ∀ b ∈ r.leaves.map Prod.fst, a < b) :
    (thrC M cM WT l r).1 = thrOf W (eval M l) (eval M r) (umax r) := by
  unfold thrC thrOf
  simp only [evalC_fst]
  split_ifs with h
  · simp only
    apply le_antisymm
    · apply Finset.le_min
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_insert] at hc
      rcases hc.1 with rfl | ⟨_, hc'⟩
      · exact le_rfl
      · exact WithTop.coe_le_coe.2 hc'.le
    · exact Finset.min_le (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h⟩)
  · simp only
    rw [firstC_fst _ _ hWT, hWTW]
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, decide_eq_true_eq]
      constructor
      · rintro ⟨hcW, hc1, hc2⟩
        exact ⟨Or.inr ⟨hcW, by omega⟩, hc2⟩
      · rintro ⟨rfl | ⟨hcW, hc1⟩, hc2⟩
        · exact absurd hc2 h
        · exact ⟨hcW, by omega, hc2⟩
    · intro x _ y _ hx hxy hpx
      simp only [decide_eq_true_eq] at hpx ⊢
      exact thrC_pred_mono M hM l r hl hr hvl hvr hlr x y (by omega) hxy hpx

/-- **Threshold repair cost** (no hypotheses). -/
theorem thrC_cost (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (l r : PTree) :
    (thrC M cM WT l r).2 ≤ thrBound cM WT (max l.height r.height) := by
  have hE : ∀ c : ℤ, (evalC M cM l c).2 + (evalC M cM r c).2 ≤
      2 * (max l.height r.height + cM + 1) := by
    intro c
    have := evalC_cost M cM l c
    have := evalC_cost M cM r c
    omega
  unfold thrC thrBound
  dsimp only
  split_ifs with h
  · have := hE (umax r)
    nlinarith
  · simp only
    have hq := firstC_cost (fun c =>
      (decide ((evalC M cM l c).1 ≤ (evalC M cM r c).1), (evalC M cM l c).2 + (evalC M cM r c).2))
      (umax r + 1) (2 * (max l.height r.height + cM + 1)) WT (fun x _ => hE x)
    have := hE (umax r)
    have e : (hgt WT + 2) * (2 * (max l.height r.height + cM + 1) + 1) =
        (hgt WT + 1) * (2 * (max l.height r.height + cM + 1) + 1) +
          (2 * (max l.height r.height + cM + 1) + 1) := by ring
    omega

/-! ### `rangeAddC` -/

theorem height_rangeAddC (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (lo hi δ : ℤ) :
    ∀ t : PTree, (rangeAddC M cM WT lo hi δ t).1.height = t.height
  | leaf u G => by simp only [rangeAddC]; split_ifs <;> rfl
  | node thr tag l r => by
    simp only [rangeAddC]
    split_ifs
    · rfl
    · rfl
    · simp only [height, height_rangeAddC M cM WT lo hi δ l, height_rangeAddC M cM WT lo hi δ r]

/-- **Counted interval-add computes `rangeAdd`**, under the hypotheses of `rangeAdd_spec`
plus a valid search tree `WT` holding `W`. -/
theorem rangeAddC_fst (M : ℤ → ℤ → ℤ) (cM : ℕ) (W : Finset ℤ) (WT : Ordnode ℤ)
    (hM : MongeTri M) (hW : PieceConstV M W) (hWT : WT.Valid) (hWTW : tset WT = W)
    (t : PTree) (hs : t.Sorted) (hv : Valid M t) (lo hi δ : ℤ) :
    (rangeAddC M cM WT lo hi δ t).1 = (rangeAdd M W lo hi δ t).1 := by
  induction t with
  | leaf u G => simp only [rangeAddC, rangeAdd]
  | node thr tag l r ihl ihr =>
    obtain ⟨hsl, hsr, hlr⟩ := sorted_node hs
    have hv2 := hv
    simp only [Valid] at hv2
    obtain ⟨hvl, hvr, -⟩ := hv2
    simp only [rangeAddC, rangeAdd]
    split_ifs
    · rfl
    · rfl
    · simp only
      rw [ihl hsl hvl, ihr hsr hvr]
      have hsl' : (rangeAdd M W lo hi δ l).1.Sorted := by
        unfold Sorted
        rw [fst_rangeAdd M W lo hi δ l hsl]
        exact hsl
      have hsr' : (rangeAdd M W lo hi δ r).1.Sorted := by
        unfold Sorted
        rw [fst_rangeAdd M W lo hi δ r hsr]
        exact hsr
      rw [thrC_fst M cM W WT hM hWT hWTW _ _ hsl' hsr'
        (rangeAdd_spec M W hM hW l hsl hvl lo hi δ).1
        (rangeAdd_spec M W hM hW r hsr hvr lo hi δ).1
        (by rw [fst_rangeAdd M W lo hi δ l hsl, fst_rangeAdd M W lo hi δ r hsr]; exact hlr)]

/-- **Interval-add cost** (no hypotheses): one visit for the root and two per recomputed
node (its children), plus one threshold repair per recomputed node; the number of
recomputed nodes is the count `rangeAdd` returns (for any `W`). -/
theorem rangeAddC_cost (M : ℤ → ℤ → ℤ) (cM : ℕ) (W : Finset ℤ) (WT : Ordnode ℤ)
    (lo hi δ : ℤ) (H : ℕ) :
    ∀ t : PTree, t.height ≤ H →
      (rangeAddC M cM WT lo hi δ t).2 ≤
        1 + (rangeAdd M W lo hi δ t).2 * (thrBound cM WT H + 2)
  | leaf u G, _ => by simp [rangeAddC, rangeAdd]
  | node thr tag l r, hH => by
    simp only [height] at hH
    simp only [rangeAddC, rangeAdd]
    split_ifs
    · simp
    · simp
    · simp only
      have hl := rangeAddC_cost M cM W WT lo hi δ H l (by omega)
      have hr := rangeAddC_cost M cM W WT lo hi δ H r (by omega)
      have ht := thrC_cost M cM WT (rangeAddC M cM WT lo hi δ l).1
        (rangeAddC M cM WT lo hi δ r).1
      rw [height_rangeAddC, height_rangeAddC] at ht
      have hm := thrBound_mono cM WT (show max l.height r.height ≤ H by omega)
      have e : ((rangeAdd M W lo hi δ l).2 + (rangeAdd M W lo hi δ r).2 + 1) *
          (thrBound cM WT H + 2) = (rangeAdd M W lo hi δ l).2 * (thrBound cM WT H + 2) +
            (rangeAdd M W lo hi δ r).2 * (thrBound cM WT H + 2) + (thrBound cM WT H + 2) := by
        ring
      omega

/-- **Interval-add cost on a sorted tree**, combined with `rangeAdd_count`:
`O(h · (hgt WT + 2) · (h + cM))` for height `h`. -/
theorem rangeAddC_cost_sorted (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (t : PTree)
    (hs : t.Sorted) (lo hi δ : ℤ) :
    (rangeAddC M cM WT lo hi δ t).2 ≤ 1 + 2 * t.height * (thrBound cM WT t.height + 2) := by
  have h1 := rangeAddC_cost M cM ∅ WT lo hi δ t.height t le_rfl
  have h2 := Nat.mul_le_mul_right (thrBound cM WT t.height + 2)
    (rangeAdd_count M ∅ t hs lo hi δ)
  omega

/-! ### `buildC` -/

/-- The heights of `buildC`'s trees (no hypotheses; the split is `build`'s). -/
theorem buildC_height (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (ps : List (ℤ × ℤ))
    (t : PTree) (h : (buildC M cM WT ps).1 = some t) : t.height ≤ Nat.clog 2 ps.length := by
  suffices H : ∀ n, ∀ ps : List (ℤ × ℤ), ps.length = n → ∀ t,
      (buildC M cM WT ps).1 = some t → t.height ≤ Nat.clog 2 ps.length from H _ ps rfl t h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ps hn t h
  match ps with
  | [] => simp [buildC] at h
  | [(u, G)] =>
    simp only [buildC, Option.some.injEq] at h
    subst h
    simp [height]
  | p :: q :: rest =>
    rw [buildC.eq_3] at h
    dsimp only at h
    cases ha : (buildC M cM WT ((p :: q :: rest).take ((rest.length + 2) / 2))).1 with
    | none => rw [ha] at h; simp at h
    | some l =>
      cases hb : (buildC M cM WT ((p :: q :: rest).drop ((rest.length + 2) / 2))).1 with
      | none => rw [ha, hb] at h; simp at h
      | some r =>
        rw [ha, hb] at h
        simp only [Option.some.injEq] at h
        subst h
        have hl := ih _ (by simp at hn ⊢; omega) _ rfl l ha
        have hr := ih _ (by simp at hn ⊢; omega) _ rfl r hb
        have hc : Nat.clog 2 (rest.length + 2) =
            Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) + 1 :=
          Nat.clog_of_one_lt (by omega) (by omega)
        have h1 : Nat.clog 2 (List.take ((rest.length + 2) / 2) (p :: q :: rest)).length ≤
            Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) :=
          Nat.clog_mono_right 2 (by simp; omega)
        have h2 : Nat.clog 2 (List.drop ((rest.length + 2) / 2) (p :: q :: rest)).length ≤
            Nat.clog 2 ((rest.length + 2 + 2 - 1) / 2) :=
          Nat.clog_mono_right 2 (by simp; omega)
        show max (height l) (height r) + 1 ≤ Nat.clog 2 (rest.length + 2)
        omega

/-- **Counted build computes `build`**, under the hypotheses of `build_spec` (nonemptiness
is not needed: both give `none` on `[]`) plus a valid search tree `WT` holding `W`. -/
theorem buildC_fst (M : ℤ → ℤ → ℤ) (cM : ℕ) (W : Finset ℤ) (WT : Ordnode ℤ)
    (hM : MongeTri M) (hW : PieceConstV M W) (hWT : WT.Valid) (hWTW : tset WT = W)
    (ps : List (ℤ × ℤ)) (hs : (ps.map Prod.fst).Pairwise (· < ·)) :
    (buildC M cM WT ps).1 = build M W ps := by
  suffices H : ∀ n, ∀ ps : List (ℤ × ℤ), ps.length = n →
      (ps.map Prod.fst).Pairwise (· < ·) → (buildC M cM WT ps).1 = build M W ps from
    H _ ps rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ps hn hs
  match ps with
  | [] => simp [buildC, build]
  | [(u, G)] => simp [buildC, build]
  | p :: q :: rest =>
    have hsplit := List.take_append_drop ((rest.length + 2) / 2) (p :: q :: rest)
    have hs' := hs
    rw [← hsplit, List.map_append, List.pairwise_append] at hs'
    obtain ⟨hsA, hsB, hAB⟩ := hs'
    obtain ⟨l, hbl, hll, hvl, -⟩ := build_spec M W hM hW _ hsA (by simp)
    obtain ⟨r, hbr, hlr, hvr, -⟩ := build_spec M W hM hW _ hsB (by simp; omega)
    have ha := ih _ (by simp at hn ⊢; omega) _ rfl hsA
    have hb := ih _ (by simp at hn ⊢; omega) _ rfl hsB
    have hsl : l.Sorted := by unfold Sorted; rw [hll]; exact hsA
    have hsr : r.Sorted := by unfold Sorted; rw [hlr]; exact hsB
    rw [buildC.eq_3, build.eq_3]
    dsimp only
    rw [ha, hb, hbl, hbr]
    dsimp only
    rw [thrC_fst M cM W WT hM hWT hWTW l r hsl hsr hvl hvr (by rw [hll, hlr]; exact hAB)]

theorem buildC_cost_aux (k j X : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    (2 * k - 1) * X + (2 * j - 1) * X + X = (2 * (k + j) - 1) * X := by
  have e : (2 * k - 1) * X + (2 * j - 1) * X + X = ((2 * k - 1) + (2 * j - 1) + 1) * X := by
    ring
  rw [e, show (2 * k - 1) + (2 * j - 1) + 1 = 2 * (k + j) - 1 by omega]

/-- **Build cost** (no hypotheses): `2m − 1` nodes, each visited once, and at most one
threshold repair per internal node, each with children of height `≤ ⌈log₂ m⌉`. -/
theorem buildC_cost (M : ℤ → ℤ → ℤ) (cM : ℕ) (WT : Ordnode ℤ) (ps : List (ℤ × ℤ))
    (hne : ps ≠ []) :
    (buildC M cM WT ps).2 ≤
      (2 * ps.length - 1) * (thrBound cM WT (Nat.clog 2 ps.length) + 1) := by
  suffices H : ∀ n, ∀ ps : List (ℤ × ℤ), ps.length = n → ps ≠ [] →
      (buildC M cM WT ps).2 ≤
        (2 * ps.length - 1) * (thrBound cM WT (Nat.clog 2 ps.length) + 1) from
    H _ ps rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ps hn hne
  match ps, hne with
  | [(u, G)], _ => simp [buildC]
  | p :: q :: rest, _ =>
    set A := (p :: q :: rest).take ((rest.length + 2) / 2) with hA
    set B := (p :: q :: rest).drop ((rest.length + 2) / 2) with hB
    have hAl : A.length = (rest.length + 2) / 2 := by simp [hA]; omega
    have hBl : B.length = rest.length + 2 - (rest.length + 2) / 2 := by simp [hB]
    have hca := ih _ (by simp at hn; omega) A rfl (by rw [← List.length_pos_iff]; omega)
    have hcb := ih _ (by simp at hn; omega) B rfl (by rw [← List.length_pos_iff]; omega)
    have hma : Nat.clog 2 A.length ≤ Nat.clog 2 (rest.length + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmb : Nat.clog 2 B.length ≤ Nat.clog 2 (rest.length + 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hXa := Nat.mul_le_mul_left (2 * A.length - 1)
      (Nat.add_le_add_right (thrBound_mono cM WT hma) 1)
    have hXb := Nat.mul_le_mul_left (2 * B.length - 1)
      (Nat.add_le_add_right (thrBound_mono cM WT hmb) 1)
    have e := buildC_cost_aux A.length B.length
      (thrBound cM WT (Nat.clog 2 (rest.length + 2)) + 1) (by omega) (by omega)
    rw [show A.length + B.length = rest.length + 2 by omega] at e
    show (buildC M cM WT (p :: q :: rest)).2 ≤
      (2 * (rest.length + 2) - 1) * (thrBound cM WT (Nat.clog 2 (rest.length + 2)) + 1)
    rw [buildC.eq_3]
    dsimp only
    rw [← hA, ← hB]
    cases ha : (buildC M cM WT A).1 with
    | none => dsimp only; omega
    | some l =>
      cases hb : (buildC M cM WT B).1 with
      | none => dsimp only; omega
      | some r =>
        dsimp only
        have ht := thrC_cost M cM WT l r
        have hl := buildC_height M cM WT A l ha
        have hr := buildC_height M cM WT B r hb
        have hm := thrBound_mono cM WT
          (show max l.height r.height ≤ Nat.clog 2 (rest.length + 2) by omega)
        omega

end PTree

end DynLIS
