import RangeLIS.Lower.GJDefs
import Mathlib.Tactic.Linarith

/-!
# Proof tools for the gadget lemmas (no registry statement lives here)

A gadget array is a concatenation of *blocks* (weighted points): block `p` contributes the
`w p` consecutive values `base p, base p + 1, …`. Two tools:

* `lis_expand_le` (upper bounds): a **potential** `Φ` on blocks with `w p ≤ Φ p ≤ K` and
  `Φ p + w q ≤ Φ q` whenever `p` is before `q` and some cell of `p` is below some cell of
  `q` bounds the LIS of the expansion by `K`.
* `le_lis_expand` (lower bounds): a sublist of blocks, each entirely below the next, is an
  increasing subsequence of total weight.

Plus: `rangeLis_mid` (a query that cuts out a contiguous middle part) and list helpers.
-/

namespace RangeLIS.Lower

/-- A strictly increasing list of integers inside `[a, K]` has at most `K − a + 1` entries. -/
theorem length_le_of_pairwise_lt {l : List ℤ} (h : l.Pairwise (· < ·)) :
    ∀ {a K : ℤ}, (∀ x ∈ l, a ≤ x ∧ x ≤ K) → (l.length : ℤ) ≤ max 0 (K - a + 1) := by
  induction l with
  | nil => intro a K _; simp
  | cons x xs ih =>
    intro a K hb
    rw [List.pairwise_cons] at h
    have hx := hb x (by simp)
    have := ih h.2 (a := a + 1) (K := K) (fun y hy => ⟨by have := h.1 y hy; omega, (hb y (by simp [hy])).2⟩)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hK : (0 : ℤ) ≤ K - a + 1 := by omega
    rw [max_eq_right hK]
    rcases le_total 0 (K - (a + 1) + 1) with h0 | h0
    · rw [max_eq_right h0] at this; omega
    · rw [max_eq_left h0] at this; omega

/-- **Labels.** If every element carries a label in `[1, K]` and labels increase whenever
values increase (for elements in list order), the LIS of the values is at most `K`. -/
theorem lis_le_of_labels {α : Type} (l : List α) (val lab : α → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (hlab : ∀ p ∈ l, 1 ≤ lab p ∧ lab p ≤ K)
    (hpw : l.Pairwise (fun p q => val p < val q → lab p < lab q)) :
    (lis (l.map val) : ℤ) ≤ K := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis (l.map val)
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.1 hs
  rw [List.pairwise_map] at hinc
  have h1 : (l'.map lab).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact ((hpw.sublist hl').and hinc).imp (fun h => h.1 h.2)
  have h2 := length_le_of_pairwise_lt h1 (a := 1) (K := K) (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact hlab p (hl'.subset hp))
  rw [List.length_map] at h2 hlen
  rw [← hlen]
  rcases le_total 0 (K - 1 + 1) with h0 | h0
  · rw [max_eq_right h0] at h2; omega
  · rw [max_eq_left h0] at h2; omega

/-- The cells of block `p`: `base p + t`, `t < w p`. -/
def cells {α : Type} (base : α → ℤ) (w : α → ℕ) (p : α) : List ℤ :=
  (List.range (w p)).map (fun (t : ℕ) => base p + (t : ℤ))

/-- The expansion of a list of blocks. -/
def expand {α : Type} (base : α → ℤ) (w : α → ℕ) (l : List α) : List ℤ :=
  l.flatMap (cells base w)

theorem expand_append {α : Type} (base : α → ℤ) (w : α → ℕ) (l₁ l₂ : List α) :
    expand base w (l₁ ++ l₂) = expand base w l₁ ++ expand base w l₂ := by
  simp [expand]

theorem length_expand {α : Type} (base : α → ℤ) (w : α → ℕ) (l : List α) :
    (expand base w l).length = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (cells base w p ++ expand base w l).length = _
    simp [cells, ih]

/-- **Potential.** `Φ` is defined on blocks, `w p ≤ Φ p ≤ K`, and for `p` before `q` in
the list: if the first cell of `p` is below the last cell of `q` (`base p < base q + w q − 1`)
then `Φ p + w q ≤ Φ q`. Then the LIS of the expansion is at most `K`. -/
theorem lis_expand_le {α : Type} (base : α → ℤ) (w : α → ℕ) (Φ : α → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (l : List α) (h0 : ∀ p ∈ l, (w p : ℤ) ≤ Φ p ∧ Φ p ≤ K)
    (hpw : l.Pairwise (fun p q => base p < base q + (w q : ℤ) - 1 → Φ p + (w q : ℤ) ≤ Φ q)) :
    (lis (expand base w l) : ℤ) ≤ K := by
  let L : List (α × ℕ) := l.flatMap (fun p => (List.range (w p)).map (fun t => (p, t)))
  have hE : expand base w l = L.map (fun c => base c.1 + (c.2 : ℤ)) := by
    show l.flatMap (fun p => (List.range (w p)).map (fun (t : ℕ) => base p + (t : ℤ))) = _
    simp only [L, List.map_flatMap, List.map_map]
    rfl
  rw [hE]
  refine lis_le_of_labels L _ (fun c => Φ c.1 - (w c.1 : ℤ) + (c.2 : ℤ) + 1) K hK ?_ ?_
  · intro c hc
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_range] at hc
    obtain ⟨p, hp, t, ht, rfl⟩ := hc
    have := h0 p hp
    constructor <;> simp only <;> omega
  · simp only [L]
    rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, hpw.imp ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range (n := w p)).imp (fun {a b} hab _ => by simp only; omega)
    · intro p q hpq x hx y hy
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨t, ht, rfl⟩ := hx
      obtain ⟨t', ht', rfl⟩ := hy
      intro hv
      simp only at hv ⊢
      have := hpq (by omega)
      omega

/-- **Chains.** A sublist of blocks in which each block lies entirely below every later one
gives an increasing subsequence of the expansion, of total weight. -/
theorem le_lis_expand {α : Type} (base : α → ℤ) (w : α → ℕ) (l s : List α) (hs : s.Sublist l)
    (hch : s.Pairwise (fun p q => base p + (w p : ℤ) ≤ base q)) :
    (s.map w).sum ≤ lis (expand base w l) := by
  rw [← length_expand base w s]
  refine le_lis (hs.flatMap _) ?_
  simp only [expand]
  rw [List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, hch.imp ?_⟩
  · show ((List.range (w p)).map (fun (t : ℕ) => base p + (t : ℤ))).Pairwise (· < ·)
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n := w p)).imp (fun {a b} hab => by omega)
  · intro p q hpq x hx y hy
    simp only [cells, List.mem_map, List.mem_range] at hx hy
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨t', ht', rfl⟩ := hy
    omega

/-- `run` is a block with base `y·W`. -/
theorem run_eq_cells (W y w : ℕ) :
    run W y w = (List.range w).map (fun (t : ℕ) => ((y * W : ℕ) : ℤ) + (t : ℤ)) := by
  simp [run]

/-- A query that cuts out a contiguous non-empty middle part of an all-present array. -/
theorem rangeLis_mid (pre mid post : List ℤ) (hmid : mid ≠ []) :
    rangeLis ((pre ++ mid ++ post).map some) pre.length (pre.length + mid.length - 1) =
      lis mid := by
  have hpos : 0 < mid.length := List.length_pos_iff.2 hmid
  have e : pre.length + mid.length - 1 + 1 = pre.length + mid.length := by omega
  rw [rangeLis, e, seg]
  have h1 : ((pre ++ mid ++ post).map some).take (pre.length + mid.length) =
      (pre ++ mid).map some := by
    rw [List.map_append, List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  rw [h1, List.map_append, List.drop_append_of_le_length (by simp)]
  rw [List.drop_of_length_le (by simp), List.nil_append]
  simp [vals, List.filterMap_map]

/-! ### List helpers -/

theorem expand_flatMap {α β : Type} (base : α → ℤ) (w : α → ℕ) (l : List β) (f : β → List α) :
    expand base w (l.flatMap f) = l.flatMap (fun x => expand base w (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, expand_append, ih]

theorem expand_map {α β : Type} (base : α → ℤ) (w : α → ℕ) (l : List β) (f : β → α) :
    expand base w (l.map f) = l.flatMap (fun x => cells base w (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change cells base w (f x) ++ expand base w (l.map f) = _
    rw [ih]; rfl

theorem expand_singleton {α : Type} (base : α → ℤ) (w : α → ℕ) (p : α) :
    expand base w [p] = cells base w p := by
  simp [expand]

theorem flatMap_congr_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem map_sublist_flatMap {α β : Type} (l : List β) (f : β → α) (g : β → List α)
    (h : ∀ x ∈ l, f x ∈ g x) : (l.map f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons x l ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact (List.singleton_sublist.2 (h x (by simp))).append (ih (fun y hy => h y (by simp [hy])))

/-- In `f (R−1) ++ … ++ f 0` with all blocks of length `m`, replacing block `i` by the same
block with entry `k` set to `x` is one `set`, at position `m·(R−1−i) + k`. -/
theorem revFlatMap_set {m : ℕ} (f g : ℕ → List ℤ) (i k : ℕ) (x : ℤ)
    (hf : ∀ i', (f i').length = m) (hg : ∀ i', i' ≠ i → g i' = f i')
    (hgi : g i = (f i).set k x) (hk : k < m) :
    ∀ R, i < R → (List.range R).reverse.flatMap g =
      ((List.range R).reverse.flatMap f).set (m * (R - 1 - i) + k) x := by
  intro R
  induction R with
  | zero => intro h; omega
  | succ R ih =>
    intro hi
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.flatMap_cons, List.set_append]
    by_cases hiR : i = R
    · subst hiR
      have e : (List.range i).reverse.flatMap g = (List.range i).reverse.flatMap f :=
        flatMap_congr_mem (fun y hy => hg y (by
          have := List.mem_range.1 (List.mem_reverse.1 hy); omega))
      rw [if_pos (by rw [hf]; simp; omega), hgi, e]
      congr 2; simp
    · have hlt : i < R := by omega
      rw [if_neg (by
        rw [hf]
        have : m * 1 ≤ m * (R + 1 - 1 - i) := Nat.mul_le_mul_left m (by omega)
        omega), hg R (fun h => hiR h.symm), ih hlt, hf]
      congr 2
      have e : R + 1 - 1 - i = (R - 1 - i) + 1 := by omega
      rw [e, Nat.mul_add]; omega

end RangeLIS.Lower
