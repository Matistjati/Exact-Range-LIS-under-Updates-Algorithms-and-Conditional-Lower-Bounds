import RangeLIS.Lower.Grid
import Mathlib.Tactic.Ring

/-!
# Proof of the rectangular GJ embedding formula (`gj_embedding_aux`)

No registry statement lives here; the statements are in `GJ.lean`.

The proof has two halves, for a fixed query `j` with `ω = C − j` columns on each side:

* **Lower bound**: the chain `a_j, l_{0,j} … l_{i−1,j}, l'_{i,j}, l_{i,j+1} … l_{i,C−1}, b_i,
  r_{i,0} … r_{i,ω−1}, r_{i+1,ω−1} … r_{R−1,ω−1}, a'_j` for an `i` attaining the maximum.
* **Upper bound**: the potential `Φ` below (`Φ p` bounds the weight of every chain of the
  slab that ends at `p`). `gj_rel` checks `Φ p + w q ≤ Φ q` for every pair `p` before `q`
  with `p` below `q`, by cases on the 49 pairs of point kinds.

Levels: with `B = 3n+1` every y-coordinate is `blk·B + off` with `off < B` (`lvl_eq`,
`off_lt`), so comparing y-coordinates is comparing `(blk, off)` lexicographically.
-/

namespace RangeLIS.Lower.GJ
open RangeLIS.Lower GP

/-- y-coordinate of a point. -/
def lvl (R C : ℕ) : GP → ℕ
  | a c => gjYa (gjN R C) c
  | l i c => gjYl (gjN R C) i c
  | t i c => gjYt (gjN R C) i c
  | b i => gjYb (gjN R C) i
  | b' i => gjYb (gjN R C) i
  | r i d => gjYr (gjN R C) i d
  | a' d => gjYa' (gjN R C) d

/-- Weight of a point; `b_i` is split into a block of `1 + v_i` cells and a block of
`1 − v_i` cells at the same level, which together are the two cells `(y·W, y·W + v_i)`. -/
def wt (C : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) : GP → ℕ
  | a _ => 1
  | l _ c => 3 * (C - c)
  | t i c => 3 * (C - c) + (A c i).toNat
  | b i => 1 + (v i).toNat
  | b' i => (!v i).toNat
  | r _ d => 3 * (d + 1)
  | a' _ => 1

def base (R C W : ℕ) (p : GP) : ℤ := ((lvl R C p * W : ℕ) : ℤ)

def blk (R C : ℕ) : GP → ℕ
  | a _ => 0
  | l i _ => i
  | t i _ => i
  | b i => i + 1
  | b' i => i + 1
  | r i _ => i + 1
  | a' _ => gjN R C

def off (R C : ℕ) : GP → ℕ
  | a c => gjN R C - c
  | l _ c => 2 * gjN R C + c + 1
  | t _ c => 2 * gjN R C - c
  | b _ => 0
  | b' _ => 0
  | r _ d => d + 1
  | a' d => 2 * gjN R C - d

variable {R C W : ℕ} {A : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

theorem gjN_ge (R C : ℕ) : R + 1 ≤ gjN R C ∧ C + 1 ≤ gjN R C := by
  unfold gjN; omega

theorem lvl_eq {p : GP} (hp : Valid R C j p) :
    lvl R C p = blk R C p * (3 * gjN R C + 1) + off R C p := by
  have hn := gjN_ge R C
  have e : 3 * gjN R C * (gjN R C + 1) = gjN R C * (3 * gjN R C + 1) + 2 * gjN R C := by ring
  cases p <;> simp only [lvl, blk, off, gjYa, gjYl, gjYt, gjYb, gjYr, gjYa', Valid] at * <;> omega

theorem off_lt {p : GP} (hp : Valid R C j p) : off R C p < 3 * gjN R C + 1 := by
  have hn := gjN_ge R C
  cases p <;> simp only [off, Valid] at * <;> omega

theorem lvl_lt {p q : GP} (hp : Valid R C j p) (hq : Valid R C j q) :
    lvl R C p < lvl R C q ↔
      blk R C p < blk R C q ∨ (blk R C p = blk R C q ∧ off R C p < off R C q) := by
  rw [lvl_eq hp, lvl_eq hq]; exact lvl_lt_iff (off_lt hp) (off_lt hq)

theorem lvl_eq_iff' {p q : GP} (hp : Valid R C j p) (hq : Valid R C j q) :
    lvl R C p = lvl R C q ↔ blk R C p = blk R C q ∧ off R C p = off R C q := by
  rw [lvl_eq hp, lvl_eq hq]; exact lvl_eq_iff (off_lt hp) (off_lt hq)

theorem wt_le {p : GP} (hp : Valid R C j p) (hj : j < C) (hW : 3 * C + 1 ≤ W) :
    wt C A v p ≤ W := by
  have h1 : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> simp
  cases p <;> simp only [wt, Valid] at * <;>
    first
      | omega
      | (rename_i i c; have := h1 (A c i); omega)
      | (rename_i i; have := h1 (v i); have := h1 (!v i); omega)

/-- A cell of `p` below a cell of `q` forces `p`'s level to be below, or equal with `q` of
weight at least 2. -/
theorem base_lt {p q : GP} (hq : wt C A v q ≤ W)
    (h : base R C W p < base R C W q + (wt C A v q : ℤ) - 1) :
    lvl R C p < lvl R C q ∨ (lvl R C p = lvl R C q ∧ 2 ≤ wt C A v q) := by
  by_contra hc
  simp only [base] at h
  rcases Nat.lt_trichotomy (lvl R C p) (lvl R C q) with h1 | h1 | h1
  · exact hc (Or.inl h1)
  · rw [h1] at h
    exact hc (Or.inr ⟨h1, by omega⟩)
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h1)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
    push_cast at h
    have h2 : ((lvl R C q * W + W : ℕ) : ℤ) ≤ ((lvl R C p * W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2
    omega

/-- A block at a lower level lies entirely below. -/
theorem base_le {p q : GP} (hp : wt C A v p ≤ W) (h : lvl R C p < lvl R C q) :
    base R C W p + (wt C A v p : ℤ) ≤ base R C W q := by
  have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
  simp only [base]
  have h2 : ((lvl R C p * W + W : ℕ) : ℤ) ≤ ((lvl R C q * W : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h2 ⊢
  omega

/-! ### The array is an expansion of the point list -/

theorem cells_eq_run (p : GP) :
    cells (base R C W) (wt C A v) p = run W (lvl R C p) (wt C A v p) := by
  rw [run_eq_cells]; rfl

theorem expand_leftCol (c : ℕ) :
    expand (base R C W) (wt C A v) (leftCol R c) = gjLeftCol R C W A c := by
  simp only [leftCol, gjLeftCol, expand_append, expand_singleton, expand_map, cells_eq_run,
    lvl, wt]

theorem expand_rightCol (d : ℕ) :
    expand (base R C W) (wt C A v) (rightCol R d) = gjRightCol R C W d := by
  simp only [rightCol, gjRightCol, expand_append, expand_singleton, expand_map, cells_eq_run,
    lvl, wt]

theorem expand_mid : expand (base R C W) (wt C A v) (mid R) = gjMid R C W v := by
  simp only [mid, gjMid, expand_flatMap]
  refine flatMap_congr_mem (fun i _ => ?_)
  rw [show [b i, b' i] = [b i] ++ [b' i] from rfl, expand_append, expand_singleton,
    expand_singleton, cells_eq_run, cells_eq_run]
  cases hv : v i <;> simp [lvl, wt, hv, run, gjBCells, List.range_succ]

theorem length_gjMid : (gjMid R C W v).length = 2 * R := by
  simp only [gjMid, List.length_flatMap, gjBCells, List.length_cons, List.length_nil,
    List.map_const', List.length_reverse, List.length_range, List.sum_replicate_nat]
  omega

/-- The slab of query `j` as an expansion. -/
theorem expand_slab :
    expand (base R C W) (wt C A v) (slab R C j) =
      (List.range' j (C - j)).flatMap (gjLeftCol R C W A) ++ gjMid R C W v ++
        (List.range (C - j)).flatMap (gjRightCol R C W) := by
  simp only [slab, expand_append, expand_flatMap, expand_leftCol, expand_rightCol, expand_mid]

/-- The query cuts out exactly the slab. -/
theorem rangeLis_slab (hR : 0 < R) (hj : j < C) :
    rangeLis (gjArr R C W A v) (gjQL R C W A j) (gjQR R C W A j) =
      lis (expand (base R C W) (wt C A v) (slab R C j)) := by
  have h1 : List.range C = List.range j ++ List.range' j (C - j) := range_split hj.le
  have h2 : List.range C = List.range (C - j) ++ List.range' (C - j) (C - (C - j)) :=
    range_split (Nat.sub_le _ _)
  have hL : gjLeft R C W A = (List.range j).flatMap (gjLeftCol R C W A) ++
      (List.range' j (C - j)).flatMap (gjLeftCol R C W A) := by
    unfold gjLeft
    conv_lhs => rw [h1]
    exact List.flatMap_append
  have hRt : (List.range C).flatMap (gjRightCol R C W) =
      (List.range (C - j)).flatMap (gjRightCol R C W) ++
        (List.range' (C - j) (C - (C - j))).flatMap (gjRightCol R C W) := by
    conv_lhs => rw [h2]
    exact List.flatMap_append
  have hV : gjVals R C W A v =
      (List.range j).flatMap (gjLeftCol R C W A) ++
        expand (base R C W) (wt C A v) (slab R C j) ++
        (List.range' (C - j) (C - (C - j))).flatMap (gjRightCol R C W) := by
    rw [expand_slab, gjVals, hL, hRt]
    simp only [List.append_assoc]
  have hne : expand (base R C W) (wt C A v) (slab R C j) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [expand_slab] at this
    simp only [List.length_append, length_gjMid, List.length_nil] at this
    omega
  have hql : gjQL R C W A j = ((List.range j).flatMap (gjLeftCol R C W A)).length := rfl
  have hqr : gjQR R C W A j = ((List.range j).flatMap (gjLeftCol R C W A)).length +
      (expand (base R C W) (wt C A v) (slab R C j)).length - 1 := by
    rw [gjQR, hL, expand_slab]
    simp only [List.length_append, length_gjMid]
    omega
  rw [gjArr, hV, hql, hqr]
  exact rangeLis_mid _ _ _ hne

end RangeLIS.Lower.GJ
