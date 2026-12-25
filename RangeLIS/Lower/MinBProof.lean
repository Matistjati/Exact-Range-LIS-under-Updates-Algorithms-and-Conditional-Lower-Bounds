import RangeLIS.Lower.MinBSums
import RangeLIS.Lower.MinBDefs

/-!
# Min gadget: the array as a list of weighted points (proof of `min_formula`, part 1)

No registry statement lives here; the statement is `min_formula` in `MinB.lean`.

The points of the min gadget are named with the grid skeleton `GP` of `Grid.lean` (rows
`R = T`, columns `C = Q`): `l i c`/`t i c` are the chain/turn points `l_{c,i}`, `l'_{c,i}`;
`b i` is the one cell of toggle `i`; `b' i` is an empty block (weight 0) so that the centre
has the shape of `GP.mid`; `r i d`, `a' d` close right column `d`.

Levels: with `B = 3Q+1` every y-coordinate is `blk·B + off`; `off < B` except at the `a'`
points (`off = 2Q+4−d`), which have `blk = T+1`, above every other block (`lex_lt`). An
absent toggle (value `−1`) has level `0` and base `−1`: below everything, and everything else
has level `≥ 1` (`base_cases`).
-/

namespace RangeLIS.Lower.MinB
open RangeLIS.Lower GP

/-- y-coordinate of a point; `0` for an absent toggle. -/
def lvl (Q T : ℕ) (v : ℕ → Bool) : GP → ℕ
  | a c => minYa Q c
  | l i c => minYl Q c i
  | t i c => minYt Q c i
  | b i => if v i then minYb Q i else 0
  | b' i => if v i then minYb Q i else 0
  | r i d => minYr Q i d
  | a' d => minYa' Q T d

/-- Weight of a point (`b'` is the empty block). -/
def wt (Q T : ℕ) (M : ℕ → ℕ → Bool) : GP → ℕ
  | a _ => 1
  | l i c => 3 * min (Q - c) (i + 1)
  | t i c => 3 * min (Q - c) (i + 1) + (M c i).toNat
  | b _ => 1
  | b' _ => 0
  | r i d => 3 * min (d + 1) (T - i)
  | a' _ => 1

/-- First value of a block: `y·S`, or `−1` for an absent toggle. -/
def base (Q T S : ℕ) (v : ℕ → Bool) : GP → ℤ
  | a c => ((lvl Q T v (a c) * S : ℕ) : ℤ)
  | l i c => ((lvl Q T v (l i c) * S : ℕ) : ℤ)
  | t i c => ((lvl Q T v (t i c) * S : ℕ) : ℤ)
  | b i => minTVal Q S i (v i)
  | b' i => minTVal Q S i (v i)
  | r i d => ((lvl Q T v (r i d) * S : ℕ) : ℤ)
  | a' d => ((lvl Q T v (a' d) * S : ℕ) : ℤ)

def blk (T : ℕ) (v : ℕ → Bool) : GP → ℕ
  | a _ => 0
  | l i _ => i
  | t i _ => i
  | b i => if v i then i + 1 else 0
  | b' i => if v i then i + 1 else 0
  | r i _ => i + 1
  | a' _ => T + 1

def off (Q : ℕ) : GP → ℕ
  | a c => Q - c
  | l _ c => 2 * Q + c + 1
  | t _ c => 2 * Q - c
  | b _ => 0
  | b' _ => 0
  | r _ d => d + 1
  | a' d => Q + 5 + (Q - 1 - d)

variable {Q T S : ℕ} {M : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

theorem lvl_eq {p : GP} (hp : Valid T Q j p) :
    lvl Q T v p = blk T v p * (3 * Q + 1) + off Q p ∧
      ((off Q p < 3 * Q + 1 ∧ blk T v p ≤ T) ∨ blk T v p = T + 1) := by
  cases p <;> simp only [lvl, blk, off, minYa, minYl, minYt, minYb, minYr, minYa', Valid] at * <;>
    (try split_ifs) <;> (try simp only [or_true, and_true]) <;> omega

/-- Lexicographic comparison of levels, allowing the top block to overflow. -/
theorem lex_lt {B T bp op bq oq : ℕ} (hp : (op < B ∧ bp ≤ T) ∨ bp = T + 1)
    (hq : (oq < B ∧ bq ≤ T) ∨ bq = T + 1) :
    (bp * B + op < bq * B + oq ↔ bp < bq ∨ (bp = bq ∧ op < oq)) ∧
      (bp * B + op = bq * B + oq ↔ bp = bq ∧ op = oq) := by
  have top : ∀ x, x ≤ T → x * B + B ≤ (T + 1) * B := fun x hx => by
    have := Nat.mul_le_mul_right B (show x + 1 ≤ T + 1 by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  rcases hp with ⟨hop, hbp⟩ | hbp <;> rcases hq with ⟨hoq, hbq⟩ | hbq
  · exact ⟨lvl_lt_iff hop hoq, lvl_eq_iff hop hoq⟩
  · subst hbq; have := top bp hbp; constructor <;> constructor <;> intro h <;> omega
  · subst hbp; have := top bq hbq; constructor <;> constructor <;> intro h <;> omega
  · subst hbp hbq; constructor <;> constructor <;> intro h <;> omega

theorem lvl_lt {p q : GP} (hp : Valid T Q j p) (hq : Valid T Q j q) :
    lvl Q T v p < lvl Q T v q ↔
      blk T v p < blk T v q ∨ (blk T v p = blk T v q ∧ off Q p < off Q q) := by
  obtain ⟨ep, hp'⟩ := lvl_eq (v := v) hp
  obtain ⟨eq, hq'⟩ := lvl_eq (v := v) hq
  rw [ep, eq]; exact (lex_lt hp' hq').1

theorem lvl_eq_iff' {p q : GP} (hp : Valid T Q j p) (hq : Valid T Q j q) :
    lvl Q T v p = lvl Q T v q ↔ blk T v p = blk T v q ∧ off Q p = off Q q := by
  obtain ⟨ep, hp'⟩ := lvl_eq (v := v) hp
  obtain ⟨eq, hq'⟩ := lvl_eq (v := v) hq
  rw [ep, eq]; exact (lex_lt hp' hq').2

theorem wt_le {p : GP} (hp : Valid T Q j p) (hj : j < Q) (hS : 3 * min Q T + 1 ≤ S) :
    wt Q T M p ≤ S := by
  cases p <;> simp only [wt, Valid] at * <;>
    first
      | omega
      | (rename_i i c; have := toNat_le_one (M c i); omega)

/-- Every point is either an absent toggle (base `−1`, level `0`, weight `≤ 1`) or has base
`level·S` with level `≥ 1`. -/
theorem base_cases {p : GP} (hp : Valid T Q j p) (hj : j < Q) :
    (base Q T S v p = -1 ∧ lvl Q T v p = 0 ∧ wt Q T M p ≤ 1) ∨
      (base Q T S v p = ((lvl Q T v p * S : ℕ) : ℤ) ∧ 1 ≤ lvl Q T v p) := by
  cases p <;> simp only [base, lvl, wt, minTVal, minYa, minYl, minYt, minYb, minYr, minYa',
    Valid] at * <;> (try split_ifs) <;> (try simp only [true_and]) <;>
    first | omega | (right; exact Nat.mul_pos (by omega) (by omega))

/-- A cell of `p` below a cell of `q` forces `p`'s level to be below, or equal with `q` of
weight at least 2. -/
theorem base_lt {p q : GP} (hp : Valid T Q j p) (hq : Valid T Q j q) (hj : j < Q)
    (hwq : wt Q T M q ≤ S)
    (h : base Q T S v p < base Q T S v q + (wt Q T M q : ℤ) - 1) :
    lvl Q T v p < lvl Q T v q ∨ (lvl Q T v p = lvl Q T v q ∧ 2 ≤ wt Q T M q) := by
  rcases base_cases (S := S) (M := M) (v := v) hq hj with ⟨hb, hl, hw⟩ | ⟨hbq, hlq⟩
  · rcases base_cases (S := S) (M := M) (v := v) hp hj with ⟨hb', _, _⟩ | ⟨hb', _⟩
    · omega
    · rw [hb'] at h; omega
  · rcases base_cases (S := S) (M := M) (v := v) hp hj with ⟨hb', hl', _⟩ | ⟨hbp, _⟩
    · left; omega
    · rw [hbp, hbq] at h
      exact lvlbase_lt hwq h

/-- A block at a lower level lies entirely below. -/
theorem base_le {p q : GP} (hp : Valid T Q j p) (hq : Valid T Q j q) (hj : j < Q)
    (hwp : wt Q T M p ≤ S) (h : lvl Q T v p < lvl Q T v q) :
    base Q T S v p + (wt Q T M p : ℤ) ≤ base Q T S v q := by
  rcases base_cases (S := S) (M := M) (v := v) hq hj with ⟨_, hl, _⟩ | ⟨hbq, _⟩
  · omega
  · rcases base_cases (S := S) (M := M) (v := v) hp hj with ⟨hb', _, hw'⟩ | ⟨hbp, _⟩
    · rw [hb', hbq]; push_cast; have := Nat.zero_le (lvl Q T v q * S); omega
    · rw [hbp, hbq]; exact lvlbase_le hwp h

/-! ### The array is an expansion of the point list -/

theorem map_eq_flatMap' {α β : Type} (l : List α) (f : α → β) :
    l.map f = l.flatMap (fun x => [f x]) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem expand_leftCol (c : ℕ) :
    expand (base Q T S v) (wt Q T M) (leftCol T c) = minLeftCol Q T S M c := by
  simp only [leftCol, minLeftCol, expand_append, expand_singleton, expand_map]
  simp only [run_eq_cells]; rfl

theorem expand_rightCol (d : ℕ) :
    expand (base Q T S v) (wt Q T M) (rightCol T d) = minRightCol Q T S d := by
  simp only [rightCol, minRightCol, expand_append, expand_singleton, expand_map]
  simp only [run_eq_cells]; rfl

theorem expand_mid : expand (base Q T S v) (wt Q T M) (mid T) = minMid Q T S v := by
  simp only [mid, minMid, expand_flatMap]
  rw [map_eq_flatMap']
  refine flatMap_congr_mem (fun i _ => ?_)
  rw [show [b i, b' i] = [b i] ++ [b' i] from rfl, expand_append, expand_singleton,
    expand_singleton]
  simp [cells, base, wt]

theorem length_minMid : (minMid Q T S v).length = T := by simp [minMid]

/-- The slab of query `j` as an expansion. -/
theorem expand_slab :
    expand (base Q T S v) (wt Q T M) (slab T Q j) =
      (List.range' j (Q - j)).flatMap (minLeftCol Q T S M) ++ minMid Q T S v ++
        (List.range (Q - j)).flatMap (minRightCol Q T S) := by
  simp only [slab, expand_append, expand_flatMap, expand_leftCol, expand_rightCol, expand_mid]

/-- The query cuts out exactly the slab. -/
theorem rangeLis_slab (hT : 0 < T) (hj : j < Q) :
    rangeLis (minArr Q T S M v) (minQL Q T S M j) (minQR Q T S M j) =
      lis (expand (base Q T S v) (wt Q T M) (slab T Q j)) := by
  have h1 : List.range Q = List.range j ++ List.range' j (Q - j) := range_split hj.le
  have h2 : List.range Q = List.range (Q - j) ++ List.range' (Q - j) (Q - (Q - j)) :=
    range_split (Nat.sub_le _ _)
  have hL : minLeft Q T S M = (List.range j).flatMap (minLeftCol Q T S M) ++
      (List.range' j (Q - j)).flatMap (minLeftCol Q T S M) := by
    unfold minLeft
    conv_lhs => rw [h1]
    exact List.flatMap_append
  have hRt : (List.range Q).flatMap (minRightCol Q T S) =
      (List.range (Q - j)).flatMap (minRightCol Q T S) ++
        (List.range' (Q - j) (Q - (Q - j))).flatMap (minRightCol Q T S) := by
    conv_lhs => rw [h2]
    exact List.flatMap_append
  have hV : minVals Q T S M v =
      (List.range j).flatMap (minLeftCol Q T S M) ++
        expand (base Q T S v) (wt Q T M) (slab T Q j) ++
        (List.range' (Q - j) (Q - (Q - j))).flatMap (minRightCol Q T S) := by
    rw [expand_slab, minVals, hL, hRt]
    simp only [List.append_assoc]
  have hne : expand (base Q T S v) (wt Q T M) (slab T Q j) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [expand_slab] at this
    simp only [List.length_append, length_minMid, List.length_nil] at this
    omega
  have hql : minQL Q T S M j = ((List.range j).flatMap (minLeftCol Q T S M)).length := rfl
  have hqr : minQR Q T S M j = ((List.range j).flatMap (minLeftCol Q T S M)).length +
      (expand (base Q T S v) (wt Q T M) (slab T Q j)).length - 1 := by
    rw [minQR, hL, expand_slab]
    simp only [List.length_append, length_minMid]
    omega
  rw [minArr, hV, hql, hqr]
  exact rangeLis_mid _ _ _ hne

end RangeLIS.Lower.MinB
