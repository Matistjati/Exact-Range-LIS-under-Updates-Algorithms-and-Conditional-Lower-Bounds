import RangeLIS.Lower.BandADefs
import RangeLIS.Lower.Grid

/-!
# Proof of the band gadget formula, part 1: points, levels, the slab, row sums

No registry statement lives here; the statements are in `BandA.lean`.
`BP` names the weighted points: `l i m` / `r i m` the left / right segment of band `i` in
row `m`, and `c i`, `c' i` the two blocks of centre `i` (weights `1 + v_i` and `1 − v_i`
at the same level, together the two cells `(y_i, y_i + v_i)`).
-/

namespace RangeLIS.Lower.Band
open RangeLIS.Lower

inductive BP where
  | l (i m : ℕ)
  | c (i : ℕ)
  | c' (i : ℕ)
  | r (i m : ℕ)
  deriving DecidableEq

open BP

/-- The points inside query `j`: left rows `j … C−1`, the centre, right rows `C−1 … j`. -/
def slab (R C j : ℕ) : List BP :=
  (List.range' j (C - j)).flatMap (fun m => (List.range R).reverse.map (fun i => l i m)) ++
  (List.range R).reverse.flatMap (fun i => [c i, c' i]) ++
  (List.range' j (C - j)).reverse.flatMap (fun m => (List.range R).reverse.map (fun i => r i m))

/-- Position key (compared lexicographically). -/
def ord (R C : ℕ) : BP → ℕ × ℕ × ℕ
  | l i m => (m, R - i, 0)
  | c i => (C, R - i, 0)
  | c' i => (C, R - i, 1)
  | r i m => (2 * C + 1 - m, R - i, 0)

def Before (R C : ℕ) (p q : BP) : Prop :=
  (ord R C p).1 < (ord R C q).1 ∨ ((ord R C p).1 = (ord R C q).1 ∧
    ((ord R C p).2.1 < (ord R C q).2.1 ∨
      ((ord R C p).2.1 = (ord R C q).2.1 ∧ (ord R C p).2.2 < (ord R C q).2.2)))

def Valid (R C j : ℕ) : BP → Prop
  | l i m => i < R ∧ j ≤ m ∧ m < C
  | c i => i < R
  | c' i => i < R
  | r i m => i < R ∧ j ≤ m ∧ m < C

theorem valid_of_mem {R C j : ℕ} {p : BP} (hp : p ∈ slab R C j) : Valid R C j p := by
  simp only [slab, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_range'_1, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (⟨m, hm, i, hi, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨m, hm, i, hi, rfl⟩ <;>
    simp only [Valid] <;> omega

theorem pairwise_before_slab (R C j : ℕ) : (slab R C j).Pairwise (Before R C) := by
  simp only [slab, List.pairwise_append, List.pairwise_flatMap, List.pairwise_map,
    List.pairwise_reverse, pairwise_range_iff, pairwise_range'_iff, List.pairwise_cons,
    List.Pairwise.nil, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_flatMap, List.mem_reverse, List.mem_range, List.mem_range'_1,
    List.not_mem_nil, Before, ord, false_imp_iff, implies_true, and_true, true_and]
  repeat' (first | apply And.intro | intro _)
  all_goals omega

/-- Value slot of a point. -/
def lvl (C : ℕ) : BP → ℕ
  | l i m => bandYl C i m
  | c i => bandYc C i
  | c' i => bandYc C i
  | r i m => bandYr C i m

def wt (R : ℕ) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) : BP → ℕ
  | l i m => 3 * (i + 1) + (Lb m i).toNat
  | c i => 1 + (v i).toNat
  | c' i => (!v i).toNat
  | r i m => 3 * (R - i) + (Rb m i).toNat

def base (C W : ℕ) (p : BP) : ℤ := ((lvl C p * W : ℕ) : ℤ)

def blk : BP → ℕ
  | l i _ => i
  | c i => i
  | c' i => i
  | r i _ => i + 1

def off (C : ℕ) : BP → ℕ
  | l _ m => C + m
  | c _ => 2 * C
  | c' _ => 2 * C
  | r _ m => C - 1 - m

variable {R C W : ℕ} {Lb Rb : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

theorem lvl_eq {p : BP} (hp : Valid R C j p) : lvl C p = blk p * (2 * C + 1) + off C p := by
  cases p <;> simp only [lvl, blk, off, bandYl, bandYc, bandYr, Valid] at * <;> omega

theorem off_lt {p : BP} (hp : Valid R C j p) : off C p < 2 * C + 1 := by
  cases p <;> simp only [off, Valid] at * <;> omega

theorem lvl_lt {p q : BP} (hp : Valid R C j p) (hq : Valid R C j q) :
    lvl C p < lvl C q ↔ blk p < blk q ∨ (blk p = blk q ∧ off C p < off C q) := by
  rw [lvl_eq hp, lvl_eq hq]; exact lvl_lt_iff (off_lt hp) (off_lt hq)

theorem lvl_eq_iff' {p q : BP} (hp : Valid R C j p) (hq : Valid R C j q) :
    lvl C p = lvl C q ↔ blk p = blk q ∧ off C p = off C q := by
  rw [lvl_eq hp, lvl_eq hq]; exact lvl_eq_iff (off_lt hp) (off_lt hq)

theorem wt_le {p : BP} (hp : Valid R C j p) (hR : 0 < R) (hW : 3 * R + 1 ≤ W) :
    wt R Lb Rb v p ≤ W := by
  cases p <;> simp only [wt, Valid] at * <;>
    first
      | (rename_i i m; have := toNat_le_one (Lb m i); have := toNat_le_one (Rb m i); omega)
      | (rename_i i; have := toNat_le_one (v i); have := toNat_le_one (!v i); omega)

/-! ### The array is an expansion of the point list -/

theorem cells_eq_run (p : BP) :
    cells (base C W) (wt R Lb Rb v) p = run W (lvl C p) (wt R Lb Rb v p) := by
  rw [run_eq_cells]; rfl

theorem expand_leftRow (m : ℕ) :
    expand (base C W) (wt R Lb Rb v) ((List.range R).reverse.map (fun i => l i m)) =
      bandLeftRow R C W Lb m := by
  simp only [bandLeftRow, expand_map, cells_eq_run, lvl, wt]

theorem expand_rightRow (m : ℕ) :
    expand (base C W) (wt R Lb Rb v) ((List.range R).reverse.map (fun i => r i m)) =
      bandRightRow R C W Rb m := by
  simp only [bandRightRow, expand_map, cells_eq_run, lvl, wt]

theorem expand_mid :
    expand (base C W) (wt R Lb Rb v) ((List.range R).reverse.flatMap (fun i => [c i, c' i])) =
      bandMid R C W v := by
  simp only [bandMid, expand_flatMap]
  refine flatMap_congr_mem (fun i _ => ?_)
  rw [show [c i, c' i] = [c i] ++ [c' i] from rfl, expand_append, expand_singleton,
    expand_singleton, cells_eq_run, cells_eq_run]
  cases hv : v i <;> simp [lvl, wt, hv, run, List.range_succ]

theorem length_bandMid : (bandMid R C W v).length = 2 * R := by
  simp only [bandMid, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.length_reverse, List.length_range, List.sum_replicate_nat]
  omega

theorem expand_slab :
    expand (base C W) (wt R Lb Rb v) (slab R C j) =
      (List.range' j (C - j)).flatMap (bandLeftRow R C W Lb) ++ bandMid R C W v ++
        (List.range' j (C - j)).reverse.flatMap (bandRightRow R C W Rb) := by
  rw [slab, expand_append, expand_append, expand_mid, expand_flatMap, expand_flatMap]
  simp only [expand_leftRow, expand_rightRow]

theorem filter_ge (hj : j ≤ C) :
    (List.range C).reverse.filter (fun m => decide (j ≤ m)) = (List.range' j (C - j)).reverse := by
  rw [List.filter_reverse, range_split hj, List.filter_append]
  congr 1
  have h1 : (List.range j).filter (fun m => decide (j ≤ m)) = [] :=
    List.filter_eq_nil_iff.2 (fun m hm => by simp at hm ⊢; omega)
  have h2 : (List.range' j (C - j)).filter (fun m => decide (j ≤ m)) = List.range' j (C - j) :=
    List.filter_eq_self.2 (fun m hm => by simp [List.mem_range'_1] at hm ⊢; omega)
  rw [h1, h2, List.nil_append]

/-- The query cuts out exactly the slab. -/
theorem rangeLis_slab (hR : 0 < R) (hj : j < C) :
    rangeLis (bandArr R C W Lb Rb v) (bandQL R C W Lb j) (bandQR R C W Lb Rb j) =
      lis (expand (base C W) (wt R Lb Rb v) (slab R C j)) := by
  have h1 : List.range C = List.range j ++ List.range' j (C - j) := range_split hj.le
  have hL : bandLeft R C W Lb = (List.range j).flatMap (bandLeftRow R C W Lb) ++
      (List.range' j (C - j)).flatMap (bandLeftRow R C W Lb) := by
    unfold bandLeft
    conv_lhs => rw [h1]
    exact List.flatMap_append
  have hRt : (List.range C).reverse.flatMap (bandRightRow R C W Rb) =
      (List.range' j (C - j)).reverse.flatMap (bandRightRow R C W Rb) ++
        (List.range j).reverse.flatMap (bandRightRow R C W Rb) := by
    conv_lhs => rw [h1, List.reverse_append]
    exact List.flatMap_append
  have hV : bandVals R C W Lb Rb v =
      (List.range j).flatMap (bandLeftRow R C W Lb) ++
        expand (base C W) (wt R Lb Rb v) (slab R C j) ++
        (List.range j).reverse.flatMap (bandRightRow R C W Rb) := by
    rw [expand_slab, bandVals, hL, hRt]
    simp only [List.append_assoc]
  have hne : expand (base C W) (wt R Lb Rb v) (slab R C j) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [expand_slab] at this
    simp only [List.length_append, length_bandMid, List.length_nil] at this
    omega
  have hql : bandQL R C W Lb j = ((List.range j).flatMap (bandLeftRow R C W Lb)).length := rfl
  have hqr : bandQR R C W Lb Rb j = ((List.range j).flatMap (bandLeftRow R C W Lb)).length +
      (expand (base C W) (wt R Lb Rb v) (slab R C j)).length - 1 := by
    rw [bandQR, filter_ge hj.le, hL, expand_slab]
    simp only [List.length_append, length_bandMid]
    omega
  rw [bandArr, hV, hql, hqr]
  exact rangeLis_mid _ _ _ hne

/-! ### Row sums of the bumps -/

/-- `Σ_{j ≤ m' < m} f m'` (as 0/1). -/
def sumRows (f : ℕ → Bool) (j m : ℕ) : ℕ :=
  ((List.range' j (m - j)).map (fun m' => (f m').toNat)).sum

theorem sumRows_self (f : ℕ → Bool) (j : ℕ) : sumRows f j j = 0 := by simp [sumRows]

theorem sumRows_succ (f : ℕ → Bool) {j m : ℕ} (h : j ≤ m) :
    sumRows f j (m + 1) = sumRows f j m + (f m).toNat := by
  unfold sumRows
  rw [show m + 1 - j = (m - j) + 1 by omega, List.range'_concat, List.map_append,
    List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.one_mul]
  rw [show j + (m - j) = m by omega]; omega

theorem sumRows_mono (f : ℕ → Bool) {j m m' : ℕ} (hj : j ≤ m) (h : m ≤ m') :
    sumRows f j m ≤ sumRows f j m' := by
  induction h with
  | refl => exact le_refl _
  | step h ih => rw [sumRows_succ f (hj.trans h)]; omega

theorem sumRows_le (f : ℕ → Bool) {j m : ℕ} (hj : j ≤ m) : sumRows f j m ≤ m - j := by
  induction hj with
  | refl => simp [sumRows_self]
  | step h ih =>
    rename_i m
    have h' : j ≤ m := h
    rw [sumRows_succ f h']; have := toNat_le_one (f m); omega

/-- Telescoping: `Σ_{j ≤ m < C} (Lb + Rb) = (C − j) + M[j][i]`. -/
theorem sumRows_split {M : ℕ → ℕ → Bool} (hs : BandSplit R C M Lb Rb) {i : ℕ} (hi : i < R)
    (hj : j < C) :
    sumRows (fun m => Lb m i) j C + sumRows (fun m => Rb m i) j C = (C - j) + (M j i).toNat := by
  have key : ∀ d, j + d ≤ C →
      sumRows (fun m => Lb m i) j (j + d) + sumRows (fun m => Rb m i) j (j + d) +
        (bandM C M (j + d) i).toNat = d + (M j i).toNat := by
    intro d
    induction d with
    | zero => intro _; simp [sumRows_self, bandM, hj]
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hs (j + d) i (by omega) hi
      have h3 : (bandM C M (j + d) i).toNat = (M (j + d) i).toNat := by
        simp [bandM, show j + d < C by omega]
      rw [show j + (d + 1) = j + d + 1 by omega, sumRows_succ _ (Nat.le_add_right j d),
        sumRows_succ _ (Nat.le_add_right j d)]
      omega
  have := key (C - j) (by omega)
  rw [show j + (C - j) = C by omega] at this
  simp [bandM] at this
  omega

end RangeLIS.Lower.Band
