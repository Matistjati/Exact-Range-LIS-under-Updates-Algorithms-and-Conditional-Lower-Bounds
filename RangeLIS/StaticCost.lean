import RangeLIS.StaticDefs
import RangeLIS.BSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counted cost (proved, no `sorry`)

Blueprint: `BLUEPRINT_2.md` §C. Proof package **F** (independent of correctness: every bound
here holds for ARBITRARY inputs, so no invariant is needed). The unit is defined in
`StaticDefs.lean`. 2026-11-15 (AGENT_REVIEW19 D1, D2): the charges of `sPts`, `msort`, `mtBuild`,
`sKernel`, `sBuild` now cover every pass, so `msort_cost` 3 → 4, `mtBuild_cost` 3 → 5,
`sBuild_cost` 71 → 80; the space bound `sBuild_space` (S6) is new.
-/

namespace RangeLIS

/-- Node levels of a tree. -/
def MTree.depth : MTree → ℕ
  | MTree.nil => 0
  | MTree.leaf _ _ => 0
  | MTree.node _ _ l r => max l.depth r.depth + 1

/-- The longest value list stored in a tree. -/
def MTree.wid : MTree → ℕ
  | MTree.nil => 0
  | MTree.leaf _ _ => 0
  | MTree.node _ rv l r => max rv.size (max l.wid r.wid)

/-- C0. `adv` charges one step per skipped entry, plus one. -/
theorem adv_cost (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
    (adv act t ys need).2 + (adv act t ys need).1.length = ys.length + 1 := by
  induction ys generalizing need with
  | nil => simp [adv]
  | cons e ys ih =>
    simp only [adv]
    split_ifs
    · cases need with
      | zero => simp; omega
      | succ n => have := ih n; simp only [List.length_cons]; omega
    · have := ih need; simp only [List.length_cons]; omega

/-- `rowGo` charges at most `2 |xs| + |ys|` and keeps one entry per row. -/
theorem rowGo_cost (xs ys : TView) :
    (rowGo xs ys).2 ≤ 2 * xs.length + ys.length ∧ (rowGo xs ys).1.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [rowGo]
  | cons e xs ih =>
    obtain ⟨r, hi, c⟩ := e
    simp only [rowGo, List.length_cons]
    have ha := adv_cost colAct r ys (if (passedLt c ys == hi) = true then 1 else 0)
    obtain ⟨h1, h2⟩ := ih (adv colAct r ys (if (passedLt c ys == hi) = true then 1 else 0)).1
    exact ⟨by omega, by omega⟩

/-- `colGo` charges at most `2 |ys| + |xs|` and keeps one entry per column. -/
theorem colGo_cost (ys xs : TView) :
    (colGo ys xs).2 ≤ 2 * ys.length + xs.length ∧ (colGo ys xs).1.length = ys.length := by
  induction ys generalizing xs with
  | nil => simp [colGo]
  | cons e ys ih =>
    obtain ⟨c, hi, ρ⟩ := e
    simp only [colGo, List.length_cons]
    have ha := adv_cost rowAct (c + 1) xs (if (passedGt ρ xs != hi) = true then 1 else 0)
    obtain ⟨h1, h2⟩ := ih (adv rowAct (c + 1) xs (if (passedGt ρ xs != hi) = true then 1 else 0)).1
    exact ⟨by omega, by omega⟩

/-- C1. -/
theorem rowPass_cost (X Y : TView) :
    (rowPass X Y).2 ≤ 4 * X.length + Y.length + 1 ∧ (rowPass X Y).1.length = X.length := by
  have key : ∀ t0, (adv colAct t0 Y 0).2 + (rowGo X.reverse (adv colAct t0 Y 0).1).2 +
      2 * X.length ≤ 4 * X.length + Y.length + 1 ∧
      (rowGo X.reverse (adv colAct t0 Y 0).1).1.reverse.length = X.length := by
    intro t0
    have ha := adv_cost colAct t0 Y 0
    obtain ⟨h1, h2⟩ := rowGo_cost X.reverse (adv colAct t0 Y 0).1
    simp only [List.length_reverse] at h1 h2 ⊢
    exact ⟨by omega, h2⟩
  exact key _

/-- C2. -/
theorem colPass_cost (X Y : TView) :
    (colPass X Y).2 ≤ 2 * X.length + 2 * Y.length + 1 ∧ (colPass X Y).1.length = Y.length := by
  simp only [colPass]
  have ha := adv_cost rowAct 0 X.reverse 0
  obtain ⟨h1, h2⟩ := colGo_cost Y (adv rowAct 0 X.reverse 0).1
  simp only [List.length_reverse] at ha
  exact ⟨by omega, h2⟩

theorem filter_split {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun e => !p e)).length = l.length :=
  (List.length_eq_length_filter_add p).symm

/-- C3a. The product keeps the lengths. -/
theorem ant_length (d lo : ℕ) (A B : View) :
    (ant d lo A B).1.1.length = A.length ∧ (ant d lo A B).1.2.length = B.length := by
  induction d generalizing lo A B with
  | zero => simp only [ant]; split_ifs <;> simp [blank]
  | succ d ih =>
    simp only [ant]
    split_ifs
    · simp [blank]
    · have sA := filter_split A (fun e => oLt e.2 (lo + 2 ^ d))
      have sB := filter_split B (fun e => oGe e.2 (lo + 2 ^ d))
      generalize A.filter (fun e => oLt e.2 (lo + 2 ^ d)) = Al at *
      generalize A.filter (fun e => !oLt e.2 (lo + 2 ^ d)) = Ah at *
      generalize B.filter (fun e => oGe e.2 (lo + 2 ^ d)) = Bh at *
      generalize B.filter (fun e => !oGe e.2 (lo + 2 ^ d)) = Bl at *
      have hl := ih lo Al Bl
      have hh := ih (lo + 2 ^ d) Ah Bh
      rw [(rowPass_cost _ _).2, (colPass_cost _ _).2]
      simp only [mergeL, List.length_merge, tagV, List.length_map]
      omega

/-- **C3 (`ant_cost`).** The product of views with `|A| + |B| = m` points over a middle range
of `2^d` labels costs at most `12 m (d + 1) + 1` steps. -/
theorem ant_cost (d lo : ℕ) (A B : View) :
    (ant d lo A B).2 ≤ 12 * (A.length + B.length) * (d + 1) + 1 := by
  induction d generalizing lo A B with
  | zero =>
    simp only [ant]
    split_ifs <;> omega
  | succ d ih =>
    simp only [ant]
    split_ifs with hE
    · dsimp only; nlinarith
    · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hE
      have hA := List.length_pos_of_ne_nil hE.1
      have hB := List.length_pos_of_ne_nil hE.2
      have sA := filter_split A (fun e => oLt e.2 (lo + 2 ^ d))
      have sB := filter_split B (fun e => oGe e.2 (lo + 2 ^ d))
      generalize A.filter (fun e => oLt e.2 (lo + 2 ^ d)) = Al at *
      generalize A.filter (fun e => !oLt e.2 (lo + 2 ^ d)) = Ah at *
      generalize B.filter (fun e => oGe e.2 (lo + 2 ^ d)) = Bh at *
      generalize B.filter (fun e => !oGe e.2 (lo + 2 ^ d)) = Bl at *
      have hl := ih lo Al Bl
      have hh := ih (lo + 2 ^ d) Ah Bh
      have ll := ant_length d lo Al Bl
      have lh := ant_length d (lo + 2 ^ d) Ah Bh
      generalize ant d lo Al Bl = pl at *
      generalize ant d (lo + 2 ^ d) Ah Bh = ph at *
      have r := (rowPass_cost (mergeL (tagV false pl.1.1) (tagV true ph.1.1))
        (mergeL (tagV false pl.1.2) (tagV true ph.1.2))).1
      have k := (colPass_cost (mergeL (tagV false pl.1.1) (tagV true ph.1.1))
        (mergeL (tagV false pl.1.2) (tagV true ph.1.2))).1
      have lX : (mergeL (tagV false pl.1.1) (tagV true ph.1.1)).length = Al.length + Ah.length := by
        simp [mergeL, tagV, ll.1, lh.1]
      have lY : (mergeL (tagV false pl.1.2) (tagV true ph.1.2)).length = Bl.length + Bh.length := by
        simp [mergeL, tagV, ll.2, lh.2]
      rw [lX, lY] at r k
      dsimp only
      have e : (Al.length + Bl.length) * (d + 1) + (Ah.length + Bh.length) * (d + 1) =
          (A.length + B.length) * (d + 1) := by rw [← sA, ← sB]; ring
      nlinarith

/-- C4a. -/
theorem kern_length (fuel d : ℕ) (E : List ℕ) :
    (kern fuel d E).1.1.length = E.length ∧ (kern fuel d E).1.2.length = E.length := by
  induction fuel generalizing E with
  | zero => simp [kern]
  | succ f ih =>
    simp only [kern]
    split_ifs
    · simp
    · have hc := ih (E.take (E.length / 2))
      have hu := ih (E.drop (E.length / 2))
      rw [(ant_length _ _ _ _).1, (ant_length _ _ _ _).2]
      simp only [mergeL, diagV, List.length_merge, List.length_map, hc.1, hc.2, hu.1, hu.2,
        List.length_take, List.length_drop]
      omega

/-- C4 (`kern_cost`). Holds for every fuel, but for `fuel < E.length` the count leaves out up to
`2 * E.length` work (the fuel-0 base case maps over `E` for one step); `sKernel` calls `kern` with
`fuel = E.length`, where that case is reached only with the empty list. -/
theorem kern_cost (fuel d L : ℕ) (E : List ℕ) (hL : E.length ≤ 2 ^ L) :
    (kern fuel d E).2 ≤ 31 * E.length * (d + 1) * L + 1 := by
  induction fuel generalizing E L with
  | zero => simp [kern]
  | succ f ih =>
    simp only [kern]
    split_ifs with hm
    · omega
    · obtain _ | L := L
      · simp at hL; omega
      have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rw [hp] at hL
      have ta : (E.take (E.length / 2)).length = E.length / 2 := by
        simp only [List.length_take]; omega
      have da : (E.drop (E.length / 2)).length = E.length - E.length / 2 := by
        simp only [List.length_drop]
      have hc := ih L (E.take (E.length / 2)) (by omega)
      have hu := ih L (E.drop (E.length / 2)) (by omega)
      have lc := kern_length f d (E.take (E.length / 2))
      have lu := kern_length f d (E.drop (E.length / 2))
      rw [ta] at hc lc
      rw [da] at hu lu
      generalize kern f d (E.take (E.length / 2)) = c at *
      generalize kern f d (E.drop (E.length / 2)) = u at *
      have hp := ant_cost d 0 (mergeL c.1.1 (diagV u.1.1)) (mergeL u.1.2 (diagV c.1.2))
      have lX : (mergeL c.1.1 (diagV u.1.1)).length = E.length := by
        simp only [mergeL, diagV, List.length_merge, List.length_map, lc.1, lu.1]; omega
      have lY : (mergeL u.1.2 (diagV c.1.2)).length = E.length := by
        simp only [mergeL, diagV, List.length_merge, List.length_map, lc.2, lu.2]; omega
      rw [lX, lY] at hp
      dsimp only
      have e : E.length / 2 * (d + 1) * L + (E.length - E.length / 2) * (d + 1) * L =
          E.length * (d + 1) * L := by
        rw [← add_mul, ← add_mul]; congr 2; omega
      have m2 : 2 ≤ E.length := by omega
      nlinarith

/-- C5. -/
theorem msort_cost {α : Type} (le : α → α → Bool) (fuel L : ℕ) (l : List α)
    (hL : l.length ≤ 2 ^ L) : (msort le fuel l).2 ≤ 4 * l.length * L + 1 := by
  induction fuel generalizing l L with
  | zero => simp [msort]
  | succ f ih =>
    simp only [msort]
    split_ifs with hm
    · dsimp only; omega
    · obtain _ | L := L
      · simp at hL; omega
      have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rw [hp] at hL
      have ta : (l.take (l.length / 2)).length = l.length / 2 := by
        simp only [List.length_take]; omega
      have da : (l.drop (l.length / 2)).length = l.length - l.length / 2 := by
        simp only [List.length_drop]
      have hc := ih L (l.take (l.length / 2)) (by omega)
      have hu := ih L (l.drop (l.length / 2)) (by omega)
      rw [ta] at hc
      rw [da] at hu
      dsimp only
      have e : l.length / 2 * L + (l.length - l.length / 2) * L = l.length * L := by
        rw [← add_mul]; congr 1; omega
      nlinarith

/-- `msort` keeps the length (used for the build's count). -/
theorem msort_length {α : Type} (le : α → α → Bool) (fuel : ℕ) (l : List α) :
    (msort le fuel l).1.length = l.length := by
  induction fuel generalizing l with
  | zero => simp [msort]
  | succ f ih =>
    simp only [msort]
    split_ifs
    · rfl
    · simp only [List.length_merge, ih, List.length_take, List.length_drop]; omega

/-- All of C5 for `mtBuild`, with the length of the returned value list. -/
theorem mtBuild_aux (fuel L : ℕ) (P : List (ℕ × ℕ)) (hL : P.length ≤ 2 ^ L) :
    (mtBuild fuel P).2 ≤ 5 * P.length * L + 1 ∧ (mtBuild fuel P).1.1.depth ≤ L ∧
    (mtBuild fuel P).1.1.wid ≤ P.length ∧ (mtBuild fuel P).1.2.length ≤ P.length := by
  induction fuel generalizing P L with
  | zero => simp [mtBuild, MTree.depth, MTree.wid]
  | succ f ih =>
    rcases P with _ | ⟨p, _ | ⟨q, P⟩⟩
    · simp [mtBuild, MTree.depth, MTree.wid]
    · simp [mtBuild, MTree.depth, MTree.wid]
    · simp only [mtBuild]
      generalize hQ : p :: q :: P = Q at *
      have m2 : 2 ≤ Q.length := by rw [← hQ]; simp
      obtain _ | L := L
      · simp at hL; omega
      have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rw [hp] at hL
      have ta : (Q.take (Q.length / 2)).length = Q.length / 2 := by
        simp only [List.length_take]; omega
      have da : (Q.drop (Q.length / 2)).length = Q.length - Q.length / 2 := by
        simp only [List.length_drop]
      have hc := ih L (Q.take (Q.length / 2)) (by omega)
      have hu := ih L (Q.drop (Q.length / 2)) (by omega)
      rw [ta] at hc
      rw [da] at hu
      generalize mtBuild f (Q.take (Q.length / 2)) = c at *
      generalize mtBuild f (Q.drop (Q.length / 2)) = u at *
      obtain ⟨c1, c2, c3, c4⟩ := hc
      obtain ⟨u1, u2, u3, u4⟩ := hu
      simp only [MTree.depth, MTree.wid, List.length_merge, List.size_toArray]
      refine ⟨?_, by omega, by omega, by omega⟩
      have e : Q.length / 2 * L + (Q.length - Q.length / 2) * L = Q.length * L := by
        rw [← add_mul]; congr 1; omega
      nlinarith

/-- C5. -/
theorem mtBuild_cost (fuel L : ℕ) (P : List (ℕ × ℕ)) (hL : P.length ≤ 2 ^ L) :
    (mtBuild fuel P).2 ≤ 5 * P.length * L + 1 ∧ (mtBuild fuel P).1.1.depth ≤ L ∧
    (mtBuild fuel P).1.1.wid ≤ P.length := by
  obtain ⟨h1, h2, h3, -⟩ := mtBuild_aux fuel L P hL
  exact ⟨h1, h2, h3⟩

/-- C7a. One count: one binary search per node level. -/
theorem mtQuery_cost (T : MTree) (l t : ℕ) :
    (mtQuery T l t).2 ≤ T.depth * (Nat.log 2 T.wid + 2) + 1 := by
  induction T with
  | nil => simp [mtQuery]
  | leaf s v => simp [mtQuery]
  | node sp rv L R ihL ihR =>
    simp only [mtQuery, MTree.depth, MTree.wid]
    have wL : Nat.log 2 L.wid ≤ Nat.log 2 (max rv.size (max L.wid R.wid)) :=
      Nat.log_mono_right (by omega)
    have wR : Nat.log 2 R.wid ≤ Nat.log 2 (max rv.size (max L.wid R.wid)) :=
      Nat.log_mono_right (by omega)
    have wv : Nat.log 2 rv.size ≤ Nat.log 2 (max rv.size (max L.wid R.wid)) :=
      Nat.log_mono_right (by omega)
    generalize Nat.log 2 (max rv.size (max L.wid R.wid)) = W at *
    have dL : L.depth * (Nat.log 2 L.wid + 2) ≤ max L.depth R.depth * (W + 2) :=
      Nat.mul_le_mul (le_max_left _ _) (by omega)
    have dR : R.depth * (Nat.log 2 R.wid + 2) ≤ max L.depth R.depth * (W + 2) :=
      Nat.mul_le_mul (le_max_right _ _) (by omega)
    split_ifs
    · have hb := bsearch_probes (fun i => decide (t < rv.getD i 0)) 0 rv.size
      simp only [Nat.sub_zero] at hb
      dsimp only
      nlinarith
    · dsimp only
      nlinarith

/-- The kernel stage of the build: its count, and the row view has at most `n` entries. -/
theorem sKernel_cost (a : Arr) :
    (sKernel a).2 ≤ 6 * a.length + 1 + 4 * (sPts a).1.length * (Nat.log 2 a.length + 1) + 1 +
      (31 * (sPts a).1.length * (Nat.log 2 a.length + 1 + 1) * (Nat.log 2 a.length + 1) + 1) ∧
    (sKernel a).1.1.length = (sPts a).1.length ∧ (sPts a).1.length ≤ a.length := by
  have hP2 : (sPts a).2 = 2 * a.length + 1 := rfl
  have hP1 : (sPts a).1.length ≤ a.length := by
    simp only [sPts]
    exact (List.length_filterMap_le _ _).trans (by simp)
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  simp only [sKernel]
  generalize sPts a = P at *
  have hS := msort_cost keyLe P.1.length (Nat.log 2 a.length + 1) P.1 (by omega)
  have lS := msort_length keyLe P.1.length P.1
  generalize msort keyLe P.1.length P.1 = S at *
  have lE : (S.1.map (fun p => p.1 + 1)).length = P.1.length := by simp [lS]
  generalize S.1.map (fun p => p.1 + 1) = E at *
  have hk := kern_cost E.length (Nat.log 2 a.length + 1) (Nat.log 2 a.length + 1) E (by omega)
  have lk := (kern_length E.length (Nat.log 2 a.length + 1) E).1
  generalize kern E.length (Nat.log 2 a.length + 1) E = k at *
  rw [lE] at hk lk
  refine ⟨?_, lk, hP1⟩
  omega

/-- **C6 (`sBuild_cost`).** -/
theorem sBuild_cost (a : Arr) :
    (sBuild a).2 ≤ 80 * (a.length + 1) * (Nat.log 2 a.length + 1) ^ 2 := by
  obtain ⟨hk, hlen, hP⟩ := sKernel_cost a
  simp only [sBuild]
  have lV : ((sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1)))).length ≤
      a.length := by simp only [List.length_map]; omega
  generalize (sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1))) = V at *
  generalize (sKernel a).2 = K at *
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  generalize Nat.log 2 a.length = lam at *
  have hT := (mtBuild_cost V.length (lam + 1) V (by omega)).1
  generalize (mtBuild V.length V).2 = T at *
  generalize V.length = m at *
  generalize a.length = n at *
  have h1 : m * (lam + 1) ≤ n * (lam + 1) := Nat.mul_le_mul_right _ lV
  have h2 : m * (lam + 1 + 1) * (lam + 1) ≤ n * (lam + 1 + 1) * (lam + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lV)
  nlinarith

/-- **C7 (`sQuery_cost`).** -/
theorem sQuery_cost (a : Arr) (l r : ℕ) :
    (sQuery (sBuild a).1 l r).2 ≤ 7 * (Nat.log 2 a.length + 1) ^ 2 := by
  obtain ⟨-, hlen, hP⟩ := sKernel_cost a
  simp only [sQuery, sBuild]
  have lV : ((sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1)))).length ≤
      a.length := by simp only [List.length_map]; omega
  generalize (sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1))) = V at *
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  obtain ⟨-, hd, hw⟩ := mtBuild_cost V.length (Nat.log 2 a.length + 1) V (by omega)
  generalize (mtBuild V.length V).1.1 = T at *
  have q1 := mtQuery_cost T l (min (r + 1) a.length)
  have q2 := mtQuery_cost T (min (r + 1) a.length) (min (r + 1) a.length)
  have hlog : Nat.log 2 T.wid ≤ Nat.log 2 a.length := Nat.log_mono_right (by omega)
  have hm : T.depth * (Nat.log 2 T.wid + 2) ≤
      (Nat.log 2 a.length + 1) * (Nat.log 2 a.length + 2) := Nat.mul_le_mul hd (by omega)
  nlinarith

/-! ### Space (S6 of AGENT_REVIEW19) -/

/-- Space of a tree, in stored natural numbers: a leaf stores `s` and `v` (2); a node stores
`sp` and the `rv.size` entries of its array (`1 + rv.size`). Pointers and array headers are a
constant number of words per node, and a tree built from `m ≥ 1` points has `m − 1` nodes and
`m` leaves, so the word count is `cells + O(m)` (at most `cells + 8m` in Lean's object layout). Proof-only. -/
def MTree.cells : MTree → ℕ
  | MTree.nil => 0
  | MTree.leaf _ _ => 2
  | MTree.node _ rv l r => 1 + rv.size + l.cells + r.cells

/-- A tree over `m ≤ 2^L` points stores at most `m (L + 2)` numbers: every point is stored once
per level at most (as a right child's value) plus twice in its leaf. -/
theorem mtBuild_cells (fuel L : ℕ) (P : List (ℕ × ℕ)) (hL : P.length ≤ 2 ^ L) :
    (mtBuild fuel P).1.1.cells ≤ P.length * (L + 2) := by
  induction fuel generalizing P L with
  | zero => simp [mtBuild, MTree.cells]
  | succ f ih =>
    rcases P with _ | ⟨p, _ | ⟨q, P⟩⟩
    · simp [mtBuild, MTree.cells]
    · simp [mtBuild, MTree.cells]
    · simp only [mtBuild]
      generalize hQ : p :: q :: P = Q at *
      have m2 : 2 ≤ Q.length := by rw [← hQ]; simp
      obtain _ | L := L
      · simp at hL; omega
      have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      rw [hp] at hL
      have ta : (Q.take (Q.length / 2)).length = Q.length / 2 := by
        simp only [List.length_take]; omega
      have da : (Q.drop (Q.length / 2)).length = Q.length - Q.length / 2 := by
        simp only [List.length_drop]
      have hc := ih L (Q.take (Q.length / 2)) (by omega)
      have hu := ih L (Q.drop (Q.length / 2)) (by omega)
      have hv := (mtBuild_aux f L (Q.drop (Q.length / 2)) (by omega)).2.2.2
      rw [ta] at hc
      rw [da] at hu hv
      generalize mtBuild f (Q.take (Q.length / 2)) = c at *
      generalize mtBuild f (Q.drop (Q.length / 2)) = u at *
      simp only [MTree.cells, List.size_toArray]
      have e : Q.length / 2 * (L + 2) + (Q.length - Q.length / 2) * (L + 2) =
          Q.length * (L + 2) := by
        rw [← add_mul]; congr 1; omega
      have e2 : Q.length * (L + 1 + 2) = Q.length * (L + 2) + Q.length := by ring
      rw [e2]
      omega

/-- **S6 (`sBuild_space`).** The index stores `O(n log n)` numbers. -/
theorem sBuild_space (a : Arr) :
    (sBuild a).1.tree.cells ≤ 2 * (a.length + 1) * (Nat.log 2 a.length + 1) := by
  obtain ⟨-, hlen, hP⟩ := sKernel_cost a
  simp only [sBuild]
  have lV : ((sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1)))).length ≤
      a.length := by simp only [List.length_map]; omega
  generalize (sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1))) = V at *
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  have hc := mtBuild_cells V.length (Nat.log 2 a.length + 1) V (by omega)
  generalize (mtBuild V.length V).1.1.cells = c at *
  generalize V.length = m at *
  generalize Nat.log 2 a.length = lam at *
  generalize a.length = n at *
  have h1 : m * (lam + 1 + 2) ≤ n * (lam + 3) := Nat.mul_le_mul lV (by omega)
  rcases lam with _ | lam
  · -- `n ≤ 1`
    simp at hn; nlinarith
  · nlinarith

end RangeLIS
