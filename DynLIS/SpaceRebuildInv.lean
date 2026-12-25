import DynLIS.SpaceRebuild
import DynLIS.PrefixQueryInv
import DynLIS.CostStep

/-!
# Proof machinery for Lemma G (part 1): the pass, step 3's fold, the assignment on `TState`

Not trusted: every statement here is a step towards the statements of
`SpaceRebuildCorrect.lean`.

* `buildVersions_ok`: the patience pass returns exact roots, visits at most `passBound` nodes
  and scans at most `scanBound` slots and blocks; it reads only `b` and `arr`
  (`buildVersions_congr`).
* `foldl_gStep_fst`, `foldl_gStep_cost`: step 3 on the versions.
* `updateTO`: the assignment at the level of `TState` (the ghost state of the proofs). The
  model with explicit tails trees (`updateO`) refines it, and so does the structure with
  versions (`SpaceRebuildRun.lean`).
-/

namespace DynLIS

open _root_.Ordnode

/-! ### The patience pass -/

theorem length_take_succ_mul (a : Arr) (b j : ℕ) :
    (a.take ((j + 1) * b)).length = (a.take (j * b)).length + ((a.drop (j * b)).take b).length := by
  rw [show (j + 1) * b = j * b + b by ring, List.take_add, List.length_append]

theorem foldl_buildStep (s : State) (j : ℕ) (hj : j ≤ numBlocks s) :
    let p := (List.range j).foldl (buildStep s) ⟨Ordnode.nil, [Ordnode.nil], 0, 0⟩
    p.roots.length = j + 1 ∧ p.roots.getD j Ordnode.nil = p.cur ∧
      (∀ k ≤ j, Valid (p.roots.getD k Ordnode.nil) ∧
        tset (p.roots.getD k Ordnode.nil) = patience (vals (s.arr.take (k * s.b)))) ∧
      p.work ≤ (vals (s.arr.take (j * s.b))).length *
        (3 * (3 * Nat.log 2 (s.arr.length + s.b + 1) + 9)) ∧
      p.scan = (s.arr.take (j * s.b)).length + j := by
  induction j with
  | zero =>
    refine ⟨rfl, rfl, fun k hk => ?_, Nat.zero_le _, by simp⟩
    obtain rfl : k = 0 := by omega
    exact ⟨valid_nil, by simp [patience, vals, tset]⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    set p := (List.range j).foldl (buildStep s) ⟨Ordnode.nil, [Ordnode.nil], 0, 0⟩ with hp
    simp only [List.foldl_cons, List.foldl_nil, buildStep]
    obtain ⟨hv, hset⟩ := h3 j le_rfl
    rw [h2] at hv hset
    have hl := lemma81 (blk s (j + 1)) p.cur hv
    have hnew : tset (treeReplay (blk s (j + 1)) p.cur).t =
        patience (vals (s.arr.take ((j + 1) * s.b))) := by
      rw [hl.2.1, phiFold_eq, hset, ← patience_append, vals_take_succ_mul]
      rfl
    refine ⟨by simp [h1], ?_, fun k hk => ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h1]
      simp
    · rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact h3 k (by omega)
      · obtain rfl : k = j + 1 := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h1]
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact ⟨hl.1, hnew⟩
    · have hw := hl.2.2.2.2.2.2.2.2
      have hsz : size p.cur ≤ s.arr.length := by
        rw [size_eq_card hv, hset, ← lis_eq_card_patience]
        refine (lis_le_length _).trans ?_
        unfold vals
        exact (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)
      have hbl := blk_length_le s (j + 1)
      have hlog : Nat.log 2 (size p.cur + (blk s (j + 1)).length + 1) ≤
          Nat.log 2 (s.arr.length + s.b + 1) := Nat.log_mono_right (by omega)
      have hmul : (blk s (j + 1)).length *
          (3 * (3 * Nat.log 2 (size p.cur + (blk s (j + 1)).length + 1) + 9)) ≤
          (blk s (j + 1)).length * (3 * (3 * Nat.log 2 (s.arr.length + s.b + 1) + 9)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hlen : (vals (s.arr.take ((j + 1) * s.b))).length =
          (vals (s.arr.take (j * s.b))).length + (blk s (j + 1)).length := by
        rw [vals_take_succ_mul, List.length_append]
        rfl
      rw [hlen, Nat.add_mul]
      omega
    · rw [h5, length_take_succ_mul]
      omega

/-- The pass returns `K + 1` exact roots, visits at most `passBound` nodes, and its scan count
is at most `scanBound`. -/
theorem buildVersions_ok (s : State) :
    (buildVersions s).roots.length = numBlocks s + 1 ∧
      (∀ k ≤ numBlocks s, Valid ((buildVersions s).roots.getD k Ordnode.nil) ∧
        tset ((buildVersions s).roots.getD k Ordnode.nil) =
          patience (vals (s.arr.take (k * s.b)))) ∧
      (buildVersions s).work ≤ passBound s.arr.length s.b ∧
      (buildVersions s).scan ≤ scanBound s.arr.length s.b := by
  obtain ⟨h1, -, h3, h4, h5⟩ := foldl_buildStep s (numBlocks s) le_rfl
  refine ⟨h1, h3, h4.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · unfold vals
    exact (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)
  · have e : (buildVersions s).scan =
        (s.arr.take (numBlocks s * s.b)).length + numBlocks s := h5
    have := List.length_take_le' (numBlocks s * s.b) s.arr
    rw [e]
    unfold scanBound
    exact Nat.add_le_add this le_rfl

/-- The pass reads only `b` and `arr`. -/
theorem buildVersions_congr (s s' : State) (hb : s.b = s'.b) (harr : s.arr = s'.arr) :
    buildVersions s = buildVersions s' := by
  obtain ⟨b, arr, t, W, c⟩ := s
  obtain ⟨b', arr', t', W', c'⟩ := s'
  simp only at hb harr
  subst hb harr
  rfl

/-- The roots of the pass are tails trees for a state satisfying `Inv`. -/
theorem ttRel_buildVersions {s : State} (h : Inv s) :
    TTRel (buildVersions s).roots s.tails := by
  obtain ⟨h1, h3, -, -⟩ := buildVersions_ok s
  refine ⟨by rw [h1, h.len], fun k => ?_⟩
  by_cases hk : k ≤ numBlocks s
  · rw [h.tails k hk]
    exact h3 k hk
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h1]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.len]; omega)]
    exact ⟨valid_nil, rfl⟩

/-! ### Step 3 on the versions -/

theorem foldl_gStep_fst (del : Bool) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c : ℕ),
      (recs.foldl (gStep del) (tt, c)).1 =
      recs.foldl (fun tt r => tt.modify r.1 (changeTree del r.2.1 r.2.2)) tt := by
  intro recs
  induction recs with
  | nil => intro tt c; rfl
  | cons r rest ih =>
    intro tt c
    rw [List.foldl_cons, List.foldl_cons]
    change (rest.foldl (gStep del) (tt.set r.1
      (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).1, _)).1 = _
    rw [ih, changeTreeC_fst, set_getD_eq_modify]

theorem foldl_gStep_cost (del : Bool) (L : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)) (c : ℕ),
      recs.Pairwise (fun r r' => r.1 < r'.1) →
      (∀ r ∈ recs, Valid (tt.getD r.1 Ordnode.nil) ∧ size (tt.getD r.1 Ordnode.nil) ≤ L) →
      (recs.foldl (gStep del) (tt, c)).2 ≤
        c + recs.length * (2 * (3 * Nat.log 2 (L + 1) + 9)) := by
  intro recs
  induction recs with
  | nil => intro tt c _ _; simp
  | cons r rest ih =>
    intro tt c hp ht
    rw [List.foldl_cons]
    obtain ⟨hr, hp'⟩ := List.pairwise_cons.1 hp
    have h1 := changeTreeC_cost del r.2.1 r.2.2 (ht r List.mem_cons_self).1
    have h1' : Nat.log 2 (size (tt.getD r.1 Ordnode.nil) + 1) ≤ Nat.log 2 (L + 1) :=
      Nat.log_mono_right (by have := (ht r List.mem_cons_self).2; omega)
    have h2 := ih (gStep del (tt, c) r).1 (gStep del (tt, c) r).2 hp'
      (fun r' hr' => by
        have e : (gStep del (tt, c) r).1.getD r'.1 Ordnode.nil = tt.getD r'.1 Ordnode.nil :=
          getD_set_ne_cs _ (by have := hr r' hr'; omega) _ _
        rw [e]
        exact ht r' (List.mem_cons_of_mem _ hr'))
    rw [Prod.mk.eta] at h2
    have e2 : (gStep del (tt, c) r).2 =
        c + (changeTreeC del r.2.1 r.2.2 (tt.getD r.1 Ordnode.nil)).2 := rfl
    simp only [List.length_cons, add_one_mul]
    omega

/-- Allocation charged to one phase, for array length `N` and `K` blocks. -/
def perPhase (N K : ℕ) : ℕ := 3 * ((K + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9)))

/-! ### The assignment at the level of `TState` -/

/-- `phase1O` on a `TState`. -/
def phase1T (ts : TState) (x : ℕ) (y : Option ℤ) : TState :=
  let old := ts.s.arr.getD x none
  let ts : TState := match y with
    | some v => { ts with s := { ts.s with W := insert v ts.s.W } }
    | none => ts
  if old.isSome then (phaseT ts x none).1 else ts

/-- `phase2O` on a `TState`. -/
def phase2T (ts : TState) (x : ℕ) (y : Option ℤ) : TState :=
  let ts := if y.isSome then (phaseT ts x y).1 else ts
  { ts with s := { ts.s with W := (vals ts.s.arr).toFinset } }

/-- `updateO` on a `TState`. -/
def updateTO (ts : TState) (x : ℕ) (y : Option ℤ) : TState :=
  if x < ts.s.arr.length then phase2T (phase1T ts x y) x y else ts

theorem phaseR_ts' {rs : RState} (h : OKState rs) (x : ℕ) (new : Option ℤ)
    (hx : x < rs.ts.s.arr.length) : (phaseR rs x new).1.ts = (phaseT rs.ts x new).1 :=
  phaseR_ts rs x new (h.tt.2 _).1 (h.tt.2 _).2 (tails_succ_of_inv h.inv hx)

theorem lt_of_getD_isSome {a : Arr} {x : ℕ} (h : (a.getD x none).isSome) : x < a.length := by
  by_contra hx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hx)] at h
  simp at h

theorem phase1O_ts {rs : RState} (h : OKState rs) (x : ℕ) (y : Option ℤ) :
    (phase1O rs x y).ts = phase1T rs.ts x y := by
  unfold phase1O phase1T
  cases y with
  | none =>
    simp only
    split_ifs with ho
    · exact phaseR_ts' h x none (lt_of_getD_isSome ho)
    · rfl
  | some v =>
    simp only
    split_ifs with ho
    · exact phaseR_ts' (ok_withW h _ fun u hu => Finset.mem_insert_of_mem (h.inv.hW u hu)) x none
        (lt_of_getD_isSome ho)
    · rfl

theorem updateO_ts {rs : RState} (h : OKState rs) (x : ℕ) (y : Option ℤ) :
    (updateO rs x y).ts = updateTO rs.ts x y := by
  unfold updateO updateTO
  split_ifs with hx
  · obtain ⟨h1, harr1, -⟩ := phase1O_spec rs x y h
    have hx1 : x < (phase1O rs x y).ts.s.arr.length := by rw [harr1]; simpa using hx
    unfold phase2O phase2T
    rw [← phase1O_ts h x y]
    cases y with
    | none => rfl
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte, withW]
      rw [phaseR_ts' h1 x (some v) hx1]
  · rfl

end DynLIS
