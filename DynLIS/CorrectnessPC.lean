import DynLIS.AlgorithmPC
import DynLIS.ReplayTree
import DynLIS.CorrectnessTree

/-!
# Correctness and cost of the path-copying model (P21, part 4)

**Trusted:** the statements of `replayR_fst`, `replayR_net`, `replayR_relPair`, `phaseR_ts`,
`runR_ts`, `algR_correct`, `runR_tt`, `runR_size`, `phaseR_prefix`, `phaseR_valid`,
`phaseR_cost` (and `lemma81` and the per-operation statements in `PBST.lean`/`PBSTCost.lean`).
Everything else here is proof.

Route: under the invariant (the stored `T_{k₀}` is the replay of block `k₀`'s old contents
from the stored `T_{k₀−1}`, and the tree handed to `replayR` holds `T_{k₀−1}`), `replayR`
returns exactly `replay`'s result (`replayR_fst`), so `phaseR` computes exactly `phaseT`'s
`TState` and `alg_correct` transfers through `runT_s`. The tails trees track the `Finset`
tails because `changeTree` mirrors `changeSet` record by record.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Step 1 -/

/-- The symmetric difference of two net change lists from the same `T` is the difference of
their results. -/
theorem net_diff {T Ro Rn : Finset ℤ} {co cn : Finset ℤ × Finset ℤ} (ho : NetOK T Ro co)
    (hn : NetOK T Rn cn) :
    (cn.1 \ co.1) ∪ (co.2 \ cn.2) = Rn \ Ro ∧ (co.1 \ cn.1) ∪ (cn.2 \ co.2) = Ro \ Rn := by
  obtain ⟨rfl, hoD, hoI⟩ := ho
  obtain ⟨rfl, hnD, hnI⟩ := hn
  constructor <;> ext a <;> simp only [Finset.mem_union, Finset.mem_sdiff] <;>
    have b1 : a ∈ co.1 → a ∉ T := fun h => Finset.disjoint_left.1 hoI h <;>
    have b2 : a ∈ cn.1 → a ∉ T := fun h => Finset.disjoint_left.1 hnI h <;>
    have b3 : a ∈ co.2 → a ∈ T := fun h => hoD h <;>
    have b4 : a ∈ cn.2 → a ∈ T := fun h => hnD h <;> tauto

theorem netOK_lemma81 (l : List ℤ) {T : Ordnode ℤ} (hT : Valid T) :
    NetOK (tset T) (tset (treeReplay l T).t) (cancel (treeReplay l T).ev) := by
  obtain ⟨-, -, h3, h4, h5, -⟩ := lemma81 l T hT
  exact ⟨h3, h4, h5⟩

/-- **(c), first half.** The symmetric difference of the two cancelled change lists of
`replayR` is the net change from the stored `T_{k₀}` to the replayed new `T_{k₀}`: `up` is
what the new one gains, `dn` what it loses. -/
theorem replayR_net (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) (hT : Valid T)
    (hTk : tset T = s.tails.getD (x / s.b) ∅)
    (hk : s.tails.getD (x / s.b + 1) ∅ =
      (phiFold (blk s (x / s.b + 1)) (s.tails.getD (x / s.b) ∅)).1) :
    let co := cancel (treeReplay (blk s (x / s.b + 1)) T).ev
    let cn := cancel (treeReplay (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T).ev
    let Rnew := (phiFold (blk { s with arr := s.arr.set x new } (x / s.b + 1))
      (s.tails.getD (x / s.b) ∅)).1
    (cn.1 \ co.1) ∪ (co.2 \ cn.2) = Rnew \ s.tails.getD (x / s.b + 1) ∅ ∧
      (co.1 \ cn.1) ∪ (cn.2 \ co.2) = s.tails.getD (x / s.b + 1) ∅ \ Rnew := by
  intro co cn Rnew
  have e := net_diff (netOK_lemma81 (blk s (x / s.b + 1)) hT)
    (netOK_lemma81 (blk { s with arr := s.arr.set x new } (x / s.b + 1)) hT)
  rw [(lemma81 _ T hT).2.1, (lemma81 _ T hT).2.1, hTk, ← hk] at e
  exact e

/-- **Refinement of step 1.** If the tree handed to `replayR` holds the stored `T_{k₀−1}` and
the stored `T_{k₀}` is the replay of block `k₀`'s current contents from it (both hold in every
state a phase runs on, `Inv`), `replayR` returns exactly what the spec-level `replay` returns. -/
theorem replayR_fst (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) (hT : Valid T)
    (hTk : tset T = s.tails.getD (x / s.b) ∅)
    (hk : s.tails.getD (x / s.b + 1) ∅ =
      (phiFold (blk s (x / s.b + 1)) (s.tails.getD (x / s.b) ∅)).1) :
    (replayR s T x new).1 = replay s x new := by
  have e := replayR_net s T x new hT hTk hk
  have hc := (lemma81 (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T hT).2.2.2.2.2.2.2.1
  simp only at e
  simp only [replayR, replay, add_tsub_cancel_right, e.1, e.2, hc, phiFold_eq]
  cases new.isNone <;> rfl

theorem mem_sdiff_of_relPair {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β) :
    (∀ t, t ∈ Th \ T ↔ t = α) ∧ (∀ t, t ∈ T \ Th ↔ (t : WithTop ℤ) = β) := by
  obtain ⟨hα, hαβ, hβ, rfl⟩ := h
  constructor
  · intro t
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, hα⟩
  · intro t
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 (Or.inr ⟨h1, h3⟩)
    · intro h3
      refine ⟨hβ t h3.symm, ?_⟩
      rintro (h4 | ⟨-, h4⟩)
      · subst h4
        exact hα (hβ _ h3.symm)
      · exact h4 h3

/-- **(c), second half.** When the replayed new `T_{k₀}` and the stored one are related by one
pair `(α, β)` in the phase's direction (Cor 3.2: `T̂ = T ∖ {β} ∪ {α}`, `T̂` the side where
position `x` is present), the symmetric difference of the two cancelled change lists is
exactly `α` on the `T̂` side and `β` (nothing if `β = ⊤`) on the other, and `replayR`
returns the pair `(α, β)`: the one insertion and one deletion that `apply` then performs on
`T_{k₀}` (`changeSet`). -/
theorem replayR_relPair (s : State) (T : Ordnode ℤ) (x : ℕ) (new : Option ℤ) (hT : Valid T)
    (hTk : tset T = s.tails.getD (x / s.b) ∅)
    (hk : s.tails.getD (x / s.b + 1) ∅ =
      (phiFold (blk s (x / s.b + 1)) (s.tails.getD (x / s.b) ∅)).1) (α : ℤ) (β : WithTop ℤ) :
    let co := cancel (treeReplay (blk s (x / s.b + 1)) T).ev
    let cn := cancel (treeReplay (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T).ev
    let up := (cn.1 \ co.1) ∪ (co.2 \ cn.2)
    let dn := (co.1 \ cn.1) ∪ (cn.2 \ co.2)
    let Told := s.tails.getD (x / s.b + 1) ∅
    let Rnew := (phiFold (blk { s with arr := s.arr.set x new } (x / s.b + 1))
      (s.tails.getD (x / s.b) ∅)).1
    RelPair (if new.isNone then Told else Rnew) (if new.isNone then Rnew else Told) α β →
      (replayR s T x new).1.pair = some (α, β) ∧
        (∀ t, t ∈ (if new.isNone then dn else up) ↔ t = α) ∧
        (∀ t, t ∈ (if new.isNone then up else dn) ↔ (t : WithTop ℤ) = β) := by
  intro co cn up dn Told Rnew h
  have e := replayR_net s T x new hT hTk hk
  have hup : up = Rnew \ Told := e.1
  have hdn : dn = Told \ Rnew := e.2
  have hpair : (replay s x new).pair =
      match ((if new.isNone then Told else Rnew) \ (if new.isNone then Rnew else Told)).min with
      | ⊤ => none
      | (a : ℤ) => some (a,
          ((if new.isNone then Rnew else Told) \ (if new.isNone then Told else Rnew)).min) := by
    simp only [replay, add_tsub_cancel_right]
    rfl
  obtain ⟨s1, s2⟩ := sdiff_min_of_relPair h
  obtain ⟨m1, m2⟩ := mem_sdiff_of_relPair h
  rw [replayR_fst s T x new hT hTk hk, hpair, s1, s2, hup, hdn]
  refine ⟨rfl, ?_⟩
  generalize new.isNone = D at m1 m2 ⊢
  cases D
  · simp only [Bool.false_eq_true, ↓reduceIte] at m1 m2 ⊢
    exact ⟨m1, m2⟩
  · simp only [↓reduceIte] at m1 m2 ⊢
    exact ⟨m1, m2⟩

/-! ### One phase -/

/-- With the hypotheses of `replayR_fst`, a phase of the path-copying model is a phase of the
probe-tree model. -/
theorem phaseR_ts (rs : RState) (x : ℕ) (new : Option ℤ)
    (hT : Valid (rs.tt.getD (x / rs.ts.s.b) Ordnode.nil))
    (hTk : tset (rs.tt.getD (x / rs.ts.s.b) Ordnode.nil) = rs.ts.s.tails.getD (x / rs.ts.s.b) ∅)
    (hk : rs.ts.s.tails.getD (x / rs.ts.s.b + 1) ∅ =
      (phiFold (blk rs.ts.s (x / rs.ts.s.b + 1)) (rs.ts.s.tails.getD (x / rs.ts.s.b) ∅)).1) :
    (phaseR rs x new).1.ts = (phaseT rs.ts x new).1 := by
  have e := replayR_fst rs.ts.s _ x new hT hTk hk
  simp only [phaseR, phaseT, e]

theorem changeTree_spec (del : Bool) (α : ℤ) (β : WithTop ℤ) {t : Ordnode ℤ} (h : Valid t) :
    Valid (changeTree del α β t) ∧ tset (changeTree del α β t) = changeSet del α β (tset t) := by
  induction β using WithTop.recTopCoe with
  | top =>
    cases del
    · exact ⟨insert.valid α h, tset_insert h α⟩
    · exact ⟨erase.valid α h, tset_erase h α⟩
  | coe u =>
    cases del
    · refine ⟨insert.valid α (erase.valid u h), ?_⟩
      show tset (Ordnode.insert α (Ordnode.erase u t)) = insert α ((tset t).erase u)
      rw [tset_insert (erase.valid u h), tset_erase h]
    · refine ⟨insert.valid u (erase.valid α h), ?_⟩
      show tset (Ordnode.insert u (Ordnode.erase α t)) = insert u ((tset t).erase α)
      rw [tset_insert (erase.valid α h), tset_erase h]

/-- The tails trees hold the `Finset` tails, entry by entry. -/
def TTRel (tt : List (Ordnode ℤ)) (ts : List (Finset ℤ)) : Prop :=
  tt.length = ts.length ∧
    ∀ k, Valid (tt.getD k Ordnode.nil) ∧ tset (tt.getD k Ordnode.nil) = ts.getD k ∅

theorem getD_modify_gen {α : Type} (l : List α) (i j : ℕ) (f : α → α) (d : α) :
    (l.modify i f).getD j d =
      if j < l.length then (if i = j then f (l.getD j d) else l.getD j d) else d := by
  by_cases hj : j < l.length
  · simp only [hj, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj,
      List.getElem_modify]
  · simp only [hj, ↓reduceIte]
    rw [List.getD_eq_default _ _ (by simp only [List.length_modify]; omega)]

theorem getD_modify_ne {α : Type} (l : List α) {i j : ℕ} (f : α → α) (d : α) (h : i ≠ j) :
    (l.modify i f).getD j d = l.getD j d := by
  rw [getD_modify_gen, ite_eq_right h]
  split_ifs with h1
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

theorem ttRel_modify {tt : List (Ordnode ℤ)} {ts : List (Finset ℤ)} (h : TTRel tt ts) (i : ℕ)
    (f : Ordnode ℤ → Ordnode ℤ) (g : Finset ℤ → Finset ℤ)
    (hf : ∀ t, Valid t → Valid (f t) ∧ tset (f t) = g (tset t)) :
    TTRel (tt.modify i f) (ts.modify i g) := by
  refine ⟨by simp [h.1], fun k => ?_⟩
  rw [getD_modify_gen, getD_modify_gen, h.1]
  split_ifs with h1 h2
  · exact hf _ (h.2 k).1 |>.imp_right (fun e => by rw [e, (h.2 k).2])
  · exact h.2 k
  · exact ⟨valid_nil, rfl⟩

theorem ttRel_fold (del : Bool) : ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ))
    (ts : List (Finset ℤ)), TTRel tt ts →
    TTRel (recs.foldl (fun tt c => tt.modify c.1 (changeTree del c.2.1 c.2.2)) tt)
      (recs.foldl (fun ts r => ts.modify r.1 (changeSet del r.2.1 r.2.2)) ts)
  | [], _, _, h => h
  | c :: recs, _, _, h => ttRel_fold del recs _ _
      (ttRel_modify h c.1 _ _ fun _ ht => changeTree_spec del c.2.1 c.2.2 ht)

/-- Every phase keeps the tails trees exact (no hypothesis on the state beyond `TTRel`). -/
theorem phaseR_ttRel (rs : RState) (x : ℕ) (new : Option ℤ) (h : TTRel rs.tt rs.ts.s.tails) :
    TTRel (phaseR rs x new).1.tt (phaseR rs x new).1.ts.s.tails :=
  ttRel_fold _ _ rs.tt rs.ts.s.tails h

theorem valid_fold (del : Bool) : ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (tt : List (Ordnode ℤ)),
    (∀ k, Valid (tt.getD k Ordnode.nil)) →
    ∀ k, Valid ((recs.foldl (fun tt c => tt.modify c.1 (changeTree del c.2.1 c.2.2)) tt).getD k
      Ordnode.nil)
  | [], _, h => h
  | c :: recs, tt, h => valid_fold del recs _ fun k => by
      rw [getD_modify_gen]
      split_ifs
      · exact (changeTree_spec del c.2.1 c.2.2 (h k)).1
      · exact h k
      · exact valid_nil

/-- **Validity is kept by every phase** (so it holds in every state a phase is run on,
mid-update states included). -/
theorem phaseR_valid (rs : RState) (x : ℕ) (new : Option ℤ)
    (h : ∀ k, Valid (rs.tt.getD k Ordnode.nil)) (k : ℕ) :
    Valid ((phaseR rs x new).1.tt.getD k Ordnode.nil) :=
  valid_fold _ _ rs.tt h k

/-! ### Persistence and cost -/

theorem waveFromT_ge (s : State) (trees : List (Option PTree)) (del : Bool) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ), ∀ c ∈ waveFromT s trees del fuel k α β, k ≤ c.1
  | 0, _, _, _ => by simp [waveFromT]
  | fuel + 1, k, α, β => by
    intro c hc
    simp only [waveFromT] at hc
    split_ifs at hc
    · simp at hc
    · split at hc
      · simp at hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact Nat.le_of_succ_le (waveFromT_ge s trees del fuel (k + 1) _ _ c hc)

theorem getD_fold_modify_ne {α : Type} (F : ℤ → WithTop ℤ → α → α) (d : α) (j : ℕ) :
    ∀ (recs : List (ℕ × ℤ × WithTop ℤ)) (l : List α), (∀ c ∈ recs, c.1 ≠ j) →
      (recs.foldl (fun l c => l.modify c.1 (F c.2.1 c.2.2)) l).getD j d = l.getD j d
  | [], _, _ => rfl
  | c :: recs, l, h => by
    rw [List.foldl_cons, getD_fold_modify_ne F d j recs _ (fun c' hc' => h c' (by simp [hc'])),
      getD_modify_ne _ _ _ (h c (by simp))]

/-- **Step 3's write set.** A phase leaves the tree of every `T_j`, `j < k₀`, as it was; in
particular the tree of `T_{k₀−1}` that both replays started from, so the second phase of an
update reads the same tree as the first. This is not evidence that the replays are
read-only (Lean has no mutation to rule out; that `replayR` returns no tree is what
"read-only" amounts to here, AGENT_REVIEW6.md N5): only step 3 writes `tt`, at the recorded
blocks `k ≥ k₀`. -/
theorem phaseR_prefix (rs : RState) (x : ℕ) (new : Option ℤ) (j : ℕ)
    (hj : j < x / rs.ts.s.b + 1) :
    (phaseR rs x new).1.tt.getD j Ordnode.nil = rs.tt.getD j Ordnode.nil := by
  simp only [phaseR]
  apply getD_fold_modify_ne (fun a b => changeTree _ a b)
  intro c hc
  simp only [waveT, replayR] at hc
  split at hc
  · simp at hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact Nat.ne_of_gt hj
    · exact Nat.ne_of_gt (lt_of_lt_of_le hj (Nat.le_of_succ_le (waveFromT_ge _ _ _ _ _ _ _ c hc)))

theorem work_mono (l : List ℤ) (n b : ℕ) (hl : l.length ≤ b) :
    l.length * (3 * (3 * Nat.log 2 (n + l.length + 1) + 9)) ≤
      b * (3 * (3 * Nat.log 2 (n + b + 1) + 9)) := by
  have : Nat.log 2 (n + l.length + 1) ≤ Nat.log 2 (n + b + 1) := Nat.log_mono_right (by omega)
  exact Nat.mul_le_mul hl (by omega)

/-- **(d) Cost of step 1.** The two replays of a phase make exactly one successor query per
element of block `k₀`'s old and new contents (so at most `2b`), and visit at most
`2b · 3(3 log₂(|T_{k₀−1}| + b + 1) + 9)` nodes, both counted by the replays themselves. -/
theorem phaseR_cost (rs : RState) (x : ℕ) (new : Option ℤ)
    (hT : Valid (rs.tt.getD (x / rs.ts.s.b) Ordnode.nil)) :
    (phaseR rs x new).2.2.2.1 = (blk rs.ts.s (x / rs.ts.s.b + 1)).length +
        (blk { rs.ts.s with arr := rs.ts.s.arr.set x new } (x / rs.ts.s.b + 1)).length ∧
      (phaseR rs x new).2.2.2.1 ≤ 2 * rs.ts.s.b ∧
      (phaseR rs x new).2.2.2.2 ≤ 2 * rs.ts.s.b *
        (3 * (3 * Nat.log 2 (size (rs.tt.getD (x / rs.ts.s.b) Ordnode.nil) + rs.ts.s.b + 1) + 9)) := by
  set s := rs.ts.s
  set T := rs.tt.getD (x / s.b) Ordnode.nil
  have ho := lemma81 (blk s (x / s.b + 1)) T hT
  have hn := lemma81 (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T hT
  have lo := blk_length_le s (x / s.b + 1)
  have ln := blk_length_le { s with arr := s.arr.set x new } (x / s.b + 1)
  have wo := work_mono _ (size T) s.b lo
  have wn := work_mono _ (size T) s.b ln
  have e1 : (phaseR rs x new).2.2.2.1 = (treeReplay (blk s (x / s.b + 1)) T).succs +
      (treeReplay (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T).succs := rfl
  have e2 : (phaseR rs x new).2.2.2.2 = (treeReplay (blk s (x / s.b + 1)) T).work +
      (treeReplay (blk { s with arr := s.arr.set x new } (x / s.b + 1)) T).work := rfl
  rw [e1, e2, ho.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1]
  refine ⟨rfl, by simp only at ln; omega, ?_⟩
  have := ho.2.2.2.2.2.2.2.2
  have := hn.2.2.2.2.2.2.2.2
  simp only at ln wn
  nlinarith

/-! ### Updates and runs -/

theorem tails_succ_of_inv {s : State} (h : Inv s) {x : ℕ} (hx : x < s.arr.length) :
    s.tails.getD (x / s.b + 1) ∅ =
      (phiFold (blk s (x / s.b + 1)) (s.tails.getD (x / s.b) ∅)).1 := by
  have hk₀K : x / s.b + 1 ≤ numBlocks s := div_add_one_le_numBlocks h.hb hx
  rw [phiFold_eq, h.tails _ hk₀K, h.tails _ (by omega), ← patience_append, vals_take_succ_mul]
  rfl

theorem updateR_ttRel (rs : RState) (x : ℕ) (y : ℤ) (h : TTRel rs.tt rs.ts.s.tails) :
    TTRel (updateR rs x y).tt (updateR rs x y).ts.s.tails := by
  unfold updateR
  split_ifs
  · exact phaseR_ttRel _ x _ (phaseR_ttRel _ x none h)
  · exact h

theorem runR_ttRel (ops : List (ℕ × ℤ)) : ∀ rs : RState, TTRel rs.tt rs.ts.s.tails →
    TTRel (runR rs ops).tt (runR rs ops).ts.s.tails := by
  induction ops with
  | nil => exact fun _ h => h
  | cons o ops ih => exact fun rs h => ih _ (updateR_ttRel rs o.1 o.2 h)

theorem updateR_spec (rs : RState) (x : ℕ) (y : ℤ) (hinv : Inv rs.ts.s) (htree : TreeInv rs.ts)
    (htt : TTRel rs.tt rs.ts.s.tails) (hpres : ∀ o ∈ rs.ts.s.arr, o ≠ none) :
    (updateR rs x y).ts = updateT rs.ts x y := by
  unfold updateR updateT
  split_ifs with hx
  · set s := rs.ts.s with hsdef
    set rs0 : RState := { rs with ts := { rs.ts with s := { s with W := insert y s.W } } }
      with hrs0
    set ts0 : TState := { rs.ts with s := { s with W := insert y s.W } } with hts0
    set s0 : State := { s with W := insert y s.W } with hs0
    have hinv0 : Inv s0 := inv_insertW hinv y
    have htree0 : TreeInv ts0 := ⟨htree.len, htree.ok⟩
    obtain ⟨y0, hy0⟩ : ∃ y0, s.arr[x]? = some (some y0) := by
      rw [List.getElem?_eq_getElem hx]
      have := hpres _ (List.getElem_mem hx)
      obtain ⟨y0, h⟩ := Option.ne_none_iff_exists'.1 this
      exact ⟨y0, by rw [h]⟩
    have hself : s.arr.set x (some y0) = s.arr := by
      have : s.arr[x] = some y0 := by
        rw [List.getElem?_eq_getElem hx] at hy0
        exact Option.some_inj.1 hy0
      rw [← this, List.set_getElem_self]
    -- phase (i)
    have hold1 : ∀ n, patience (vals (s0.arr.take n)) = oldT true s0.arr x y0 n :=
      fun n => by simp [oldT, tHi, hs0, hself]
    have hWhi1 : ∀ v ∈ vals (s0.arr.set x (some y0)), v ∈ s0.W := fun v hv => by
      rw [hs0, hself] at hv
      exact hinv0.hW v hv
    have hWlo1 : ∀ v ∈ vals (s0.arr.set x none), v ∈ s0.W :=
      fun v hv => hinv0.hW v (mem_vals_set_none hv)
    obtain ⟨e1s, -⟩ := phaseT_spec ts0 s0 rfl x none y0 true hinv0 htree0 hx rfl (by simp)
      hold1 hWhi1 hWlo1
    obtain ⟨hinv1, harr1, hW1⟩ := phase_spec_aux s0 x none y0 true hinv0 hx rfl (by simp)
      hold1 hWhi1 hWlo1
    have e1 : (phaseR rs0 x none).1.ts = (phaseT ts0 x none).1 :=
      phaseR_ts rs0 x none (htt.2 _).1 (htt.2 _).2 (tails_succ_of_inv hinv0 hx)
    -- phase (ii)
    set rs1 := (phaseR rs0 x none).1 with hrs1
    have htt1 : TTRel rs1.tt rs1.ts.s.tails := phaseR_ttRel rs0 x none htt
    have hs1 : rs1.ts.s = (phase s0 x none).1 := by rw [e1, e1s]
    have hinv1' : Inv rs1.ts.s := hs1 ▸ hinv1
    have hx1 : x < rs1.ts.s.arr.length := by rw [hs1, harr1]; simpa using hx
    have e2 : (phaseR rs1 x (some y)).1.ts = (phaseT rs1.ts x (some y)).1 :=
      phaseR_ts rs1 x (some y) (htt1.2 _).1 (htt1.2 _).2 (tails_succ_of_inv hinv1' hx1)
    show ({ (phaseR rs1 x (some y)).1 with ts := { (phaseR rs1 x (some y)).1.ts with
        s := { (phaseR rs1 x (some y)).1.ts.s with
          W := (vals (phaseR rs1 x (some y)).1.ts.s.arr).toFinset } } } : RState).ts = _
    rw [e2, e1]
  · rfl

theorem runR_spec (ops : List (ℕ × ℤ)) : ∀ rs : RState, Inv rs.ts.s → TreeInv rs.ts →
    TTRel rs.tt rs.ts.s.tails → (∀ o ∈ rs.ts.s.arr, o ≠ none) →
    (runR rs ops).ts = runT rs.ts ops := by
  induction ops with
  | nil => exact fun _ _ _ _ _ => rfl
  | cons o ops ih =>
    intro rs hinv htree htt hp
    have e := updateR_spec rs o.1 o.2 hinv htree htt hp
    obtain ⟨e', htree1⟩ := updateT_spec rs.ts o.1 o.2 hinv htree hp
    obtain ⟨hinv1, -, hp1⟩ := update_spec rs.ts.s o.1 o.2 hinv hp
    rw [← e', ← e] at hinv1 hp1
    rw [← e] at htree1
    show (runR (updateR rs o.1 o.2) ops).ts = runT (updateT rs.ts o.1 o.2) ops
    rw [ih _ hinv1 htree1 (updateR_ttRel rs o.1 o.2 htt) hp1, e]

theorem buildFold_spec : ∀ (l : List ℤ) (t : Ordnode ℤ), Valid t →
    Valid (l.foldl (fun t z => Ordnode.insert z t) t) ∧
      tset (l.foldl (fun t z => Ordnode.insert z t) t) = l.toFinset ∪ tset t
  | [], t, h => ⟨h, by simp⟩
  | z :: l, t, h => by
    obtain ⟨h1, h2⟩ := buildFold_spec l _ (insert.valid z h)
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, tset_insert h]
    ext a
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, List.mem_cons]
    tauto

theorem initR_ttRel (A₀ : List ℤ) (b : ℕ) :
    TTRel (initR A₀ b).tt (initR A₀ b).ts.s.tails := by
  refine ⟨by simp [initR], fun k => ?_⟩
  simp only [initR]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases (initT A₀ b).s.tails[k]? with
  | none => exact ⟨valid_nil, rfl⟩
  | some T =>
    obtain ⟨h1, h2⟩ := buildFold_spec (T.sort (· ≤ ·)) _ valid_nil
    refine ⟨h1, ?_⟩
    simp only [Option.map_some, Option.getD_some]
    rw [h2, Finset.sort_toFinset, tset_nil, Finset.union_empty]

/-! ### Top-level statements for the path-copying model -/

/-- **Refinement.** The path-copying model computes exactly the states of the probe-tree
model (and hence of the spec-level model), for every sequence of assignments. -/
theorem runR_ts (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    (runR (initR A₀ b) ops).ts = runT (initT A₀ b) ops :=
  runR_spec ops (initR A₀ b) (inv_init A₀ b hb) (treeInv_initT A₀ b) (initR_ttRel A₀ b)
    (fun o ho => by
      simp only [initR, initT, init, List.mem_map] at ho
      obtain ⟨_, _, rfl⟩ := ho
      simp)

/-- **P18** for the path-copying model. -/
theorem algR_correct (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    reportR (runR (initR A₀ b) ops) = lis (vals (applyOps (A₀.map some) ops)) := by
  rw [reportR, runR_ts A₀ b hb ops]
  exact algT_correct A₀ b hb ops

/-- The tails trees stay exact: in every reachable state, every `tt[k]` is a valid
weight-balanced tree holding the stored `T_k` (which `runT_tails` identifies with the tails
set of the true prefix). -/
theorem runR_tt (A₀ : List ℤ) (b : ℕ) (ops : List (ℕ × ℤ)) (k : ℕ) :
    Valid ((runR (initR A₀ b) ops).tt.getD k Ordnode.nil) ∧
      tset ((runR (initR A₀ b) ops).tt.getD k Ordnode.nil) =
        (runR (initR A₀ b) ops).ts.s.tails.getD k ∅ :=
  (runR_ttRel ops _ (initR_ttRel A₀ b)).2 k

/-- In every reachable state the tails tree of block `k` has at most `N` elements (`N` the
array length), so `phaseR_cost` gives `O(b log(N + b))` visits per phase. For the second phase
of an update, the tree both replays read is the same value as before the first phase
(`phaseR_prefix`). -/
theorem runR_size (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) (k : ℕ)
    (hk : k ≤ numBlocks (runR (initR A₀ b) ops).ts.s) :
    size ((runR (initR A₀ b) ops).tt.getD k Ordnode.nil) ≤
      (applyOps (A₀.map some) ops).length := by
  obtain ⟨h1, h2⟩ := runR_tt A₀ b ops k
  rw [runR_ts A₀ b hb ops] at hk h2
  rw [size_eq_card h1, h2, runT_tails A₀ b hb ops k hk, ← lis_eq_card_patience]
  refine (lis_le_length _).trans ?_
  unfold vals
  exact (List.length_filterMap_le _ _).trans (List.length_take_le' _ _)

end DynLIS
