import RangeLIS.BulkStoreDefs

/-!
# Tombstone stores: one phase triggers at most one purge and two fresh insertions

Definitions in `BulkStoreDefs.lean` (Part 1). Every operation keeps the live and tombstone sets
disjoint and `dead ≤ live` (`tsStep_disj`, `tsStep_inv`). An adjacent pair `del s, ins s` keeps
the live set, and either changes nothing else or purges and then re-inserts `s` fresh
(`pair_run`). A list of pairs on distinct live rows purges at most once, and not at all if it
starts without tombstones and with at least two live points (`pairs_run`). With the membership
edit in front: `phase_abs`.
-/

namespace RangeLIS

namespace BS

theorem tsRun_nil (se : TS × TEv) : tsRun se [] = se := rfl

theorem tsRun_cons (se : TS × TEv) (o : SOp) (os : List SOp) :
    tsRun se (o :: os) = tsRun (tsStep se o) os := rfl

theorem tsRun_append (se : TS × TEv) (a b : List SOp) :
    tsRun se (a ++ b) = tsRun (tsRun se a) b := by
  simp [tsRun, List.foldl_append]

/-! ### Invariants of every operation -/

theorem tsStep_disj (se : TS × TEv) (o : SOp) (h : Disjoint se.1.live se.1.tomb) :
    Disjoint (tsStep se o).1.live (tsStep se o).1.tomb := by
  rcases se with ⟨⟨L, T, v⟩, e⟩
  simp only at h
  cases o with
  | ins x y =>
    simp only [tsStep]
    split_ifs with h1 h2
    · exact h
    · simp only [Finset.disjoint_insert_left, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, not_false_eq_true, true_and]
      exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) h
    · simp only [Finset.disjoint_insert_left]; exact ⟨h2, h⟩
  | del x y =>
    simp only [tsStep]
    split_ifs with h1 h2
    · simp
    · simp only [Finset.disjoint_insert_right, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, not_false_eq_true, true_and]
      exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h
    · exact h

theorem tsStep_inv (se : TS × TEv) (o : SOp) (h : se.1.tomb.card ≤ se.1.live.card) :
    (tsStep se o).1.tomb.card ≤ (tsStep se o).1.live.card := by
  rcases se with ⟨⟨L, T, v⟩, e⟩
  simp only at h
  cases o with
  | ins x y =>
    simp only [tsStep]
    split_ifs with h1 h2
    · exact h
    · simp only
      have := Finset.card_erase_le (s := T) (a := x)
      have := Finset.card_le_card (Finset.subset_insert x L)
      omega
    · simp only
      have := Finset.card_le_card (Finset.subset_insert x L)
      omega
  | del x y =>
    simp only [tsStep]
    split_ifs with h1 h2
    · simp
    · simp only; omega
    · exact h

theorem tsStep_bad_mono (se : TS × TEv) (o : SOp) : se.2.bad ≤ (tsStep se o).2.bad := by
  cases o <;> simp only [tsStep] <;> split_ifs <;> simp

theorem tsRun_disj (os : List SOp) : ∀ se : TS × TEv, Disjoint se.1.live se.1.tomb →
    Disjoint (tsRun se os).1.live (tsRun se os).1.tomb := by
  induction os with
  | nil => intro se h; exact h
  | cons o os ih => intro se h; exact ih _ (tsStep_disj se o h)

theorem tsRun_inv (os : List SOp) : ∀ se : TS × TEv, se.1.tomb.card ≤ se.1.live.card →
    (tsRun se os).1.tomb.card ≤ (tsRun se os).1.live.card := by
  induction os with
  | nil => intro se h; exact h
  | cons o os ih => intro se h; exact ih _ (tsStep_inv se o h)

/-! ### One adjacent pair -/

/-- **An adjacent rewrite pair** on a live row `s` holding `y`: the live set is kept, `s` gets
`y'`, and either nothing else changes, or the delete purged (tombstones dropped) and the insert
was fresh. Without tombstones and with two live points there is no purge. -/
theorem pair_run (st : TS) (e : TEv) {s y y' : ℕ} (hs : s ∈ st.live) (hv : st.val s = y)
    (hd : Disjoint st.live st.tomb) :
    let r := tsRun (st, e) [.del s y, .ins s y']
    r.1.live = st.live ∧ r.1.val = Function.update st.val s y' ∧
      ((r.1.tomb = st.tomb ∧ r.2 = e) ∨
        (r.1.tomb = ∅ ∧ r.2 = ⟨e.purge + 1, e.fresh + 1, e.bad⟩)) ∧
      (st.tomb = ∅ → 2 ≤ st.live.card → r.1.tomb = st.tomb ∧ r.2 = e) := by
  rcases st with ⟨L, T, v⟩
  simp only at hs hv hd
  have hsT : s ∉ T := Finset.disjoint_left.1 hd hs
  have hc := Finset.card_erase_of_mem hs
  have hi := Finset.card_insert_of_notMem hsT
  dsimp only
  have hdel : tsStep (⟨L, T, v⟩, e) (.del s y) =
      if (L.erase s).card < (insert s T).card then
        (⟨L.erase s, ∅, v⟩, { e with purge := e.purge + 1 })
      else (⟨L.erase s, insert s T, v⟩, e) := by
    simp only [tsStep, hs, hv, and_self, ite_true]
  rw [tsRun_cons, tsRun_cons, tsRun_nil, hdel]
  by_cases hp : (L.erase s).card < (insert s T).card
  · simp only [hp, ↓reduceIte]
    have hr : tsStep (⟨L.erase s, ∅, v⟩, { e with purge := e.purge + 1 }) (.ins s y') =
        (⟨L, ∅, Function.update v s y'⟩, ⟨e.purge + 1, e.fresh + 1, e.bad⟩) := by
      simp [tsStep, Finset.insert_erase hs]
    rw [hr]
    refine ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩, fun hT h2 => ?_⟩
    subst hT
    simp only [Finset.insert_empty, Finset.card_singleton] at hp
    omega
  · simp only [hp, ↓reduceIte]
    have hr : tsStep (⟨L.erase s, insert s T, v⟩, e) (.ins s y') =
        (⟨L, T, Function.update v s y'⟩, e) := by
      simp [tsStep, Finset.insert_erase hs, Finset.erase_insert hsT]
    rw [hr]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-! ### A list of pairs -/

/-- The pairs of a list of rows. -/
def pairOps (φ φ' : ℕ → ℕ) (L : List ℕ) : List SOp :=
  L.flatMap (fun s => [.del s (φ s), .ins s (φ' s)])

theorem pairOps_cons (φ φ' : ℕ → ℕ) (s : ℕ) (L : List ℕ) :
    pairOps φ φ' (s :: L) = [.del s (φ s), .ins s (φ' s)] ++ pairOps φ φ' L := rfl

/-- **Pairs on distinct live rows**: the live set is kept, every listed row gets its new value,
the tombstones only shrink, and the run purges `p ≤ 1` times with exactly `p` fresh insertions;
`p = 0` if it starts without tombstones and with two live points. -/
theorem pairs_run (φ φ' : ℕ → ℕ) : ∀ (L : List ℕ) (st : TS) (e : TEv), L.Nodup →
    (∀ s ∈ L, s ∈ st.live ∧ st.val s = φ s) → Disjoint st.live st.tomb →
    (2 ≤ st.live.card ∨ L.length ≤ 1) →
    ∃ p ≤ 1, (tsRun (st, e) (pairOps φ φ' L)).2 = ⟨e.purge + p, e.fresh + p, e.bad⟩ ∧
      (tsRun (st, e) (pairOps φ φ' L)).1.live = st.live ∧
      (tsRun (st, e) (pairOps φ φ' L)).1.tomb ⊆ st.tomb ∧
      (∀ i, (tsRun (st, e) (pairOps φ φ' L)).1.val i = if i ∈ L then φ' i else st.val i) ∧
      (st.tomb = ∅ → 2 ≤ st.live.card → p = 0)
  | [], st, e, _, _, _, _ => ⟨0, by omega, by simp [pairOps, tsRun_nil], rfl, subset_refl _,
      fun i => by simp [pairOps, tsRun_nil], fun _ _ => rfl⟩
  | s :: L, st, e, hnd, hL, hd, hc => by
    obtain ⟨hsL, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hs, hv⟩ := hL s (List.mem_cons_self ..)
    obtain ⟨l1, v1, hev, h0⟩ := pair_run st e (y' := φ' s) hs hv hd
    set r1 := tsRun (st, e) [.del s (φ s), .ins s (φ' s)] with hr1
    have ht1 : r1.1.tomb ⊆ st.tomb := by
      rcases hev with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]; exact Finset.empty_subset _
    have hL1 : ∀ t ∈ L, t ∈ r1.1.live ∧ r1.1.val t = φ t := fun t ht => by
      have hts : t ≠ s := fun h => hsL (h ▸ ht)
      obtain ⟨a, b⟩ := hL t (List.mem_cons_of_mem _ ht)
      exact ⟨l1 ▸ a, by rw [v1, Function.update_of_ne hts]; exact b⟩
    have hd1 : Disjoint r1.1.live r1.1.tomb := by
      rw [l1]; exact Finset.disjoint_of_subset_right ht1 hd
    have hc1 : 2 ≤ r1.1.live.card ∨ L.length ≤ 1 := by
      rw [l1]; rcases hc with h | h
      · exact Or.inl h
      · simp only [List.length_cons] at h; exact Or.inr (by omega)
    obtain ⟨p, hp, h2, hl2, ht2, hv2, hz2⟩ := pairs_run φ φ' L r1.1 r1.2 hnd' hL1 hd1 hc1
    have hrun : tsRun (st, e) (pairOps φ φ' (s :: L)) = tsRun (r1.1, r1.2) (pairOps φ φ' L) := by
      rw [pairOps_cons, tsRun_append]
    rw [hrun]
    rcases hev with ⟨hT, hE⟩ | ⟨hT, hE⟩
    · refine ⟨p, hp, by rw [h2, hE], by rw [hl2, l1], ht2.trans ht1, fun i => ?_, fun h0' h2' => ?_⟩
      · rw [hv2, v1]
        by_cases his : i = s
        · subst his; simp
        · simp [his]
      · exact hz2 (hT ▸ h0') (l1 ▸ h2')
    · -- the first pair purged: the rest starts without tombstones
      have hp0 : p = 0 := by
        rcases hc with h | h
        · exact hz2 hT (l1 ▸ h)
        · have : L = [] :=
            List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at h; omega)
          subst this
          obtain ⟨-, -⟩ := List.nodup_cons.1 hnd
          have := h2
          simp only [pairOps, List.flatMap_nil, tsRun_nil] at this
          rw [hE] at this
          simp only [TEv.mk.injEq] at this
          omega
      subst hp0
      refine ⟨1, le_rfl, by rw [h2, hE], by rw [hl2, l1], ht2.trans ht1, fun i => ?_,
        fun h0' h2' => ?_⟩
      · rw [hv2, v1]
        by_cases his : i = s
        · subst his; simp
        · simp [his]
      · have := (h0 h0' h2').2
        rw [hE] at this
        have := congrArg TEv.purge this
        simp at this

/-! ### The membership edit -/

theorem del_step (st : TS) (e : TEv) {k y : ℕ} (hk : k ∈ st.live) (hv : st.val k = y) :
    ∃ p ≤ 1, (tsStep (st, e) (.del k y)).1.live = st.live.erase k ∧
      (tsStep (st, e) (.del k y)).1.val = st.val ∧
      (tsStep (st, e) (.del k y)).2 = ⟨e.purge + p, e.fresh, e.bad⟩ ∧
      (p = 1 → (tsStep (st, e) (.del k y)).1.tomb = ∅) := by
  by_cases hp : (st.live.erase k).card < (insert k st.tomb).card
  · refine ⟨1, le_rfl, ?_⟩
    simp only [tsStep, hk, hv, and_self, ↓reduceIte, hp]; simp
  · refine ⟨0, by omega, ?_⟩
    simp only [tsStep, hk, hv, and_self, ↓reduceIte, hp]; simp

theorem ins_step (st : TS) (e : TEv) {k : ℕ} (y : ℕ) (hk : k ∉ st.live) :
    ∃ f ≤ 1, (tsStep (st, e) (.ins k y)).1.live = insert k st.live ∧
      (tsStep (st, e) (.ins k y)).1.val = Function.update st.val k y ∧
      (tsStep (st, e) (.ins k y)).1.tomb ⊆ st.tomb ∧
      (tsStep (st, e) (.ins k y)).2 = ⟨e.purge, e.fresh + f, e.bad⟩ := by
  by_cases ht : k ∈ st.tomb
  · refine ⟨0, by omega, ?_⟩
    simp [tsStep, hk, ht, Finset.erase_subset]
  · refine ⟨1, le_rfl, ?_⟩
    simp [tsStep, hk, ht]

theorem phaseOps_eq (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) :
    phaseOps R R' φ φ' k =
      memOp R R' φ φ' k ++ pairOps φ φ' ((rewrites R R' φ φ' k).sort (· ≤ ·)) :=
  rfl

theorem mem_rw {R R' : Finset ℕ} {φ φ' : ℕ → ℕ} {k s : ℕ} :
    s ∈ (rewrites R R' φ φ' k).sort (· ≤ ·) ↔ s ∈ R ∧ s ≠ k ∧ s ∈ R' ∧ φ s ≠ φ' s := by
  simp [rewrites, Finset.mem_sort]

theorem rw_len_le (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) :
    ((rewrites R R' φ φ' k).sort (· ≤ ·)).length ≤ (R.erase k).card := by
  rw [Finset.length_sort]
  exact Finset.card_le_card fun s hs => by
    simp only [rewrites, Finset.mem_filter] at hs; exact Finset.mem_erase.2 ⟨hs.2.1, hs.1⟩

/-- **One node phase on a store** (abstract form). The rows go from `R` to `R'`, which differ at
most at `k`, and `k` is absent on one side. From a store holding exactly the rows of `R` with
their deaths `φ` (tombstones anywhere off the live set), `phaseOps` leaves exactly the rows of
`R'` with deaths `φ'`, no precondition fails, disjointness and `dead ≤ live` persist, and: at
most one purge and two fresh insertions, unless `k` leaves a store of fewer than 3 rows; at most
one fresh insertion when `k` leaves. -/
theorem phase_abs (R R' : Finset ℕ) (φ φ' : ℕ → ℕ) (k : ℕ) (hRR : R.erase k = R'.erase k)
    (hk : k ∉ R ∨ k ∉ R') (st : TS) (e : TEv) (hl : st.live = R)
    (hv : ∀ s ∈ R, st.val s = φ s) (hd : Disjoint st.live st.tomb) :
    (tsRun (st, e) (phaseOps R R' φ φ' k)).1.live = R' ∧
      (∀ s ∈ R', (tsRun (st, e) (phaseOps R R' φ φ' k)).1.val s = φ' s) ∧
      Disjoint (tsRun (st, e) (phaseOps R R' φ φ' k)).1.live
        (tsRun (st, e) (phaseOps R R' φ φ' k)).1.tomb ∧
      (st.tomb.card ≤ st.live.card → (tsRun (st, e) (phaseOps R R' φ φ' k)).1.tomb.card ≤
        (tsRun (st, e) (phaseOps R R' φ φ' k)).1.live.card) ∧
      (tsRun (st, e) (phaseOps R R' φ φ' k)).2.bad = e.bad ∧
      ((k ∈ R → 3 ≤ R.card) → (tsRun (st, e) (phaseOps R R' φ φ' k)).2.purge ≤ e.purge + 1 ∧
        (tsRun (st, e) (phaseOps R R' φ φ' k)).2.fresh ≤ e.fresh + 2) ∧
      (k ∈ R → (tsRun (st, e) (phaseOps R R' φ φ' k)).2.fresh ≤ e.fresh + 1) := by
  set L := (rewrites R R' φ φ' k).sort (· ≤ ·) with hLdef
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hlen := rw_len_le R R' φ φ' k
  rw [← hLdef] at hlen
  -- values off the rewritten rows agree
  have hkeep : ∀ s ∈ R', s ≠ k → s ∉ L → φ s = φ' s := fun s hs hsk hsL => by
    have hsR : s ∈ R := (Finset.mem_erase.1 (hRR ▸ Finset.mem_erase.2 ⟨hsk, hs⟩)).2
    by_contra hne
    exact hsL (mem_rw.2 ⟨hsR, hsk, hs, hne⟩)
  have hinv := fun (h : st.tomb.card ≤ st.live.card) => tsRun_inv (phaseOps R R' φ φ' k) (st, e) h
  have hdis := tsRun_disj (phaseOps R R' φ φ' k) (st, e) hd
  rw [phaseOps_eq, tsRun_append, ← hLdef] at hinv hdis ⊢
  by_cases hkR : k ∈ R
  · -- `k` leaves: one delete, then the pairs
    have hkR' : k ∉ R' := hk.resolve_left (not_not.2 hkR)
    have hm : memOp R R' φ φ' k = [.del k (φ k)] := by simp [memOp, hkR, hkR']
    rw [hm, tsRun_cons, tsRun_nil] at hinv hdis ⊢
    obtain ⟨p0, hp0, l0, v0, e0, t0⟩ := del_step st e (hl ▸ hkR) (hv k hkR)
    have hL0 : ∀ s ∈ L, s ∈ (tsStep (st, e) (.del k (φ k))).1.live ∧
        (tsStep (st, e) (.del k (φ k))).1.val s = φ s := fun s hs => by
      obtain ⟨h1, h2, -, -⟩ := mem_rw.1 hs
      exact ⟨by rw [l0, hl]; exact Finset.mem_erase.2 ⟨h2, h1⟩, by rw [v0]; exact hv s h1⟩
    have hd0 := tsStep_disj (st, e) (.del k (φ k)) hd
    have hc0 : 2 ≤ (tsStep (st, e) (.del k (φ k))).1.live.card ∨ L.length ≤ 1 := by
      rw [l0, hl]; omega
    obtain ⟨p, hp, h2, hl2, -, hv2, hz2⟩ := pairs_run φ φ' L _ _ hnd hL0 hd0 hc0
    refine ⟨?_, fun s hs => ?_, hdis, hinv, ?_, ?_, fun _ => ?_⟩
    · rw [hl2, l0, hl, hRR]; exact Finset.erase_eq_of_notMem hkR'
    · have hsk : s ≠ k := fun h => hkR' (h ▸ hs)
      have hsR : s ∈ R := (Finset.mem_erase.1 (hRR ▸ Finset.mem_erase.2 ⟨hsk, hs⟩)).2
      rw [hv2]
      split_ifs with hsL
      · rfl
      · rw [v0, hv s hsR]; exact hkeep s hs hsk hsL
    · rw [h2, e0]
    · intro h3
      have h3' := h3 hkR
      rw [h2, e0]
      dsimp only
      refine ⟨?_, by omega⟩
      rcases (show p0 = 0 ∨ p0 = 1 by omega) with h | h
      · omega
      · have := hz2 (t0 h) (by rw [l0, hl, Finset.card_erase_of_mem hkR]; omega)
        omega
    · rw [h2, e0]; dsimp only; omega
  · by_cases hkR' : k ∈ R'
    · -- `k` enters: one insert, then the pairs
      have hm : memOp R R' φ φ' k = [.ins k (φ' k)] := by simp [memOp, hkR, hkR']
      rw [hm, tsRun_cons, tsRun_nil] at hinv hdis ⊢
      obtain ⟨f0, hf0, l0, v0, t0, e0⟩ := ins_step st e (φ' k) (hl ▸ hkR)
      have hL0 : ∀ s ∈ L, s ∈ (tsStep (st, e) (.ins k (φ' k))).1.live ∧
          (tsStep (st, e) (.ins k (φ' k))).1.val s = φ s := fun s hs => by
        obtain ⟨h1, h2, -, -⟩ := mem_rw.1 hs
        exact ⟨by rw [l0, hl]; exact Finset.mem_insert_of_mem h1,
          by rw [v0, Function.update_of_ne h2]; exact hv s h1⟩
      have hd0 := tsStep_disj (st, e) (.ins k (φ' k)) hd
      have hc0 : 2 ≤ (tsStep (st, e) (.ins k (φ' k))).1.live.card ∨ L.length ≤ 1 := by
        rw [l0, hl, Finset.card_insert_of_notMem hkR]
        have := Finset.card_le_card (Finset.erase_subset k R)
        omega
      obtain ⟨p, hp, h2, hl2, -, hv2, -⟩ := pairs_run φ φ' L _ _ hnd hL0 hd0 hc0
      refine ⟨?_, fun s hs => ?_, hdis, hinv, ?_, ?_, fun h => absurd h hkR⟩
      · rw [hl2, l0, hl, ← Finset.erase_eq_of_notMem hkR, hRR, Finset.insert_erase hkR']
      · rw [hv2]
        split_ifs with hsL
        · rfl
        · by_cases hsk : s = k
          · subst hsk; rw [v0]; simp
          · have hsR : s ∈ R := (Finset.mem_erase.1 (hRR ▸ Finset.mem_erase.2 ⟨hsk, hs⟩)).2
            rw [v0, Function.update_of_ne hsk, hv s hsR]; exact hkeep s hs hsk hsL
      · rw [h2, e0]
      · intro _
        rw [h2, e0]; dsimp only; omega
    · -- `k` on neither side: the pairs only
      have hm : memOp R R' φ φ' k = [] := by simp [memOp, hkR, hkR']
      have hRR' : R = R' := by
        rw [← Finset.erase_eq_of_notMem hkR, hRR, Finset.erase_eq_of_notMem hkR']
      rw [hm, tsRun_nil] at hinv hdis ⊢
      have hL0 : ∀ s ∈ L, s ∈ st.live ∧ st.val s = φ s := fun s hs => by
        obtain ⟨h1, -, -, -⟩ := mem_rw.1 hs
        exact ⟨hl ▸ h1, hv s h1⟩
      have hc0 : 2 ≤ st.live.card ∨ L.length ≤ 1 := by
        rw [hl]; have := Finset.card_le_card (Finset.erase_subset k R); omega
      obtain ⟨p, hp, h2, hl2, -, hv2, -⟩ := pairs_run φ φ' L st e hnd hL0 hd hc0
      refine ⟨by rw [hl2, hl, hRR'], fun s hs => ?_, hdis, hinv, by rw [h2], fun _ => ?_,
        fun h => absurd h hkR⟩
      · have hsk : s ≠ k := fun h => hkR' (h ▸ hs)
        rw [hv2]
        split_ifs with hsL
        · rfl
        · rw [hv s (hRR' ▸ hs)]; exact hkeep s hs hsk hsL
      · rw [h2]; dsimp only; omega

end BS

end RangeLIS
