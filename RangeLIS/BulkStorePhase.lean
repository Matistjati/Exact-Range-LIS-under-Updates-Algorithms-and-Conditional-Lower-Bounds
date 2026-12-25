import RangeLIS.BulkStoreTS

/-!
# The purge bound at a TT node (`lemma-tt-phase-purge-bound`, the per-node core)

A phase of the transposed tree at a node with elements `D` (before) and `D'` (after), equal off
position `x` and without `x` on one side (`tt_pos_nodePhase`'s hypotheses), changes the node's
store by `phaseOps`: one membership edit at row `x + 1` and adjacent rewrite pairs.

* `rewrites_card_le`: the rewritten rows are rows `s < x + 1` alive at `x + 1` in the kernel that
  contains `x` (F4, `kernel_cross_rows`), so there are at most `τ` of them.
* `node_phase_store`: from a store holding exactly the node's rows with their true deaths,
  `phaseOps` leaves exactly the new rows with their new true deaths; at most one global purge
  and two fresh structural insertions when the node has `≥ 3` elements or `x` enters (one fresh
  insertion when `x` leaves); at most `2τ + 1` operations.
-/

namespace RangeLIS

namespace BS

theorem mem_rowsOf {D : List Pt} {s : ℕ} : s ∈ rowsOf D ↔ ∃ p ∈ D, p.1 + 1 = s := by
  simp [rowsOf]

theorem rowsOf_card {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) :
    (rowsOf D).card = D.length := by
  have : (D.map (fun p => p.1 + 1)).Nodup :=
    List.pairwise_map.2 (hD.imp fun h => by omega)
  rw [rowsOf, List.toFinset_card_of_nodup this, List.length_map]

theorem rowsOf_erase {D D' : List Pt} {x : ℕ}
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x))) :
    (rowsOf D).erase (x + 1) = (rowsOf D').erase (x + 1) := by
  have key : ∀ E : List Pt, ∀ s, s ∈ (rowsOf E).erase (x + 1) ↔
      ∃ p ∈ E.filter (fun p => decide (p.1 ≠ x)), p.1 + 1 = s := fun E s => by
    simp only [Finset.mem_erase, mem_rowsOf, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨h, p, hp, rfl⟩; exact ⟨p, ⟨hp, by omega⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩; exact ⟨by omega, p, hp, rfl⟩
  ext s; rw [key, key, hoff]

/-- A grid column `x + 1` without an element at position `x` adds nothing. -/
theorem posC_gap (τ : ℕ) {E : List Pt} {x : ℕ} (hE : ∀ p ∈ E, p.1 ≠ x) (a : ℕ) :
    posC τ E a (x + 1) = posC τ E a (x + 1 - 1) := by
  unfold posC
  congr 3
  refine List.filter_congr fun q hq => ?_
  have := hE q hq
  simp only [inPos, Nat.add_sub_cancel, decide_eq_decide]
  omega

theorem posC_agree (τ : ℕ) {D D' : List Pt} {x : ℕ}
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x)))
    (a b : ℕ) (h : b < x + 1 ∨ x + 1 ≤ a) : posC τ D a b = posC τ D' a b := by
  unfold posC
  rw [filter_inPos_off D (by omega : b ≤ x ∨ x < a), filter_inPos_off D' (by omega : b ≤ x ∨ x < a),
    hoff]

/-- **F4 for the store**: at most `τ` rewritten rows. -/
theorem rewrites_card_le (τ : ℕ) {n x : ℕ} (hx : x < n) {D D' : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hD' : D'.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n)
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x)))
    (habs : (∀ p ∈ D, p.1 ≠ x) ∨ (∀ p ∈ D', p.1 ≠ x))
    {φ φ' : ℕ → ℕ} (hφ : ∀ i, 1 ≤ i → i ≤ n → φ i = kPhi (posC τ D) n i)
    (hφ' : ∀ i, 1 ≤ i → i ≤ n → φ' i = kPhi (posC τ D') n i) :
    (rewrites (rowsOf D) (rowsOf D') φ φ' (x + 1)).card ≤ τ := by
  have hC := posC_kwin τ hD n
  have hC' := posC_kwin τ hD' n
  have hsub : rewrites (rowsOf D) (rowsOf D') φ φ' (x + 1) ⊆
      (Finset.Ioo 0 (x + 1)).filter (fun s => x + 1 ≤ kPhi (posC τ D) n s) := by
    intro s hs
    simp only [rewrites, Finset.mem_filter] at hs
    obtain ⟨hsR, hsk, -, hne⟩ := hs
    obtain ⟨p, hp, rfl⟩ := mem_rowsOf.1 hsR
    have hpn := hn p hp
    rw [hφ _ (by omega) (by omega), hφ' _ (by omega) (by omega)] at hne
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    rcases habs with h | h
    · -- `x` enters: the new kernel contains it
      have := kernel_cross_rows hC' hC (k := x + 1) (by omega) (by omega)
        (fun a b _ _ hab => (posC_agree τ hoff a b hab).symm) (fun a _ => posC_gap τ h a)
        (s := p.1 + 1) (by omega) (by omega) hsk (Ne.symm hne)
      omega
    · have := kernel_cross_rows hC hC' (k := x + 1) (by omega) (by omega)
        (fun a b _ _ hab => posC_agree τ hoff a b hab) (fun a _ => posC_gap τ h a)
        (s := p.1 + 1) (by omega) (by omega) hsk hne
      omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [kernel_cross_rows_card hC (by omega) (by omega)]
  exact min_le_right _ _

/-- **One TT node phase on its dominance store.** `D`, `D'`: the node's elements before and
after (position order), equal off position `x`, without `x` on one side; `φ`, `φ'`: their
stored deaths (true on `1..n`). From a store holding exactly the rows of `D` with deaths `φ`
(tombstones anywhere off them), the issued operations leave exactly the rows of `D'` with
deaths `φ'`, every operation's precondition holds, `dead ≤ live` persists; at most `τ` rows are
rewritten (so at most `2τ + 1` operations); and **at most one global purge and two fresh
structural insertions** unless `x` leaves a node of fewer than 3 elements; at most one fresh
insertion when `x` leaves. -/
theorem node_phase_store (τ : ℕ) {n x : ℕ} (hx : x < n) {D D' : List Pt}
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hD' : D'.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n)
    (hoff : D.filter (fun p => decide (p.1 ≠ x)) = D'.filter (fun p => decide (p.1 ≠ x)))
    (habs : (∀ p ∈ D, p.1 ≠ x) ∨ (∀ p ∈ D', p.1 ≠ x))
    {φ φ' : ℕ → ℕ} (hφ : ∀ i, 1 ≤ i → i ≤ n → φ i = kPhi (posC τ D) n i)
    (hφ' : ∀ i, 1 ≤ i → i ≤ n → φ' i = kPhi (posC τ D') n i)
    (st : TS) (e : TEv) (hl : st.live = rowsOf D) (hv : ∀ s ∈ rowsOf D, st.val s = φ s)
    (hd : Disjoint st.live st.tomb) :
    (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1)).length ≤ 2 * τ + 1 ∧
      (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).1.live = rowsOf D' ∧
      (∀ s ∈ rowsOf D',
        (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).1.val s = φ' s) ∧
      (st.tomb.card ≤ st.live.card →
        (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).1.tomb.card ≤
          (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).1.live.card) ∧
      (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).2.bad = e.bad ∧
      (((∃ p ∈ D, p.1 = x) → 3 ≤ D.length) →
        (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).2.purge ≤ e.purge + 1 ∧
        (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).2.fresh ≤ e.fresh + 2) ∧
      ((∃ p ∈ D, p.1 = x) →
        (tsRun (st, e) (phaseOps (rowsOf D) (rowsOf D') φ φ' (x + 1))).2.fresh ≤ e.fresh + 1) := by
  have hmem : ∀ E : List Pt, x + 1 ∈ rowsOf E ↔ ∃ p ∈ E, p.1 = x := fun E => by
    rw [mem_rowsOf]; constructor <;> rintro ⟨p, hp, h⟩ <;> exact ⟨p, hp, by omega⟩
  have hk : x + 1 ∉ rowsOf D ∨ x + 1 ∉ rowsOf D' := by
    rcases habs with h | h
    · exact Or.inl fun h' => by obtain ⟨p, hp, rfl⟩ := (hmem D).1 h'; exact h p hp rfl
    · exact Or.inr fun h' => by obtain ⟨p, hp, rfl⟩ := (hmem D').1 h'; exact h p hp rfl
  obtain ⟨a1, a2, -, a4, a5, a6, a7⟩ :=
    phase_abs (rowsOf D) (rowsOf D') φ φ' (x + 1) (rowsOf_erase hoff) hk st e hl hv hd
  have hrw := rewrites_card_le τ hx hD hD' hn hoff habs hφ hφ'
  refine ⟨?_, a1, a2, a4, a5, fun h => a6 fun h' => ?_, fun h => a7 ((hmem D).2 h)⟩
  · rw [phaseOps_eq, List.length_append]
    have hm : (memOp (rowsOf D) (rowsOf D') φ φ' (x + 1)).length ≤ 1 := by
      unfold memOp; split_ifs <;> simp
    have hp : ∀ L : List ℕ, (pairOps φ φ' L).length = 2 * L.length := fun L => by
      induction L with
      | nil => rfl
      | cons s L ih => rw [pairOps_cons, List.length_append, ih]; simp; ring
    rw [hp, Finset.length_sort]
    omega
  · rw [rowsOf_card hD] at *; exact h ((hmem D).1 h')

end BS

end RangeLIS
