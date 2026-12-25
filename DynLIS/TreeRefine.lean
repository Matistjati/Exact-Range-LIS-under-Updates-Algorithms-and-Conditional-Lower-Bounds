import DynLIS.AlgorithmTree

/-!
# The tree model's wave equals the spec model's wave

Proof layer for `AlgorithmTree.lean`. If block `k`'s tree agrees with the stored `T_{k−1}`
(`TreeOK`) and the stored `T_{k−1}`, `T_k` satisfy the composition identity at block `k`
(`CompOK`), then the tree predicates `predLT`/`predRT` agree with `predL`/`predR` of the
spec model on `[lo, ∞)` (P10 via `probe_via_tree`, Cor 7.4's display, P16d). Under those
hypotheses for every block the wave visits, `waveFromT = waveFrom`.
-/

namespace DynLIS

/-- A tree agrees with a block `B` and a stored tails set `T` (the one before the block):
`none` for an empty block, otherwise sorted, valid, with leaves
`(u_t, #{t ∈ T : t ≤ u_t})` over the sorted candidates, and of height `≤ ⌈log₂ |B|⌉`. -/
def TreeOK' (B : List ℤ) (T : Finset ℤ) : Option PTree → Prop
  | none => B = []
  | some t => t.Sorted ∧ PTree.Valid (winZ B) t ∧
      t.leaves = ((cands B).sort (· ≤ ·)).map (fun u => (u, ((T.filter (· ≤ u)).card : ℤ))) ∧
      t.height ≤ Nat.clog 2 B.length

/-- Block `j`'s tree agrees with the state. -/
abbrev TreeOK (s : State) (j : ℕ) (t : Option PTree) : Prop :=
  TreeOK' (blk s j) (s.tails.getD (j - 1) ∅) t

/-- The composition identity (P9) at block `j`, on `[lo, ∞)`, for the stored sets. -/
def CompOK (s : State) (j : ℕ) : Prop :=
  ∀ v, loOf s ≤ v → gmax (fun u => (stored s (j - 1) u : ℤ)) (winZ (blk s j)) (loOf s) v =
    ((stored s j v : ℤ) : WithBot ℤ)

theorem stored_mono (s : State) (k : ℕ) : Monotone (fun u => (stored s k u : ℤ)) := by
  intro u u' h
  simp only [stored, Nat.cast_le]
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩)

theorem sort_lt (S : Finset ℤ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort S _).and (Finset.sort_nodup S _)).imp
    (fun h => lt_of_le_of_ne h.1 h.2)

theorem cands_eq_empty {B : List ℤ} (h : B = []) : cands B = ∅ := by
  subst h; rfl

/-! ### `probeT` is `probe` -/

theorem probeT_eq (s : State) (trees : List (Option PTree)) (k : ℕ)
    (hT : TreeOK s k (trees.getD k none)) (l r v : ℤ) :
    probeT s trees k l r v = probe (fun u => (stored s (k - 1) u : ℤ)) (blk s k) l r v := by
  unfold probeT
  rcases ht : trees.getD k none with _ | t
  · rw [ht] at hT
    change blk s k = [] at hT
    rw [probe_eq_ite _ (stored_mono s (k - 1))]
    split_ifs
    · rw [cands_eq_empty hT]
      simp [maxOn]
    · rfl
  · rw [ht] at hT
    obtain ⟨hs, hv, hl, -⟩ := hT
    split_ifs with hlr
    · rw [probe_via_tree _ (stored_mono s (k - 1)) (blk s k) t hs hv ?_ ?_ l r v hlr]
      · intro p hp
        rw [hl] at hp
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hp
        rfl
      · intro u
        rw [hl, List.map_map]
        simp
    · rw [probe_eq_ite _ (stored_mono s (k - 1)), ite_eq_right_iff.2 (fun h => absurd h hlr)]

/-! ### Ranges of Cor 7.4 as probes, clamped at `lo` (no side condition) -/

theorem gmax_eq_probe (g : ℤ → ℤ) (B : List ℤ) (lo v : ℤ) :
    gmax g (winZ B) lo v = probe g B lo v v := by
  simp [gmax, probe]

theorem maxOn_Ico_eq_probe' (g : ℤ → ℤ) (B : List ℤ) (lo α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    maxOn ((Finset.Icc lo v).filter (fun u : ℤ => α ≤ u ∧ (u : WithTop ℤ) < β))
      (fun u => g u + winZ B u v) = probe g B (max lo α) (rOf β v) v := by
  unfold probe
  congr 1
  ext u
  induction β using WithTop.recTopCoe with
  | top => simp [rOf]; omega
  | coe t =>
    simp only [Finset.mem_filter, Finset.mem_Icc, rOf, WithTop.coe_lt_coe]
    simp
    omega

theorem maxOn_ge_eq_probe' (g : ℤ → ℤ) (B : List ℤ) (lo : ℤ) (β : WithTop ℤ) (v : ℤ) :
    maxOn ((Finset.Icc lo v).filter (fun u : ℤ => β ≤ (u : WithTop ℤ)))
      (fun u => g u + winZ B u v) =
      match β with
      | ⊤ => ⊥
      | (t : ℤ) => probe g B (max lo t) v v := by
  induction β using WithTop.recTopCoe with
  | top => simp [maxOn]
  | coe t =>
    unfold probe
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, WithTop.coe_le_coe]
    simp
    omega

/-! ### The predicates agree on `[lo, ∞)` -/

theorem predL_iff_predLT (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ)
    (α : ℤ) (β : WithTop ℤ) (hT : TreeOK s k (trees.getD k none)) (hC : CompOK s k)
    (v : ℤ) (hv : loOf s ≤ v) :
    predL (waveProfile s del k α β) (winZ (blk s k)) (loOf s) α v ↔
      predLT s trees del k α β v := by
  unfold predLT ghatT
  rw [probeT_eq s trees k hT, probeT_eq s trees k hT]
  cases del with
  | true =>
    simp only [waveProfile, ↓reduceIte, predL]
    rw [maxOn_lt_eq_probe, hC v hv]
  | false =>
    simp only [waveProfile, Bool.false_eq_true, ↓reduceIte]
    rw [predL_add_ind (fun u => (stored s (k - 1) u : ℤ)), maxOn_lt_eq_probe, hC v hv,
      maxOn_Ico_eq_probe']

theorem predR_iff_predRT (s : State) (trees : List (Option PTree)) (del : Bool) (k : ℕ)
    (α : ℤ) (β : WithTop ℤ) (hT : TreeOK s k (trees.getD k none)) (hC : CompOK s k)
    (v : ℤ) (hv : loOf s ≤ v) :
    predR (waveProfile s del k α β) (winZ (blk s k)) (loOf s) β v ↔
      predRT s trees del k α β v := by
  induction β using WithTop.recTopCoe with
  | top =>
    have e := maxOn_ge_eq_probe' (fun u => (stored s (k - 1) u : ℤ)) (blk s k) (loOf s) ⊤ v
    unfold predRT ghatT
    rw [probeT_eq s trees k hT]
    cases del with
    | true =>
      simp only [waveProfile, ↓reduceIte, predR]
      rw [hC v hv, e]
    | false =>
      simp only [waveProfile, Bool.false_eq_true, ↓reduceIte]
      rw [predR_add_ind (fun u => (stored s (k - 1) u : ℤ)), hC v hv, maxOn_Ico_eq_probe', e]
  | coe t =>
    have e : maxOn ((Finset.Icc (loOf s) v).filter (fun u : ℤ => (t : WithTop ℤ) ≤ (u : WithTop ℤ)))
        (fun u => (stored s (k - 1) u : ℤ) + winZ (blk s k) u v) =
        probe (fun u => (stored s (k - 1) u : ℤ)) (blk s k) (max (loOf s) t) v v :=
      maxOn_ge_eq_probe' (fun u => (stored s (k - 1) u : ℤ)) (blk s k) (loOf s) t v
    show _ ↔ probeT s trees k (max (loOf s) t) v v < ghatT s trees del k α t v
    unfold ghatT
    rw [probeT_eq s trees k hT, probeT_eq s trees k hT]
    cases del with
    | true =>
      simp only [waveProfile, ↓reduceIte, predR]
      rw [hC v hv, e]
    | false =>
      simp only [waveProfile, Bool.false_eq_true, ↓reduceIte]
      rw [predR_add_ind (fun u => (stored s (k - 1) u : ℤ)), hC v hv, maxOn_Ico_eq_probe', e]

/-! ### `search` depends on its predicates only on `[lo, ∞)` -/

theorem search_congr (P P' Q Q' : ℤ → Prop) [DecidablePred P] [DecidablePred P']
    [DecidablePred Q] [DecidablePred Q'] (lo vtop : ℤ) (W : Finset ℤ) (hlo : lo ≤ vtop)
    (hP : ∀ v, lo ≤ v → (P v ↔ P' v)) (hQ : ∀ v, lo ≤ v → (Q v ↔ Q' v)) :
    search P Q lo vtop W = search P' Q' lo vtop W := by
  have e1 : W.filter (fun v => lo ≤ v ∧ P v) = W.filter (fun v => lo ≤ v ∧ P' v) :=
    Finset.filter_congr (fun v _ => ⟨fun h => ⟨h.1, (hP v h.1).1 h.2⟩,
      fun h => ⟨h.1, (hP v h.1).2 h.2⟩⟩)
  have e2 : W.filter (fun w => lo ≤ w - 1 ∧ Q (w - 1)) =
      W.filter (fun w => lo ≤ w - 1 ∧ Q' (w - 1)) :=
    Finset.filter_congr (fun v _ => ⟨fun h => ⟨h.1, (hQ _ h.1).1 h.2⟩,
      fun h => ⟨h.1, (hQ _ h.1).2 h.2⟩⟩)
  have e3 : Q vtop ↔ Q' vtop := hQ vtop hlo
  unfold search
  rw [e1, e2]
  by_cases hq : Q vtop
  · simp [hq, e3.1 hq]
  · simp [hq, mt e3.2 hq]

theorem loOf_le_vtopOf (s : State) : loOf s ≤ vtopOf s := by
  unfold loOf vtopOf
  split_ifs with h
  · have := Finset.min'_le_max' s.W h
    omega
  · exact le_rfl

/-! ### The waves agree -/

theorem waveFromT_eq (s : State) (trees : List (Option PTree)) (del : Bool) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ),
      (∀ j, k ≤ j → j ≤ numBlocks s → TreeOK s j (trees.getD j none) ∧ CompOK s j) →
      waveFromT s trees del fuel k α β = waveFrom s del fuel k α β := by
  intro fuel
  induction fuel with
  | zero => intro k α β _; rfl
  | succ fuel ih =>
    intro k α β h
    simp only [waveFromT, waveFrom]
    split_ifs with hK
    · rfl
    · obtain ⟨hT, hC⟩ := h k le_rfl (by omega)
      rw [search_congr (predLT s trees del k α β) (predL (waveProfile s del k α β)
          (winZ (blk s k)) (loOf s) α) (predRT s trees del k α β)
          (predR (waveProfile s del k α β) (winZ (blk s k)) (loOf s) β) (loOf s) (vtopOf s)
          s.W (loOf_le_vtopOf s)
          (fun v hv => (predL_iff_predLT s trees del k α β hT hC v hv).symm)
          (fun v hv => (predR_iff_predRT s trees del k α β hT hC v hv).symm)]
      generalize search (predL (waveProfile s del k α β) (winZ (blk s k)) (loOf s) α)
        (predR (waveProfile s del k α β) (winZ (blk s k)) (loOf s) β) (loOf s) (vtopOf s)
        s.W = o
      rcases o with _ | ⟨L, β'⟩
      · rfl
      · simp only
        rw [ih (k + 1) L β' (fun j hj hjK => h j (by omega) hjK)]

end DynLIS
