import RangeLIS.KTreeRun
import RangeLIS.TradeoffSided

/-!
# R4: queries from the stored tree, and the design end to end

Definitions in `RangeLIS/KTreeDefs.lean` (`kPieces`, `kQuery`). The capped answer is read from
stored deaths only; fed to the pivot combiner of RESULT §4 (`combine`, `pivotEst` as in R2,
`RangeLIS/TradeoffSided.lean`) it gives the exact range LIS. As for R2, the one-sided structure
at the pivots enters as the hypothesis `OneSided.Exact` (for the √N structure:
`sqrtPrefix_exact`, `RangeLIS/Link.lean`).
-/

namespace RangeLIS

theorem mem_pts_bounds {A : Arr} {a b : ℕ} {p : Pt} (hp : p ∈ pts A a b) : a ≤ p.1 ∧ p.1 ≤ b := by
  unfold pts at hp
  simp only [List.mem_filterMap, List.mem_range'_1, Option.map_eq_some_iff] at hp
  obtain ⟨i, hi, v, _, rfl⟩ := hp
  simp only; omega

theorem kPieces_out (st : STree) {lo len l r : ℕ} (h : r < lo ∨ lo + len ≤ l ∨ len = 0) :
    kPieces st lo len l r = [] := by
  rw [kPieces.eq_def]; simp only [h, ↓reduceIte]

theorem kPieces_full (st : STree) {lo len l r : ℕ} (h : l ≤ lo ∧ lo + len ≤ r + 1) :
    (kPieces st lo len l r).length ≤ 1 := by
  rw [kPieces.eq_def]
  split_ifs <;> simp

theorem kPieces_split {sa sb : STree} {p m : ℕ → ℕ} {lo len l r : ℕ}
    (h1 : ¬ (r < lo ∨ lo + len ≤ l ∨ len = 0)) (h2 : ¬ (l ≤ lo ∧ lo + len ≤ r + 1)) :
    kPieces (.node p m sa sb) lo len l r =
      kPieces sa lo (len / 2) l r ++ kPieces sb (lo + len / 2) (len - len / 2) l r := by
  rw [kPieces.eq_def]; simp only [h1, h2, ↓reduceIte]

theorem kPieces_leaf {p m : ℕ → ℕ} {lo len l r : ℕ} (h2 : ¬ (l ≤ lo ∧ lo + len ≤ r + 1)) :
    kPieces (.leaf p m) lo len l r = [] := by
  rw [kPieces.eq_def]; split_ifs <;> simp_all

theorem clog_half_le (len : ℕ) : Nat.clog 2 (len / 2) ≤ Nat.clog 2 len :=
  Nat.clog_mono_right _ (Nat.div_le_self _ _)

theorem clog_ceil_succ {len : ℕ} (h : 2 ≤ len) :
    Nat.clog 2 (len - len / 2) + 1 = Nat.clog 2 len := by
  rw [Nat.clog_of_two_le (by norm_num) h]
  congr 2; omega


/-- A range touching one end of the node: at most `⌈log₂ len⌉ + 1` pieces. -/
theorem kPieces_length_side (l r : ℕ) : ∀ len (st : STree) (lo : ℕ),
    (l ≤ lo ∨ lo + len ≤ r + 1) → (kPieces st lo len l r).length ≤ Nat.clog 2 len + 1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro st lo hside
    by_cases h1 : r < lo ∨ lo + len ≤ l ∨ len = 0
    · rw [kPieces_out st h1]; simp
    by_cases h2 : l ≤ lo ∧ lo + len ≤ r + 1
    · exact (kPieces_full st h2).trans (by omega)
    cases st with
    | leaf p m => rw [kPieces_leaf h2]; simp
    | node p m sa sb =>
      have hlen : 2 ≤ len := by omega
      rw [kPieces_split h1 h2, List.length_append, ← clog_ceil_succ hlen]
      have hc : Nat.clog 2 (len / 2) ≤ Nat.clog 2 (len - len / 2) :=
        Nat.clog_mono_right _ (by omega)
      rcases hside with hs | hs
      · by_cases hr : r < lo + len / 2
        · rw [kPieces_out sb (Or.inl hr)]
          have := ih (len / 2) (by omega) sa lo (Or.inl hs)
          simp; omega
        · have := kPieces_full sa (lo := lo) (len := len / 2) (l := l) (r := r) ⟨hs, by omega⟩
          have := ih (len - len / 2) (by omega) sb (lo + len / 2) (Or.inl (by omega))
          omega
      · by_cases hl : lo + len / 2 ≤ l
        · rw [kPieces_out sa (Or.inr (Or.inl hl))]
          have := ih (len - len / 2) (by omega) sb (lo + len / 2) (Or.inr (by omega))
          simp; omega
        · have := kPieces_full sb (lo := lo + len / 2) (len := len - len / 2) (l := l) (r := r)
            ⟨by omega, by omega⟩
          have := ih (len / 2) (by omega) sa lo (Or.inr (by omega))
          omega

theorem kPieces_length_gen (l r : ℕ) : ∀ len (st : STree) (lo : ℕ),
    (kPieces st lo len l r).length ≤ 2 * (Nat.clog 2 len + 1) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro st lo
    by_cases h1 : r < lo ∨ lo + len ≤ l ∨ len = 0
    · rw [kPieces_out st h1]; simp
    by_cases h2 : l ≤ lo ∧ lo + len ≤ r + 1
    · exact (kPieces_full st h2).trans (by omega)
    cases st with
    | leaf p m => rw [kPieces_leaf h2]; simp
    | node p m sa sb =>
      have hlen : 2 ≤ len := by omega
      rw [kPieces_split h1 h2, List.length_append, ← clog_ceil_succ hlen]
      have hc := clog_half_le len
      rw [← clog_ceil_succ hlen] at hc
      by_cases hr : r < lo + len / 2
      · rw [kPieces_out sb (Or.inl hr)]
        have := ih (len / 2) (by omega) sa lo
        simp; omega
      by_cases hl : lo + len / 2 ≤ l
      · rw [kPieces_out sa (Or.inr (Or.inl hl))]
        have := ih (len - len / 2) (by omega) sb (lo + len / 2)
        simp; omega
      have := kPieces_length_side l r (len / 2) sa lo (Or.inr (by omega))
      have := kPieces_length_side l r (len - len / 2) sb (lo + len / 2) (Or.inl (by omega))
      omega

/-- At most `2 (⌈log₂ n⌉ + 1)` canonical nodes. -/
theorem kPieces_length (st : STree) (n l r : ℕ) :
    (kPieces st 0 n l r).length ≤ 2 * (Nat.clog 2 n + 1) := by
  exact kPieces_length_gen l r n st 0


/-! ### The capped query -/

theorem kPieces_full_eq (st : STree) {lo len l r : ℕ} (h1 : ¬ (r < lo ∨ lo + len ≤ l ∨ len = 0))
    (h2 : l ≤ lo ∧ lo + len ≤ r + 1) : kPieces st lo len l r = [st.phi] := by
  rw [kPieces.eq_def]; simp only [h1, h2, and_self, ↓reduceIte]

theorem posTree_node (A : Arr) (lo : ℕ) {len : ℕ} (h : 2 ≤ len) :
    posTree A lo len = .node (posTree A lo (len / 2)) (posTree A (lo + len / 2) (len - len / 2)) := by
  rw [posTree]; simp only [show ¬ len ≤ 1 by omega, ↓reduceDIte]

theorem filter_pts_nil {A : Arr} {a b l r : ℕ} (h : b < l ∨ r < a) :
    (pts A a b).filter (fun p => decide (l ≤ p.1 ∧ p.1 ≤ r)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  have := mem_pts_bounds hp
  simp only [decide_eq_true_eq]; omega

theorem filter_pts_self {A : Arr} {a b l r : ℕ} (h1 : l ≤ a) (h2 : b ≤ r) :
    (pts A a b).filter (fun p => decide (l ≤ p.1 ∧ p.1 ≤ r)) = pts A a b := by
  rw [List.filter_eq_self]
  intro p hp
  have := mem_pts_bounds hp
  simp only [decide_eq_true_eq]; omega

theorem filter_pts_eq (A : Arr) {a b l r : ℕ} (hal : a ≤ l) (hlr : l ≤ r) (hrb : r ≤ b) :
    (pts A a b).filter (fun p => decide (l ≤ p.1 ∧ p.1 ≤ r)) = pts A l r := by
  rw [← pts_append A a r b (by omega) hrb, List.filter_append,
    filter_pts_nil (b := b) (Or.inr (by omega)), List.append_nil]
  rcases Nat.eq_or_lt_of_le hal with rfl | hal'
  · exact filter_pts_self le_rfl le_rfl
  · rw [← pts_append A a (l - 1) r (by omega) (by omega), show l - 1 + 1 = l by omega,
      List.filter_append, filter_pts_nil (Or.inl (by omega)), filter_pts_self le_rfl le_rfl,
      List.nil_append]

/-- A stored `φ` that is the true kernel of the points `D` on the grid. -/
def PieceOK (τ : ℕ) (ks : List Key) (φ : ℕ → ℕ) (D : List Pt) : Prop :=
  ∀ i, 1 ≤ i → i ≤ ks.length → φ i = kPhi (gridC τ D ks) ks.length i

/-- The canonical pieces of `[l, r]` in a true subtree over `lo .. lo+len−1`: their stored `φ`
are the true kernels of point lists that concatenate to the points of the node inside `[l, r]`. -/
theorem kPieces_pts (τ : ℕ) (ks : List Key) (A : Arr) (l r : ℕ) : ∀ len (st : STree) (lo : ℕ),
    0 < len → KTrue τ ks (posTree A lo len) st →
    ∃ Ds : List (List Pt), List.Forall₂ (PieceOK τ ks) (kPieces st lo len l r) Ds ∧
      Ds.flatten = (pts A lo (lo + len - 1)).filter (fun p => decide (l ≤ p.1 ∧ p.1 ≤ r)) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro st lo hlen hst
    by_cases h1 : r < lo ∨ lo + len ≤ l ∨ len = 0
    · refine ⟨[], ?_, ?_⟩
      · rw [kPieces_out st h1]; exact List.Forall₂.nil
      · rw [filter_pts_nil (by omega)]; rfl
    by_cases h2 : l ≤ lo ∧ lo + len ≤ r + 1
    · refine ⟨[(posTree A lo len).pts], ?_, ?_⟩
      · rw [kPieces_full_eq st h1 h2]
        exact List.Forall₂.cons (KTrue_phi hst) List.Forall₂.nil
      · rw [List.flatten_singleton, posTree_pts A lo len hlen, filter_pts_self h2.1 (by omega)]
    have hlen2 : 2 ≤ len := by omega
    rw [posTree_node A lo hlen2] at hst
    cases st with
    | leaf p m => exact hst.elim
    | node p m sa sb =>
      obtain ⟨-, ha, hb⟩ := hst
      obtain ⟨D₁, hF₁, hD₁⟩ := ih (len / 2) (by omega) sa lo (by omega) ha
      obtain ⟨D₂, hF₂, hD₂⟩ := ih (len - len / 2) (by omega) sb (lo + len / 2) (by omega) hb
      refine ⟨D₁ ++ D₂, ?_, ?_⟩
      · rw [kPieces_split h1 h2]; exact List.rel_append hF₁ hF₂
      · rw [List.flatten_append, hD₁, hD₂, ← List.filter_append,
          show lo + len / 2 + (len - len / 2) - 1 = lo + len - 1 by omega]
        have e := pts_append A lo (lo + len / 2 - 1) (lo + len - 1) (by omega) (by omega)
        rw [show lo + len / 2 - 1 + 1 = lo + len / 2 by omega] at e
        rw [e]

/-- Folding stored pieces by counting agrees on the grid with folding the true matrices. -/
theorem fold_gridEq (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) :
    ∀ {φs : List (ℕ → ℕ)} {Ds : List (List Pt)}, List.Forall₂ (PieceOK τ ks) φs Ds →
    (∀ D ∈ Ds, D.Pairwise (fun x y => x.1 < y.1)) → (∀ D ∈ Ds, ∀ p ∈ D, key p ∈ ks) →
    GridEq ks.length (φs.foldr (fun φ C => capProd τ (cntC φ) C) (fun _ _ => 0))
      (capFold τ ks Ds) := by
  intro φs Ds hF
  induction hF with
  | nil => intro _ _ a b _ _; rfl
  | @cons φ D φs Ds hφ _ ih =>
    intro hpw hsub a b hab hb
    have hg := cntC_gridEq (gridC_kwin τ (hpw D (by simp)) hks (hsub D (by simp))) hφ
    have ih' := ih (fun D' hD' => hpw D' (by simp [hD'])) (fun D' hD' => hsub D' (by simp [hD']))
    show capProd τ (cntC φ) _ a b = capProd τ (gridC τ D ks) (capFold τ ks Ds) a b
    unfold capProd
    congr 1
    apply Finset.sup_congr rfl
    intro m hm
    have hm' := Finset.mem_Icc.1 hm
    rw [hg a m hm'.1 (by omega)]
    exact congrArg _ (ih' m b hm'.2 hb)

/-- **The capped query.** From a true stored tree, `kQuery` is `min(LIS(A[l..r]), τ)`. -/
theorem kQuery_eq (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks) {st : STree}
    (hst : KTrue τ ks (posTree A 0 A.length) st) {l r : ℕ} (hlr : l ≤ r) (hr : r < A.length) :
    kQuery τ ks.length st A.length l r = min (rangeLis A l r) τ := by
  obtain ⟨Ds, hF, hflat⟩ := kPieces_pts τ ks A l r A.length st 0 (by omega) hst
  rw [zero_add] at hflat
  have hsub : ∀ p ∈ Ds.flatten, key p ∈ ks := fun p hp => by
    rw [hflat] at hp; exact hA p (List.mem_of_mem_filter hp)
  rw [filter_pts_eq A (Nat.zero_le _) hlr (by omega)] at hflat
  have hpw : Ds.flatten.Pairwise (fun x y => x.1 < y.1) := hflat ▸ pts_pairwise A l r
  have hpwD := (List.pairwise_flatten.1 hpw).1
  unfold kQuery
  rw [fold_gridEq τ hks hF hpwD (fun D hD p hp => hsub p (List.mem_flatten.2 ⟨D, hD, hp⟩)) 0
      ks.length (Nat.zero_le _) le_rfl, capFold_eq τ hks hpw hsub (Nat.zero_le _) le_rfl, hflat,
    capped_range_query τ A l r hks (hflat ▸ hsub)]


/-- The capped answer after a run, from `kBuild`, `kRun` and `kQuery_eq`. -/
theorem kQuery_run (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < a₀.length) :
    kQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length))) a₀.length l r =
      min (rangeLis (opsApply a₀ ops) l r) τ := by
  have hlen := length_opsApply a₀ ops
  have hst := kRun_true τ hks a₀ ops hall (kBuild_true τ ks (posTree a₀ 0 a₀.length))
  have hA : ∀ p ∈ pts (opsApply a₀ ops) 0 ((opsApply a₀ ops).length - 1), key p ∈ ks := by
    have := hall ops.length le_rfl
    rw [List.take_length] at this
    rwa [hlen]
  rw [← hlen] at hst hr ⊢
  exact kQuery_eq τ hks hA hst hlr hr

/-- **R4, end to end.** The tree built for `a₀` and run through `ops`, queried at `[l, r]`,
combined with the pivot estimates (pivots no assignment touched since their instances were
built), returns the exact range LIS of the current array under RESULT's premise (`LIS ≤ τ` or
the sample meets a maximum chain). -/
theorem r4_end_to_end (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z)
    (h : rangeLis (opsApply a₀ ops) l r ≤ τ ∨ ∃ c, IsChain (opsApply a₀ ops) l r c ∧
      c.length = rangeLis (opsApply a₀ ops) l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (kQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r) S (opsApply a₀ ops) l r (fun z => pivotEst O (base z) (opz z) l r z) =
      rangeLis (opsApply a₀ ops) l r := by
  rw [kQuery_run τ hks a₀ ops hall hlr hr]
  exact r2_end_to_end_rebuild O hO (opsApply a₀ ops) base opz τ l r S
    (by rw [length_opsApply]; omega) hcur havoid h

/-- **R4, soundness.** Whatever the sample and the cap, the answer never exceeds the range LIS
(pivots built on `a₀` that no assignment touched). -/
theorem r4_le (O : OneSided) (hO : O.Exact) (τ : ℕ) {ks : List Key}
    (hks : ks.Pairwise (· < ·)) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (l r : ℕ) (S : Finset ℕ) (hlr : l ≤ r) (hr : r < a₀.length)
    (havoid : ∀ z ∈ S, ∀ po ∈ ops, po.1 ≠ z) :
    combine (kQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r) S (opsApply a₀ ops) l r (pivotEst O a₀ ops l r) ≤
      rangeLis (opsApply a₀ ops) l r := by
  rw [kQuery_run τ hks a₀ ops hall hlr hr]
  exact r2_le O hO a₀ ops τ l r S (by omega) havoid

end RangeLIS
