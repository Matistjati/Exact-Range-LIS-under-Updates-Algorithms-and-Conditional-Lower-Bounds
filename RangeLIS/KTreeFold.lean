import RangeLIS.KTreeFoldPiece
import RangeLIS.KTreeQuery

/-!
# The batched fold on the kernel tree: correctness and the count per query

Definitions in `RangeLIS/KTreeFoldDefs.lean`. Statements:
* `kFoldQuery_eq`: from a true stored tree, the batched fold returns exactly `kQuery` (every
  `τ`, every `l, r`, duplicates and absent universe keys included); with `kQuery_eq`,
  `kFoldQuery_eq_min` and `kFoldQuery_run` give the capped range LIS.
* `fPiece_cost`: one piece reads at most `2τ(⌊log₂τ⌋+1)(⌊log₂(N+1)⌋+1)` window values, for
  every window oracle; `kFoldQuery_cost`: a query reads at most `2(⌈log₂ n⌉+1)` times that
  (`kPieces_length`), for every stored tree.
-/

namespace RangeLIS

/-! ### The count -/

section Cost

variable {τ : ℕ} {C : ℕ → ℕ → ℕ} {t : List ℕ}

/-- One round: one `fMaxima` call on at most `τ` probes and at most `τ + 1` rows. -/
theorem fRound_cost (ht : t.length ≤ τ) {ivs : List (ℕ × ℕ)} (hiv : ivs.length ≤ τ) :
    (fRound τ C t ivs).2 ≤ 2 * τ * (Nat.log 2 τ + 1) := by
  show (fMaxima τ C t (fMids ivs) 0 t.length).2 ≤ _
  by_cases hne : fMids ivs = []
  · rw [hne, fMaxima_nil]; exact Nat.zero_le _
  · have hc := fMaxima_cost τ C t (fMids ivs) 0 t.length (Nat.zero_le _) hne
    have hq : (fMids ivs).length ≤ τ := le_trans (fMids_length_le ivs) hiv
    have hlog : Nat.log 2 (fMids ivs).length ≤ Nat.log 2 τ := Nat.log_mono_right hq
    have h1 : (fMaxima τ C t (fMids ivs) 0 t.length).2 ≤
        (t.length + (fMids ivs).length) * (Nat.log 2 (fMids ivs).length + 1) := by
      have e : (t.length + 1 - 0 + (fMids ivs).length) * (Nat.log 2 (fMids ivs).length + 1) =
          (t.length + (fMids ivs).length) * (Nat.log 2 (fMids ivs).length + 1) +
            (Nat.log 2 (fMids ivs).length + 1) := by
        rw [show t.length + 1 - 0 + (fMids ivs).length = t.length + (fMids ivs).length + 1 by omega,
          add_mul, one_mul]
      omega
    calc (fMaxima τ C t (fMids ivs) 0 t.length).2
        ≤ (t.length + (fMids ivs).length) * (Nat.log 2 (fMids ivs).length + 1) := h1
      _ ≤ (2 * τ) * (Nat.log 2 τ + 1) := Nat.mul_le_mul (by omega) (by omega)

theorem fRounds_cost (ht : t.length ≤ τ) : ∀ (k : ℕ) {ivs : List (ℕ × ℕ)}, ivs.length ≤ τ →
    (fRounds τ C t k ivs).2 ≤ k * (2 * τ * (Nat.log 2 τ + 1))
  | 0, _, _ => by simp [fRounds]
  | k + 1, ivs, hiv => by
    simp only [fRounds]
    have h1 := fRound_cost (C := C) ht hiv
    have h2 := fRounds_cost ht k (ivs := (fRound τ C t ivs).1) (by rw [fRound_length]; exact hiv)
    rw [Nat.succ_mul]; omega

/-- **Count of one piece.** At most `2τ(⌊log₂τ⌋+1)(⌊log₂(N+1)⌋+1)` window values, for every
window oracle `C`, whenever the input profile has at most `τ` step keys. -/
theorem fPiece_cost (N : ℕ) (C : ℕ → ℕ → ℕ) {t : List ℕ} (ht : t.length ≤ τ) :
    (fPiece τ N C t).2 ≤ 2 * τ * (Nat.log 2 τ + 1) * (Nat.log 2 (N + 1) + 1) := by
  show (fRounds τ C t (Nat.log 2 (N + 1) + 1) (List.replicate τ (0, N + 1))).2 ≤ _
  have := fRounds_cost (C := C) ht (Nat.log 2 (N + 1) + 1)
    (ivs := List.replicate τ (0, N + 1)) (by simp)
  rw [mul_comm (2 * τ * (Nat.log 2 τ + 1))]; exact this

/-- A piece returns at most `τ` step keys. -/
theorem fPiece_length_le (N : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) : (fPiece τ N C t).1.length ≤ τ := by
  show (((fRounds τ C t (Nat.log 2 (N + 1) + 1) (List.replicate τ (0, N + 1))).1.map
    Prod.fst).filter (fun x => decide (x ≤ N))).length ≤ τ
  refine le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map, fRounds_length, List.length_replicate]

theorem fFold_cost (N : ℕ) : ∀ (Cs : List (ℕ → ℕ → ℕ)) {t : List ℕ}, t.length ≤ τ →
    (fFold τ N Cs t).2 ≤ Cs.length * (2 * τ * (Nat.log 2 τ + 1) * (Nat.log 2 (N + 1) + 1))
  | [], _, _ => by simp [fFold]
  | C :: Cs, t, ht => by
    simp only [fFold, List.length_cons]
    have h1 := fPiece_cost (τ := τ) N C ht
    have h2 := fFold_cost N Cs (t := (fPiece τ N C t).1) (fPiece_length_le N C t)
    rw [Nat.succ_mul]; omega

end Cost

/-- **Count of a query.** For every stored tree, every `τ` and every `l, r`: at most
`2(⌈log₂ n⌉+1) · 2τ(⌊log₂τ⌋+1)(⌊log₂(N+1)⌋+1)` window values. -/
theorem kFoldQuery_cost (τ N : ℕ) (st : STree) (n l r : ℕ) :
    (kFoldQuery τ N st n l r).2 ≤
      2 * (Nat.clog 2 n + 1) * (2 * τ * (Nat.log 2 τ + 1) * (Nat.log 2 (N + 1) + 1)) := by
  show (fFold τ N ((kPieces st 0 n l r).map cntC) []).2 ≤ _
  refine le_trans (fFold_cost N _ (by simp)) ?_
  rw [List.length_map]
  exact Nat.mul_le_mul_right _ (kPieces_length st n l r)

/-! ### Correctness on the tree -/

theorem StepRep.congr {N : ℕ} {f g : ℕ → ℕ} {t : List ℕ} (h : StepRep N f t)
    (hfg : ∀ b, b ≤ N → f b = g b) : StepRep N g t :=
  ⟨h.1, fun j b hb => by rw [← hfg b hb]; exact h.2 j b hb⟩

theorem kf_gridC_nil (τ : ℕ) (ks : List Key) (a b : ℕ) : gridC τ [] ks a b = 0 := by
  simp [gridC, capWin, winD, lis]

/-- Folding the stored pieces from the profile of `P` gives the profile of `P` followed by the
pieces' points; read at `N`, its length is the capped window of everything. -/
theorem fFold_grid (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) :
    ∀ {φs : List (ℕ → ℕ)} {Ds : List (List Pt)}, List.Forall₂ (PieceOK τ ks) φs Ds →
    ∀ (P : List Pt) (t : List ℕ), (P ++ Ds.flatten).Pairwise (fun x y => x.1 < y.1) →
    (∀ p ∈ P ++ Ds.flatten, key p ∈ ks) →
    StepRep ks.length (fun b => gridC τ P ks 0 b) t →
    (fFold τ ks.length (φs.map cntC) t).1.length = gridC τ (P ++ Ds.flatten) ks 0 ks.length := by
  intro φs Ds hF
  induction hF with
  | nil =>
    intro P t _ _ hrep
    simp only [List.map_nil, fFold, List.flatten_nil, List.append_nil]
    exact hrep.len
  | @cons φ D φs Ds hφ _ ih =>
    intro P t hpw hsub hrep
    rw [List.flatten_cons, ← List.append_assoc] at hpw hsub ⊢
    have hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.1 hpw).1
    have hD : D.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.1 hPD).2.1
    have hsubPD : ∀ p ∈ P ++ D, key p ∈ ks := fun p hp => hsub p (List.mem_append_left _ hp)
    have hsubD : ∀ p ∈ D, key p ∈ ks := fun p hp => hsubPD p (List.mem_append_right _ hp)
    have hkw := gridC_kwin τ hD hks hsubD
    have hg := cntC_gridEq hkw hφ
    have hkw' : KWin ks.length (cntC φ) := kf_kwin_congr hkw hg
    have hpiece := fPiece_spec (τ := τ) hkw' hrep
    have hrep' : StepRep ks.length (fun b => gridC τ (P ++ D) ks 0 b)
        (fPiece τ ks.length (cntC φ) t).1 := by
      refine hpiece.congr (fun b hb => ?_)
      rw [gridC_product τ hPD hks hsubPD (Nat.zero_le _) hb]
      unfold vecStep
      congr 1
      apply Finset.sup_congr rfl
      intro m hm
      rw [hg m b (Finset.mem_Icc.1 hm).2 hb]
    simp only [List.map_cons, fFold]
    exact ih (P ++ D) _ hpw hsub hrep'

/-- **Correctness (a).** From a true stored tree, the batched fold returns exactly what
`kQuery` returns, for every cap `τ` and every `l, r`. -/
theorem kFoldQuery_eq (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks) {st : STree}
    (hst : KTrue τ ks (posTree A 0 A.length) st) (l r : ℕ) :
    (kFoldQuery τ ks.length st A.length l r).1 = kQuery τ ks.length st A.length l r := by
  rcases Nat.eq_zero_or_pos A.length with h0 | hpos
  · have e : kPieces st 0 A.length l r = [] := kPieces_out st (Or.inr (Or.inr h0))
    simp [kFoldQuery, kQuery, e, fFold]
  obtain ⟨Ds, hF, hflat⟩ := kPieces_pts τ ks A l r A.length st 0 hpos hst
  rw [zero_add] at hflat
  have hsub : ∀ p ∈ Ds.flatten, key p ∈ ks := fun p hp => by
    rw [hflat] at hp; exact hA p (List.mem_of_mem_filter hp)
  have hpw : Ds.flatten.Pairwise (fun x y => x.1 < y.1) := by
    rw [hflat]; exact (pts_pairwise A 0 (A.length - 1)).filter _
  have hpwD := (List.pairwise_flatten.1 hpw).1
  have hq : kQuery τ ks.length st A.length l r = gridC τ Ds.flatten ks 0 ks.length := by
    unfold kQuery
    rw [fold_gridEq τ hks hF hpwD (fun D hD p hp => hsub p (List.mem_flatten.2 ⟨D, hD, hp⟩)) 0
        ks.length (Nat.zero_le _) le_rfl, capFold_eq τ hks hpw hsub (Nat.zero_le _) le_rfl]
  rw [hq]
  have := fFold_grid τ hks hF [] [] (by simpa using hpw) (by simpa using hsub)
    ⟨by simp, fun j b _ => by simp [kf_gridC_nil]⟩
  simpa [kFoldQuery] using this

/-- With `kQuery_eq`: the batched fold answers the capped range LIS. -/
theorem kFoldQuery_eq_min (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks) {st : STree}
    (hst : KTrue τ ks (posTree A 0 A.length) st) {l r : ℕ} (hlr : l ≤ r) (hr : r < A.length) :
    (kFoldQuery τ ks.length st A.length l r).1 = min (rangeLis A l r) τ := by
  rw [kFoldQuery_eq τ hks hA hst l r, kQuery_eq τ hks hA hst hlr hr]

/-- The capped answer by the batched fold after a run, from `kBuild`, `kRun`. -/
theorem kFoldQuery_run (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    {l r : ℕ} (hlr : l ≤ r) (hr : r < a₀.length) :
    (kFoldQuery τ ks.length (kRun τ ks a₀ ops (kBuild τ ks (posTree a₀ 0 a₀.length)))
        a₀.length l r).1 = min (rangeLis (opsApply a₀ ops) l r) τ := by
  have hlen := length_opsApply a₀ ops
  have hst := kRun_true τ hks a₀ ops hall (kBuild_true τ ks (posTree a₀ 0 a₀.length))
  have hA : ∀ p ∈ pts (opsApply a₀ ops) 0 ((opsApply a₀ ops).length - 1), key p ∈ ks := by
    have := hall ops.length le_rfl
    rw [List.take_length] at this
    rwa [hlen]
  rw [← hlen] at hst hr ⊢
  exact kFoldQuery_eq_min τ hks hA hst hlr hr

end RangeLIS
