import RangeLIS.TreeAlgNodeSide
import RangeLIS.ZoneProse

/-!
# One node of a phase: the reported columns of the two children

Proofs about `colsLow` and `colsUp` (`TreeAlgDefs.lean`). `xrows φ K` lists the rows `s ≤ K` with death `φ(s) > K`,
increasing; their number is the window `C(0, K]` (`xrows_length`).
* `colsLow_isCols`: the deaths of these rows and the unmatched columns `> K` are the columns `r > K` with a match `≤ K`,
  each once, with their matches.
* `colsUp_isCols`: the same for the upper child with the grid reversed, at the cut `n − K`.
* `colsLow_cost`, `colsUp_cost`: the steps.
-/

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {n K : ℕ} {C : ℕ → ℕ → ℕ}

/-! ### The crossing rows -/

/-- The rows `s ≤ K` with death `> K`, increasing. -/
def xrows (φ : ℕ → ℕ) (K : ℕ) : List ℕ := (List.range' 1 K).filter (fun s => decide (K < φ s))

theorem mem_xrows {φ : ℕ → ℕ} {s : ℕ} : s ∈ xrows φ K ↔ 1 ≤ s ∧ s ≤ K ∧ K < φ s := by
  simp only [xrows, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  omega

theorem xrows_pairwise (φ : ℕ → ℕ) (K : ℕ) : (xrows φ K).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range'

theorem xrows_nodup (φ : ℕ → ℕ) (K : ℕ) : (xrows φ K).Nodup := (xrows_pairwise φ K).imp ne_of_lt

theorem xrows_eq (C : ℕ → ℕ → ℕ) (n K : ℕ) : xrows (kPhi C n) K = zrows C n K :=
  List.Pairwise.eq_of_mem_iff (xrows_pairwise _ _) (zrows_pairwise _ _ _) fun s => by rw [mem_xrows, mem_zrows]

theorem xrows_length (hC : KWin n C) (hK : K ≤ n) : (xrows (kPhi C n) K).length = C 0 K := by
  rw [xrows_eq, zrows_length hC hK]

/-- What `crossX` returns on a store. -/
theorem cross_store {S : KS} (h : KerOf n C S) (hK : K ≤ n) :
    (crossX (n + 2) K S.pts 1 n []).val = (xrows (kPhi C n) K).map (fun s => (s, kPhi C n s)) ∧
      (crossX (n + 2) K S.pts 1 n []).cost ≤ cCross * ((xrows (kPhi C n) K).length + 1) * lgn n ^ 2 :=
  crossX_spec h.pts (fun s _ _ => kPhi_le_succ C n s) hK

/-- A column is unmatched iff its match is 0. -/
theorem kLam_zero_iff (hC : KWin n C) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ n) : kLam C r = 0 ↔ C 0 (r - 1) < C 0 r := by
  rw [← kLam_le_iff hC (by omega) hr, Nat.le_zero]

theorem mem_unm {S : KS} (hC : KWin n C) (h : KerOf n C S) {r : ℕ} :
    r ∈ S.unm ↔ 1 ≤ r ∧ r ≤ n ∧ kLam C r = 0 := by
  rw [h.unm r]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (kLam_zero_iff hC h1 h2).2 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (kLam_zero_iff hC h1 h2).1 h3⟩

/-! ### The lower child -/

theorem colsLow_val {S : KS} (h : KerOf n C S) (hK : K ≤ n) :
    (colsLow n K S).val = ((xrows (kPhi C n) K).filter (fun s => decide (kPhi C n s ≤ n))).map
      (fun s => (kPhi C n s, s)) ++ (S.unm.filter (fun r => decide (K < r))).map (fun r => (r, 0)) := by
  simp only [colsLow, val_bind, val_filterL, val_mapL, val_appendL, (cross_store h hK).1, List.filter_map, List.map_map]
  rfl

/-- **The reported columns of the lower child.** -/
theorem colsLow_isCols {S : KS} (hC : KWin n C) (h : KerOf n C S) (hK : K ≤ n) :
    IsCols C n K (colsLow n K S).val := by
  rw [colsLow_val h hK]
  have hφ : ∀ s, s ∈ xrows (kPhi C n) K → kPhi C n s ≤ n → kLam C (kPhi C n s) = s := fun s hs hn => by
    obtain ⟨h1, h2, h3⟩ := mem_xrows.1 hs
    exact (kernel_match hC h1 (by omega) hn).1 rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    rcases hp with ⟨s, ⟨hs, hn⟩, rfl⟩ | ⟨r, ⟨hr, _⟩, rfl⟩
    · exact (hφ s hs hn).symm
    · exact ((mem_unm hC h).1 hr).2.2.symm
  · intro r
    rw [mem_zcols]
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Function.comp_apply]
    constructor
    · rintro (⟨s, ⟨hs, hn⟩, rfl⟩ | ⟨r, ⟨hr, hK'⟩, rfl⟩)
      · obtain ⟨_, h2, h3⟩ := mem_xrows.1 hs
        exact ⟨h3, hn, by rw [hφ s hs hn]; exact h2⟩
      · obtain ⟨_, h2, h3⟩ := (mem_unm hC h).1 hr
        exact ⟨hK', h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_zero_or_pos (kLam C r) with h0 | h0
      · exact Or.inr ⟨r, ⟨(mem_unm hC h).2 ⟨by omega, h2, h0⟩, h1⟩, rfl⟩
      · have e := (kernel_match hC h0 (by omega) h2).2 rfl
        exact Or.inl ⟨kLam C r, ⟨mem_xrows.2 ⟨h0, h3, by omega⟩, by omega⟩, e⟩
  · refine List.Nodup.append ?_ ?_ ?_
    · exact ((xrows_nodup _ _).filter _).map fun a b e => (Prod.ext_iff.1 e).2
    · have hu : S.unm.Nodup := h.sorted.imp ne_of_lt
      exact List.Nodup.map (fun a b e => (Prod.ext_iff.1 e).1) (hu.filter _)
    · intro p h1 h2
      simp only [List.mem_map, List.mem_filter] at h1 h2
      obtain ⟨s, ⟨hs, _⟩, rfl⟩ := h1
      obtain ⟨r, _, e⟩ := h2
      have := (mem_xrows.1 hs).1
      have := (Prod.ext_iff.1 e).2
      simp only at this
      omega

theorem colsLow_cost {S : KS} (hC : KWin n C) (h : KerOf n C S) (hK : K ≤ n) {q : ℕ}
    (hq : ∀ a b, a ≤ b → b ≤ n → C a b ≤ q) :
    (colsLow n K S).cost ≤ (cCross + 2) * (q + 1) * lgn n ^ 2 := by
  have h1 := xrows_length hC hK
  have h2 := unm_length hC h
  have h3 := hq 0 K (by omega) hK
  have h4 := hq 0 n (by omega) le_rfl
  have hc := (cross_store h hK).2
  have f1 := List.length_filter_le (fun e : ℕ × ℕ => decide (e.2 ≤ n))
    ((xrows (kPhi C n) K).map (fun s => (s, kPhi C n s)))
  have f2 := List.length_filter_le (fun r => decide (K < r)) S.unm
  rw [List.length_map] at f1
  simp only [colsLow, cost_bind, val_filterL, val_mapL, (cross_store h hK).1, cost_tick, cost_filterL, cost_mapL,
    cost_appendL, List.length_map]
  have m1 : cCross * ((xrows (kPhi C n) K).length + 1) * lgn n ^ 2 ≤ cCross * (q + 1) * lgn n ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have m2 : (q + 1) * 8 ≤ (q + 1) * (2 * lgn n ^ 2) := by
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.pow_le_pow_left (two_le_lgn n) 2
    omega
  have e : (cCross + 2) * (q + 1) * lgn n ^ 2 = cCross * (q + 1) * lgn n ^ 2 + (q + 1) * (2 * lgn n ^ 2) := by ring
  omega

/-! ### The upper child -/

theorem colsUp_val {S : KS} (h : KerOf n C S) (hK : K ≤ n) :
    (colsUp n K S).val = (xrows (kPhi C n) K).map (fun s => (n + 1 - s, n + 1 - kPhi C n s)) := by
  simp only [colsUp, val_bind, val_mapL, (cross_store h hK).1, List.map_map]
  rfl

/-- **The reported columns of the upper child**, with the grid reversed. -/
theorem colsUp_isCols {S : KS} (hC : KWin n C) (h : KerOf n C S) (hK : K ≤ n) :
    IsCols (krev n C) n (n - K) (colsUp n K S).val := by
  rw [colsUp_val h hK]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, _⟩ := mem_xrows.1 hs
    simp only
    rw [kLam_krev hC (by omega) (by omega), show n + 1 - (n + 1 - s) = s by omega]
  · intro r
    rw [zcols_krev hC hK, List.mem_reverse, ← xrows_eq, List.map_map]
    rfl
  · refine (xrows_nodup _ _).map_on fun a ha b hb e => ?_
    have := mem_xrows.1 ha
    have := mem_xrows.1 hb
    have := (Prod.ext_iff.1 e).1
    simp only at this
    omega

theorem colsUp_cost {S : KS} (hC : KWin n C) (h : KerOf n C S) (hK : K ≤ n) {q : ℕ}
    (hq : ∀ a b, a ≤ b → b ≤ n → C a b ≤ q) :
    (colsUp n K S).cost ≤ (cCross + 2) * (q + 1) * lgn n ^ 2 := by
  have h1 := xrows_length hC hK
  have h3 := hq 0 K (by omega) hK
  have hc := (cross_store h hK).2
  simp only [colsUp, cost_bind, (cross_store h hK).1, cost_tick, cost_mapL, List.length_map]
  have m1 : cCross * ((xrows (kPhi C n) K).length + 1) * lgn n ^ 2 ≤ cCross * (q + 1) * lgn n ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have m2 : (q + 1) * 8 ≤ (q + 1) * (2 * lgn n ^ 2) := by
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.pow_le_pow_left (two_le_lgn n) 2
    omega
  have e : (cCross + 2) * (q + 1) * lgn n ^ 2 = cCross * (q + 1) * lgn n ^ 2 + (q + 1) * (2 * lgn n ^ 2) := by ring
  omega

/-- The number of reported columns on either side. -/
theorem isCols_length_le {cols : List (ℕ × ℕ)} (hC : KWin n C) (h : IsCols C n K cols) (hK : K ≤ n) {q : ℕ}
    (hq : ∀ a b, a ≤ b → b ≤ n → C a b ≤ q) : cols.length ≤ q := by
  rw [h.length, zcols_length hC hK]; exact hq _ _ hK le_rfl

end RangeLIS.TreeAlg.Node
