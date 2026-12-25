import RangeLIS.TreeAlgStoreBuild

/-!
# One stored kernel

Proofs. This file gives all that the rest of the tree uses of a store `KS` (`KerOf`, `TreeAlgSpec.lean`):
* here: `win_spec` (one window, `O(log² n)` steps) and `unm_length` (the number of unmatched columns);
* `TreeAlgStoreX.lean`: `getX_spec`, `XOK_congr`;
* `TreeAlgStoreMove.lean`: `crossX_spec`, `moveX_spec`;
* `TreeAlgStoreBuild.lean`: `searchS_spec`, `mkStore_spec`.

A window `(a, b]` is the number of rows `s` in it with a death `> b` (`kernel_rows`). The rows `s > a` with a stored
death `> b` are these and all stored rows `> b`, so the window is a difference of two counts.
-/

namespace RangeLIS.TreeAlg

open Steps Store

/-- One window: the matrix is read from the store. -/
theorem win_spec {n : ℕ} {C : ℕ → ℕ → ℕ} {S : KS} (hC : KWin n C) (h : KerOf n C S) {b : ℕ} (hb : b ≤ n) (a : ℕ) :
    (win n S a b).val = (if a ≤ b then C a b else 0) ∧ (win n S a b).cost ≤ cWin * lgn n ^ 2 := by
  have hp := lt_pow_lgn n
  have hL := two_le_lgn n
  obtain ⟨a1, a2⟩ := countX_spec (n := n) (a := a) (b := b) (lgn n) h.pts (by omega) le_rfl (by omega)
  obtain ⟨b1, b2⟩ := countX_spec (n := n) (a := b) (b := b) (lgn n) h.pts (by omega) le_rfl (by omega)
  simp only [win, val_bind, cost_bind, cost_tick, val_pure, cost_pure]
  constructor
  · rw [a1, b1]
    split_ifs with hab
    · rw [kernel_rows hC hab hb]
      have hs : cnt (fun s => a < s ∧ s < kPhi C n s ∧ b < kPhi C n s) 1 n =
          cnt (fun s => a < s ∧ s ≤ b ∧ b < kPhi C n s) 1 n +
            cnt (fun s => b < s ∧ s < kPhi C n s ∧ b < kPhi C n s) 1 n := by
        unfold cnt
        rw [← Finset.card_union_of_disjoint, ← Finset.filter_or]
        · congr 1
          exact Finset.filter_congr fun s _ => by omega
        · exact Finset.disjoint_filter.2 fun s _ h1 h2 => by omega
      rw [hs, Nat.add_sub_cancel]
      unfold cnt
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    · refine Nat.sub_eq_zero_of_le (Finset.card_le_card fun s hs => ?_)
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, by omega⟩
  · have hsq : 2 * lgn n ≤ lgn n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hL
    have e : lgn n * (3 * lgn n + 8) = 3 * lgn n ^ 2 + 8 * lgn n := by ring
    unfold cWin
    omega

/-- The number of unmatched columns. -/
theorem unm_length {n : ℕ} {C : ℕ → ℕ → ℕ} {S : KS} (hC : KWin n C) (h : KerOf n C S) : S.unm.length = C 0 n := by
  rw [kernel_cols hC (Nat.zero_le n) le_rfl, ← List.toFinset_card_of_nodup (h.sorted.imp ne_of_lt)]
  congr 1
  ext r
  rw [List.mem_toFinset, h.unm r, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, (kLam_le_iff hC h1 h2).2 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, (kLam_le_iff hC h1 h2).1 h3⟩

end RangeLIS.TreeAlg
