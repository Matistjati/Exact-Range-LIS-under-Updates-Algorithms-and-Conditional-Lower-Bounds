import RangeLIS.TTreeEnd
import RangeLIS.TTreeRebuild
import RangeLIS.KTreeR5Online

/-!
# Theorem TT, R7: additions answering AGENT_REVIEW17 (D1 remark, D3, S1)

Added 2026-11-11 after AGENT_REVIEW17, NEEDS REVIEW (delta). No new statement-level definition.

* `tt_node_posC` (D1, the kernel grid): the model's node matrix on R4's grid `ksB` of
  (position, −slot) keys, sampled at the position thresholds `pIdx a`, `pIdx b`, IS the position
  matrix `posC` (layer 1, PROOF.md §1's `T_S(a−1, b−1]`) of the node's elements, for every slot
  interval and every `a ≤ b ≤ n`. So the stored data of a model node determine, by counting at
  `pIdx` thresholds (`cntC_kPhi`), exactly the position-level matrix the real structure stores.
  (The kernels themselves, `kPhi` over `ksB` against `kPhi` over positions, are not related
  index by index here.)
* `wb_depth_le`, `ledger_wb` (D3): the ledger's `h` tied to `wb_depth`. If `G · 2^(d+1) <
  3^(d+1)`, every 2/3 tree with at most `G` leaves has depth `≤ d`. The counters incremented by a
  leaf change are those of its path; the insertion path is incremented before rebalancing, when
  (W) may fail, so it is bounded through the tree *before* the assignment (which satisfies (W)
  after the previous rebalancing) plus the one level a leaf split adds: hypothesis `hS` asks each
  increment set to have at most `depth t + 2` nodes for some 2/3 tree `t` with at most `G`
  leaves. Then at most `28 (d + 2) T` insert phases are spent in rebuilds. That the structure's
  increment sets are such paths is by reading.
* `tt_ks21_le` (S1): R7's soundness, in the shape of `tk_le` (covers only runs in which no
  sampled position was assigned, finding MC5).
-/

namespace RangeLIS

open RangeLIS.Basket

/-! ### D1: the model's grid against positions -/

/-- **The model's node matrix is the position matrix of the node's elements** (`tt_node_posC`):
for every slot interval `lo .. hi` and `a ≤ b ≤ n`. -/
theorem tt_node_posC (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (A : Arr)
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks) {lo hi a b : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < ks.length) (hab : a ≤ b) (hb : b ≤ A.length) :
    gridC τ (pts (ttArr ks A) lo hi) ksB (pIdx ksB a) (pIdx ksB b) =
      posC τ ((pts A 0 (A.length - 1)).filter (inWin (kAt ks lo) (kAt ks (hi + 1)))) a b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · rw [gridC_eq, winD_self, (posC_kwin τ ((pts_pairwise _ _ _).filter _) A.length).diag a hb]
    simp
  · obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
    rw [tt_node_kernel τ hks hksB hcov A hA hlo hhi (by omega), ← filter_inPos_pts A (by omega)]
    unfold winD posC
    rw [List.filter_filter, List.filter_filter]
    congr 3
    exact List.filter_congr fun q _ => Bool.and_comm _ _

/-! ### D3: the ledger's depth bound from `wb_depth` -/

/-- A 2/3 tree with at most `G` leaves has depth at most `d` when `G · 2^(d+1) < 3^(d+1)`. -/
theorem wb_depth_le {t : WTree} (ht : t.WB) {G d : ℕ} (hG : t.size ≤ G)
    (hd : G * 2 ^ (d + 1) < 3 ^ (d + 1)) : t.depth ≤ d := by
  by_contra hc
  obtain ⟨k, hk⟩ : ∃ k, t.depth = d + 1 + k := ⟨t.depth - (d + 1), by omega⟩
  have h1 := wb_depth t ht
  rw [hk] at h1
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h2 : 3 ^ (d + 1) * 2 ^ (d + 1 + k) ≤ 3 ^ (d + 1 + k) * 2 ^ (d + 1) := by
    rw [show 2 ^ (d + 1 + k) = 2 ^ (d + 1) * 2 ^ k from pow_add 2 (d + 1) k,
      show 3 ^ (d + 1 + k) = 3 ^ (d + 1) * 3 ^ k from pow_add 3 (d + 1) k]
    calc 3 ^ (d + 1) * (2 ^ (d + 1) * 2 ^ k) = 3 ^ (d + 1) * 2 ^ (d + 1) * 2 ^ k := by ring
      _ ≤ 3 ^ (d + 1) * 2 ^ (d + 1) * 3 ^ k := Nat.mul_le_mul_left _ h23
      _ = 3 ^ (d + 1) * 3 ^ k * 2 ^ (d + 1) := by ring
  have h3 : 3 ^ (d + 1 + k) * 2 ^ (d + 1) ≤ G * 2 ^ (d + 1 + k) * 2 ^ (d + 1) :=
    Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ hG))
  have h4 : G * 2 ^ (d + 1) * 2 ^ (d + 1 + k) < 3 ^ (d + 1) * 2 ^ (d + 1 + k) :=
    Nat.mul_lt_mul_of_pos_right hd (by positivity)
  nlinarith

/-- **The rebuild count with the depth from `wb_depth`** (`ledger_wb`): from all-zero counters,
if every increment set (a leaf change's path, incremented before rebalancing) has at most
`depth t + 2` nodes for a 2/3 tree `t` with at most `G` leaves (the tree before the assignment;
`+ 1` for the path's nodes, `+ 1` for a leaf split), `G · 2^(d+1) < 3^(d+1)`, and there are at most
`2T` leaf changes, then the rebuilds spend at most `28 (d + 2) T` insert phases. -/
theorem ledger_wb {ι : Type*} [DecidableEq ι] [Fintype ι] (es : List (LEvent ι))
    (hv : LValid (fun _ => 0) es) (G d T : ℕ) (hd : G * 2 ^ (d + 1) < 3 ^ (d + 1))
    (hS : ∀ S, LEvent.inc S ∈ es → ∃ t : WTree, t.WB ∧ t.size ≤ G ∧ S.card ≤ t.depth + 2)
    (hT : incCount es ≤ 2 * T) : rebuiltSize es ≤ 28 * (d + 2) * T := by
  have := (ledger_per_assignment es hv (d + 1) T 1 (fun S hSm => by
    obtain ⟨t, ht, hG, hc⟩ := hS S hSm
    have := wb_depth_le ht hG hd
    omega) hT).1
  simpa [add_assoc] using this

/-! ### S1: R7's soundness -/

/-- **R7, soundness** (`tt_ks21_le`, shape of `tk_le`): whatever the sample, the cap and the
spacing, the answer never exceeds the range LIS (pivots whose instance runs avoid the pivot). -/
theorem tt_ks21_le (τ w : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply a₀ (ops.take j)) 0 (a₀.length - 1), key p ∈ ks)
    (base : ℕ → Arr) (opz : ℕ → List (ℕ × Option ℤ)) (l r : ℕ) (S : Finset ℕ)
    (hlr : l ≤ r) (hr : r < a₀.length)
    (hcur : ∀ z ∈ S, opsApply (base z) (opz z) = opsApply a₀ ops)
    (havoid : ∀ z ∈ S, ∀ po ∈ opz z, po.1 ≠ z) :
    combine (ttQuery (ttState τ ks ksB a₀ ops) ksB l r) S (opsApply a₀ ops) l r
      (fun z => maxRes (revNeg (maskL (base z) z (pv (base z) z))) w
          (opsL (base z).length z (pv (base z) z) (opz z)) ((base z).length - 1 - l) + 1 +
        maxRes (maskR (base z) z (pv (base z) z)) w ((opz z).map (maskOpR z (pv (base z) z))) r) ≤
      rangeLis (opsApply a₀ ops) l r := by
  rw [tt_query_state τ hks hksB hcov a₀ ops hall l r hr]
  exact r1_pivots_le (opsApply a₀ ops) base opz w _ l r S (by rw [length_opsApply]; omega)
    (min_le_left _ _) hcur havoid

end RangeLIS
