import RangeLIS.BlockCapCostTree
import RangeLIS.BlockCapInv

/-!
# The static-block capped structure: worst-case steps of build, assignment and query

Definitions: `RangeLIS/BlockCapDefs.lean`; unit: `RangeLIS/CostModel.lean`. For every `B ≥ 1`, every
array of `n` cells and every sequence of assignments, with `lam = ⌊log₂ B⌋ + 1`:
* `blockCap_build_cost'`: at most `280 (n + 1) lam³` steps;
* `blockCap_assign_cost'`: at most `279 B lam³` steps;
* `blockCap_query_cost'`: at most `160 (n/B + lam) (τ + 1)(⌊log₂(τ+1)⌋ + 1) lam³` steps.

The query visits at most `⌊n/B⌋ + 1` blocks. A block strictly inside the range is one piece; the
two blocks at the ends give at most `3 ⌈log₂ B⌉` pieces more (`bcPieces_visit`).

The three theorems are at the end; helper lemmas live in the namespace `RangeLIS.BlockCapCost`.
-/

namespace RangeLIS.BlockCapCost

open Steps

/-! ### Logarithms -/

/-- `⌈log₂ B⌉` is `0` for `B = 1`, and at most `⌊log₂ B⌋ + 1` with `⌊log₂ B⌋ ≥ 1` otherwise. -/
theorem clog_cases {B : ℕ} (hB : 1 ≤ B) :
    Nat.clog 2 B = 0 ∧ Nat.log 2 B = 0 ∨
      Nat.clog 2 B ≤ Nat.log 2 B + 1 ∧ 1 ≤ Nat.log 2 B := by
  rcases Nat.eq_or_lt_of_le hB with rfl | h
  · left; simp
  · right
    refine ⟨?_, Nat.log_pos Nat.one_lt_two h⟩
    exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two B).le

/-- A tree of a block, with the depth filled in. -/
theorem blockTree_cost {B : ℕ} (hB : 1 ≤ B) (A : Array (Option ℤ)) (lo : ℕ) {len : ℕ}
    (h1 : 1 ≤ len) (h2 : len ≤ B) :
    (mkTree A lo len).cost ≤ 276 * len * (Nat.log 2 B + 1) ^ 3 := by
  refine (mkTree_cost A (Nat.clog 2 B) lo len h1 h2
    (h2.trans (Nat.le_pow_clog Nat.one_lt_two B))).trans ?_
  have h : 2 * (Nat.clog 2 B + 1) ≤ 3 * (Nat.log 2 B + 1) := by
    rcases clog_cases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  calc 184 * len * (Nat.log 2 B + 1) ^ 2 * (Nat.clog 2 B + 1)
      = 92 * len * (Nat.log 2 B + 1) ^ 2 * (2 * (Nat.clog 2 B + 1)) := by ring
    _ ≤ 92 * len * (Nat.log 2 B + 1) ^ 2 * (3 * (Nat.log 2 B + 1)) := Nat.mul_le_mul_left _ h
    _ = 276 * len * (Nat.log 2 B + 1) ^ 3 := by ring

/-! ### Preprocessing -/

/-- A block that exists is not empty. -/
theorem block_start_lt {n B k : ℕ} (hB : 1 ≤ B) (hk : k < (n + B - 1) / B) : k * B < n := by
  have h := (Nat.le_div_iff_mul_le (by omega : 0 < B)).1 (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at h
  omega

theorem mkBlocks_cost {B : ℕ} (hB : 1 ≤ B) (A : Array (Option ℤ)) :
    ∀ cnt k, k + cnt ≤ (A.size + B - 1) / B →
      (mkBlocks A B k cnt).cost ≤ 277 * (A.size - k * B) * (Nat.log 2 B + 1) ^ 3 + 1 ∧
      (mkBlocks A B k cnt).val.length = cnt
  | 0, k, _ => by simp [mkBlocks]
  | cnt + 1, k, h => by
    obtain ⟨r1, r2⟩ := mkBlocks_cost hB A cnt (k + 1) (by omega)
    have hs : k * B < A.size := block_start_lt hB (by omega)
    have hT := blockTree_cost hB A (k * B) (len := blockLen A.size B k)
      (by unfold blockLen; omega) (min_le_left _ _)
    simp only [mkBlocks, cost_bind, val_bind, cost_tick, cost_pure, val_pure, List.length_cons, r2]
    refine ⟨?_, trivial⟩
    have hL : 1 ≤ (Nat.log 2 B + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    generalize (Nat.log 2 B + 1) ^ 3 = L at *
    have hlen : 1 ≤ blockLen A.size B k := by unfold blockLen; omega
    have e : A.size - k * B = blockLen A.size B k + (A.size - (k + 1) * B) := by
      unfold blockLen; rw [Nat.succ_mul]; omega
    have h1 : 1 ≤ blockLen A.size B k * L := Nat.mul_pos hlen hL
    rw [e]
    have e2 : 277 * (blockLen A.size B k + (A.size - (k + 1) * B)) * L =
        276 * blockLen A.size B k * L + blockLen A.size B k * L +
          277 * (A.size - (k + 1) * B) * L := by ring
    rw [e2]
    omega

theorem bcBuild_cost {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) :
    (bcBuild B a₀).cost ≤ 280 * (a₀.length + 1) * (Nat.log 2 B + 1) ^ 3 := by
  obtain ⟨h1, h2⟩ := mkBlocks_cost hB a₀.toArray ((a₀.toArray.size + B - 1) / B) 0 (by omega)
  simp only [bcBuild, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, cost_pure, h2]
  rw [List.size_toArray] at h1 ⊢
  have hn : (a₀.length + B - 1) / B ≤ a₀.length := by
    rcases Nat.eq_zero_or_pos a₀.length with h | h
    · rw [h, Nat.div_eq_of_lt (by omega)]
    · by_contra hc
      have := block_start_lt hB (Nat.lt_of_not_le hc)
      have := Nat.le_mul_of_pos_right a₀.length hB
      omega
  have hL : 1 ≤ (Nat.log 2 B + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  generalize (Nat.log 2 B + 1) ^ 3 = L at *
  have h3 : a₀.length ≤ a₀.length * L := Nat.le_mul_of_pos_right _ hL
  have e : 280 * (a₀.length + 1) * L = 277 * (a₀.length - 0 * B) * L + 3 * (a₀.length * L) +
      280 * L := by rw [Nat.zero_mul, Nat.sub_zero]; ring
  rw [e]
  omega

/-! ### One assignment -/

theorem bcAssign_cost {B : ℕ} (hB : 1 ≤ B) {S : BlockCap} (hS : S.B = B) (x : ℕ) (v : Option ℤ) :
    (bcAssign S x v).cost ≤ 279 * B * (Nat.log 2 B + 1) ^ 3 := by
  have hL : 1 ≤ (Nat.log 2 B + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hBL : 1 ≤ B * (Nat.log 2 B + 1) ^ 3 := Nat.mul_pos hB hL
  have e : 279 * B * (Nat.log 2 B + 1) ^ 3 = 276 * B * (Nat.log 2 B + 1) ^ 3 +
      3 * (B * (Nat.log 2 B + 1) ^ 3) := by ring
  simp only [bcAssign, cost_bind, cost_tick, cost_ite, cost_writeA, val_writeA, cost_pure, hS]
  split_ifs with hx
  · have hs : x / B * B ≤ x := Nat.div_mul_le_self x B
    have hT := blockTree_cost hB (S.arr.setIfInBounds x v) (x / B * B)
      (len := blockLen (S.arr.setIfInBounds x v).size B (x / B))
      (by rw [Array.size_setIfInBounds]; unfold blockLen; omega) (min_le_left _ _)
    have hle : 276 * blockLen (S.arr.setIfInBounds x v).size B (x / B) *
        (Nat.log 2 B + 1) ^ 3 ≤ 276 * B * (Nat.log 2 B + 1) ^ 3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _))
    omega
  · omega

/-! ### One query -/

/-- **The pieces of a query.** From block `l / B` on: one per block, and at most `3d` more, where
`d` bounds the depth of the trees. -/
theorem bcPieces_visit {B d : ℕ} (hB : 1 ≤ B) {S : BlockCap} (hS : S.B = B)
    (hT : ∀ (j : ℕ) (T : BlockTree), S.blocks[j]? = some T → TreeOK B d T) (l r : ℕ) :
    ∀ cnt acc, Visit B
      (2 * cnt + 1 + (if 0 < cnt then 4 * d else 0) + (if r / B < l / B + cnt then 2 * d else 0))
      (cnt + (if 0 < cnt then 2 * d else 0) + (if r / B < l / B + cnt then d else 0)) acc
      (bcPieces S l r (l / B) cnt acc)
  | 0, acc => by
    simp only [bcPieces, Visit, cost_bind, val_bind, cost_tick, cost_pure, val_pure]
    exact ⟨by omega, by omega, id⟩
  | cnt + 1, acc => by
    have key : ∀ T, S.blocks[l / B + cnt]? = some T → Visit B
        (1 + (if cnt = 0 then 4 * d else 0) + (if r / B = l / B + cnt then 2 * d else 0))
        (1 + (if cnt = 0 then 2 * d else 0) + (if r / B = l / B + cnt then d else 0)) acc
        (treePieces T ((l / B + cnt) * B) (blockLen S.arr.size B (l / B + cnt)) l r acc) := by
      intro T hj
      have hOK := hT _ T hj
      by_cases h0 : cnt = 0
      · exact (treePieces_general d T _ _ acc hOK).mono (by rw [ite_eq_left h0]; omega)
          (by rw [ite_eq_left h0]; omega)
      have hl : l ≤ (l / B + cnt) * B := by
        have h1 := Nat.lt_div_mul_add (a := l) (b := B) (by omega)
        have h2 : (l / B + 1) * B ≤ (l / B + cnt) * B := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2
        omega
      rcases lt_trichotomy (r / B) (l / B + cnt) with h | h | h
      · have : r < (l / B + cnt) * B := (Nat.div_lt_iff_lt_mul (by omega)).1 h
        exact (treePieces_out T (Or.inl this) acc).mono (by omega) (by omega)
      · exact (treePieces_left d T _ _ acc hOK hl).mono (by rw [ite_eq_left h]; omega)
          (by rw [ite_eq_left h]; omega)
      · have h1 : (l / B + cnt + 1) * B ≤ r := (Nat.le_div_iff_mul_le (by omega)).1 h
        have h2 : blockLen S.arr.size B (l / B + cnt) ≤ B := min_le_left _ _
        rw [Nat.succ_mul] at h1
        exact (treePieces_covered hOK hl (by omega) acc).mono (by omega) (by omega)
    simp only [bcPieces, Visit, cost_bind, val_bind, cost_tick, hS]
    rcases hj : S.blocks[l / B + cnt]? with _ | T
    · obtain ⟨a, b, c⟩ := bcPieces_visit hB hS hT l r cnt acc
      simp only [cost_bind, val_bind, cost_pure, val_pure]
      refine ⟨?_, ?_, c⟩ <;> split_ifs at a b ⊢ <;> omega
    · obtain ⟨a', b', c'⟩ := key T hj
      obtain ⟨a, b, c⟩ := bcPieces_visit hB hS hT l r cnt
        (treePieces T ((l / B + cnt) * B) (blockLen S.arr.size B (l / B + cnt)) l r acc).val
      simp only [cost_bind, val_bind]
      refine ⟨?_, ?_, fun h => c (c' h)⟩ <;> split_ifs at a b a' b' ⊢ <;> omega

/-- The last step: `x = n / B`, `lam = ⌊log₂ B⌋ + 1`, `d = ⌈log₂ B⌉`, `cnt` blocks, `W` the factor
of `τ`. -/
theorem query_arith {x lam d cnt W : ℕ} (hc : cnt ≤ x + 1)
    (h : d = 0 ∧ lam = 1 ∨ d ≤ lam ∧ 2 ≤ lam) :
    (cnt + 3 * d) * (pieceC lam + 3) * W + 4 * W ≤ 160 * (x + lam) * W * lam ^ 3 := by
  have key : (cnt + 3 * d) * (pieceC lam + 3) + 4 ≤ 160 * (x + lam) * lam ^ 3 := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hc _)) 4).trans ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨hd, hl⟩
    · simp only [pieceC]; omega
    · refine (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hd) _)) 4).trans ?_
      obtain ⟨k, rfl⟩ : ∃ k, lam = k + 2 := ⟨lam - 2, by omega⟩
      have e : 160 * (x + (k + 2)) * (k + 2) ^ 3 =
          (x + 1 + 3 * (k + 2)) * (pieceC (k + 2) + 3) + 4 +
            (x * (146 * k ^ 3 + 848 * k ^ 2 + 1610 * k + 925) +
              (118 * k ^ 4 + 846 * k ^ 3 + 2126 * k ^ 2 + 1885 * k + 71)) := by
        simp only [pieceC]; ring
      rw [e]
      exact Nat.le_add_right _ _
  calc (cnt + 3 * d) * (pieceC lam + 3) * W + 4 * W
      = ((cnt + 3 * d) * (pieceC lam + 3) + 4) * W := by ring
    _ ≤ 160 * (x + lam) * lam ^ 3 * W := Nat.mul_le_mul_right _ key
    _ = 160 * (x + lam) * W * lam ^ 3 := by ring

/-- A query on any state whose trees are `TreeOK` and that has at most `x + 1` blocks. -/
theorem bcQuery_cost {B x : ℕ} (hB : 1 ≤ B) {S : BlockCap} (hS : S.B = B)
    (hx : S.blocks.size ≤ x + 1)
    (hT : ∀ (j : ℕ) (T : BlockTree), S.blocks[j]? = some T → TreeOK B (Nat.clog 2 B) T)
    (τ l r : ℕ) :
    (bcQuery τ S l r).cost ≤ 160 * (x + (Nat.log 2 B + 1)) *
      ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) * (Nat.log 2 B + 1) ^ 3 := by
  have hW : τ + 1 ≤ (τ + 1) * (Nat.log 2 (τ + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hcnt : min (r / B + 1) S.blocks.size - l / B ≤ x + 1 :=
    (Nat.sub_le _ _).trans ((min_le_right _ _).trans hx)
  refine le_trans ?_ (query_arith (d := Nat.clog 2 B) hcnt
    (by rcases clog_cases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> omega))
  simp only [bcQuery, cost_bind, cost_tick, cost_ite, cost_pure, cost_lenL, hS]
  split_ifs with hlr
  · omega
  obtain ⟨v1, v2, v3⟩ := bcPieces_visit hB hS hT l r (min (r / B + 1) S.blocks.size - l / B) []
  generalize min (r / B + 1) S.blocks.size - l / B = cnt at *
  obtain ⟨f1, f2⟩ := foldPieces_cost (τ := τ) (bcPieces S l r (l / B) cnt []).val []
    (v3 fun nd hnd => absurd hnd List.not_mem_nil) (Nat.zero_le _)
  generalize (bcPieces S l r (l / B) cnt []).val = ps at *
  generalize (bcPieces S l r (l / B) cnt []).cost = cP at *
  generalize (foldPieces τ ps []).cost = cF at *
  generalize (foldPieces τ ps []).val.length = lt at *
  generalize (τ + 1) * (Nat.log 2 (τ + 1) + 1) = W at *
  generalize pieceC (Nat.log 2 B + 1) = C at *
  generalize Nat.clog 2 B = d at *
  have hp : ps.length ≤ cnt + 3 * d := by
    rw [List.length_nil] at v2
    split_ifs at v2 <;> omega
  have hv : cP ≤ 2 * (cnt + 3 * d) + 1 := by split_ifs at v1 <;> omega
  have f3 := f1.trans (Nat.succ_le_succ (Nat.mul_le_mul_right (C * W + 1) hp))
  generalize cnt + 3 * d = P at *
  have h3 : P ≤ P * W := Nat.le_mul_of_pos_right _ (by omega)
  have e : P * (C + 3) * W = P * (C * W) + 3 * (P * W) := by ring
  have e2 : P * (C * W + 1) = P * (C * W) + P := by ring
  rw [e]
  omega

end RangeLIS.BlockCapCost

/-! ### The three bounds -/

namespace RangeLIS

/-- **Preprocessing**, worst case. -/
theorem blockCap_build_cost' {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) :
    (bcBuild B a₀).cost ≤ 280 * (a₀.length + 1) * (Nat.log 2 B + 1) ^ 3 :=
  BlockCapCost.bcBuild_cost hB a₀

/-- **One assignment**, worst case, in every reachable state. -/
theorem blockCap_assign_cost' {B : ℕ} (hB : 1 ≤ B) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (x : ℕ) (v : Option ℤ) :
    (bcAssign (blockCap B a₀ ops) x v).cost ≤ 279 * B * (Nat.log 2 B + 1) ^ 3 :=
  BlockCapCost.bcAssign_cost hB (blockCap_inv hB a₀ ops).len_eq x v

/-- **One query**, worst case, in every reachable state, for all `l` and `r`. -/
theorem blockCap_query_cost' {B : ℕ} (hB : 1 ≤ B) (τ : ℕ) (a₀ : Arr)
    (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (bcQuery τ (blockCap B a₀ ops) l r).cost ≤
      160 * (a₀.length / B + Nat.log 2 B + 1) * ((τ + 1) * (Nat.log 2 (τ + 1) + 1)) *
        (Nat.log 2 B + 1) ^ 3 := by
  obtain ⟨h1, -, h3, h4⟩ := blockCap_inv hB a₀ ops
  rw [length_opsApply] at h3 h4
  rw [Nat.add_assoc (a₀.length / B)]
  refine BlockCapCost.bcQuery_cost hB h1 ?_ (fun j T hj => ?_) τ l r
  · rw [h3, ← Nat.add_div_right _ (by omega : 0 < B)]
    exact Nat.div_le_div_right (by omega)
  · rw [h4 j (Array.getElem?_eq_some_iff.1 hj).1, Option.some.injEq] at hj
    rw [← hj]
    have hle : blockLen a₀.length B j ≤ B := min_le_left _ _
    exact BlockCapCost.mkTree_ok _ _ _ _ hle (hle.trans (Nat.le_pow_clog Nat.one_lt_two B))

end RangeLIS
