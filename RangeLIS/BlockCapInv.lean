import RangeLIS.BlockCapDefs
import RangeLIS.InstanceRun

/-!
# The state invariant of the static-block capped structure

Definitions: `RangeLIS/BlockCapDefs.lean`; prose: `solution/RESULT.md` §2 (static blocks).
`BCInv B A S`: the structure `S` stores the array `A`, the block length `B`, and `⌈|A| / B⌉` trees,
tree `k` being the one that `mkTree` builds on the current cells of block `k`. It holds after
preprocessing (`bcBuild_inv`), every assignment keeps it (`bcAssign_inv`: a tree reads only the
cells of its own block, `mkTree_congr`), so it holds in every reachable state (`blockCap_inv`).
-/

namespace RangeLIS

open Steps

/-- What every reachable state satisfies, for the current array `A`. -/
structure BCInv (B : ℕ) (A : Arr) (S : BlockCap) : Prop where
  len_eq : S.B = B
  arr_eq : S.arr = A.toArray
  size_eq : S.blocks.size = (A.length + B - 1) / B
  tree_eq : ∀ k < S.blocks.size,
    S.blocks[k]? = some (mkTree S.arr (k * B) (blockLen A.length B k)).val

/-! ### A tree reads only its own cells -/

section Congr

variable {A A' : Array (Option ℤ)}

theorem cellPts_congr : ∀ (len lo : ℕ),
    (∀ i, lo ≤ i → i < lo + len → A.getD i none = A'.getD i none) →
    cellPts A lo len = cellPts A' lo len
  | 0, _, _ => rfl
  | len + 1, lo, h => by
    simp only [cellPts]
    rw [cellPts_congr len (lo + 1) (fun i h1 h2 => h i (by omega) (by omega)),
      h lo le_rfl (by omega)]

theorem mkNode_congr {len lo : ℕ}
    (h : ∀ i, lo ≤ i → i < lo + len → A.getD i none = A'.getD i none) :
    mkNode A lo len = mkNode A' lo len := by
  simp only [mkNode]
  rw [cellPts_congr len lo h]

/-- The tree over the cells `lo … lo + len − 1` (its value and its cost) is a function of these
cells. -/
theorem mkTree_congr : ∀ (len lo : ℕ),
    (∀ i, lo ≤ i → i < lo + len → A.getD i none = A'.getD i none) →
    mkTree A lo len = mkTree A' lo len := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo h
    conv_lhs => rw [mkTree]
    conv_rhs => rw [mkTree]
    rw [mkNode_congr h]
    by_cases h1 : len ≤ 1
    · simp only [ite_eq_left h1]
    · simp only [ite_eq_right h1]
      rw [ih (len / 2) (by omega) lo (fun i h2 h3 => h i h2 (by omega)),
        ih (len - len / 2) (by omega) (lo + len / 2) (fun i h2 h3 => h i (by omega) (by omega))]

end Congr

/-! ### Preprocessing -/

theorem mkBlocks_val (A : Array (Option ℤ)) (B : ℕ) : ∀ (cnt k : ℕ),
    (mkBlocks A B k cnt).val =
      (List.range' k cnt).map fun j => (mkTree A (j * B) (blockLen A.size B j)).val
  | 0, _ => rfl
  | cnt + 1, k => by
    simp only [mkBlocks, val_bind, val_pure, mkBlocks_val A B cnt (k + 1), List.range'_succ,
      List.map_cons]

theorem bcBuild_inv (B : ℕ) (a : Arr) : BCInv B a (bcBuild B a).val := by
  have hblocks : (bcBuild B a).val.blocks = ((List.range' 0 ((a.length + B - 1) / B)).map
      fun j => (mkTree a.toArray (j * B) (blockLen a.length B j)).val).toArray := by
    simp only [bcBuild, val_bind, val_pure, val_toArrayL, mkBlocks_val, List.size_toArray]
  refine ⟨rfl, rfl, by simp [hblocks], fun k hk => ?_⟩
  have hk' : k < (a.length + B - 1) / B := by simpa [hblocks] using hk
  have harr : (bcBuild B a).val.arr = a.toArray := rfl
  rw [hblocks, harr]
  simp [hk']

/-! ### One assignment -/

theorem bcAssign_inv {B : ℕ} {A : Arr} {S : BlockCap} (h : BCInv B A S) (x : ℕ)
    (v : Option ℤ) : BCInv B (A.set x v) (bcAssign S x v).val := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsz : S.arr.size = A.length := by rw [h2]; simp
  by_cases hx : x < S.arr.size
  · have hval : (bcAssign S x v).val = ⟨S.arr.setIfInBounds x v, B,
        S.blocks.setIfInBounds (x / B) (mkTree (S.arr.setIfInBounds x v) (x / B * B)
          (blockLen A.length B (x / B))).val⟩ := by
      simp only [bcAssign, val_bind, ite_eq_left hx, val_writeA, val_pure, h1,
        Array.size_setIfInBounds]
      rw [hsz]
    rw [hval]
    refine ⟨rfl, by simp [h2], by simp [h3], fun k hk => ?_⟩
    simp only [Array.size_setIfInBounds] at hk
    simp only [List.length_set]
    by_cases hkx : x / B = k
    · subst hkx
      rw [Array.getElem?_setIfInBounds_self_of_lt hk]
    · rw [Array.getElem?_setIfInBounds_ne hkx, h4 k hk]
      congr 2
      refine mkTree_congr _ _ fun i hi1 hi2 => ?_
      have hne : x ≠ i := by
        intro e
        subst e
        apply hkx
        have hle : blockLen A.length B k ≤ B := min_le_left _ _
        have hB : 0 < B := by omega
        rw [Nat.div_eq_iff hB]
        constructor
        · exact hi1
        · have : B - 1 + 1 = B := by omega
          omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne hne]
  · have hval : (bcAssign S x v).val = S := by
      simp only [bcAssign, val_bind, ite_eq_right hx, val_pure]
    have hset : A.set x v = A := List.set_eq_of_length_le (by omega)
    rw [hval, hset]
    exact ⟨h1, h2, h3, h4⟩

/-- **The invariant holds in every reachable state.** -/
theorem blockCap_inv {B : ℕ} (_hB : 1 ≤ B) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    BCInv B (opsApply a₀ ops) (blockCap B a₀ ops) := by
  suffices h : ∀ (ops : List (ℕ × Option ℤ)) (A : Arr) (S : BlockCap), BCInv B A S →
      BCInv B (ops.foldl (fun a po => a.set po.1 po.2) A)
        (ops.foldl (fun S po => (bcAssign S po.1 po.2).val) S) from
    h ops a₀ _ (bcBuild_inv B a₀)
  intro ops
  induction ops with
  | nil => intro A S h; exact h
  | cons op ops ih => intro A S h; exact ih _ _ (bcAssign_inv h op.1 op.2)

end RangeLIS
