import DynLIS.CostWave
import DynLIS.PTreeCost

/-!
# Costs of the counted probe and predicates (P19, C4 part 3)

PLAN.md §9. With every probe tree sorted of height `≤ H` and every tails tree of height
`≤ R`, a probe costs at most `probeBound cM H R` and a predicate evaluation at most
`predBound cM H R`; hence one wave costs `O(K · log |W| · (H (H + cM) + R))`.
-/

namespace DynLIS

open _root_.Ordnode

def probeBound (cM H R : ℕ) : ℕ := 2 * (H + 1) * (H + cM + 1) + R + cM + 2

def predBound (cM H R : ℕ) : ℕ := 2 * probeBound cM H R + R + 1

theorem probeC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (H R : ℕ) (hT : ∀ k t, 1 ≤ k → trees.getD k none = some t → t.Sorted ∧ t.height ≤ H)
    (hR : ∀ k, hgt (tt.getD k Ordnode.nil) ≤ R) (k : ℕ) (hk : 1 ≤ k) (l r v : ℤ) :
    (probeC cM s tt trees k l r v).2 ≤ probeBound cM H R := by
  unfold probeC probeBound
  split_ifs
  · have hg := rankC_cost (min r v) (tt.getD (k - 1) Ordnode.nil)
    have hRk := hR (k - 1)
    have hpos : 1 ≤ 2 * (H + 1) * (H + cM + 1) := by nlinarith
    simp only
    split
    · omega
    · rename_i t ht
      obtain ⟨hs, hh⟩ := hT k t hk ht
      have := PTree.queryC_cost (winZ (blk s k)) cM t hs l (min r v) v
      have h2 : 2 * (t.height + 1) * (t.height + cM + 1) ≤ 2 * (H + 1) * (H + cM + 1) := by
        gcongr
      omega
  · omega

theorem ghatC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (H R : ℕ) (hT : ∀ k t, 1 ≤ k → trees.getD k none = some t → t.Sorted ∧ t.height ≤ H)
    (hR : ∀ k, hgt (tt.getD k Ordnode.nil) ≤ R) (lo : ℤ) (del : Bool) (k : ℕ) (hk : 1 ≤ k)
    (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    (ghatC cM s tt trees lo del k α β v).2 ≤ R + 1 + probeBound cM H R := by
  have hg := rankC_cost v (tt.getD k Ordnode.nil)
  have hRk := hR k
  have hp := probeC_cost cM s tt trees H R hT hR k hk (max lo α) (rOf β v) v
  unfold ghatC
  cases del
  · simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [↓reduceIte]
    omega

theorem predLC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (H R : ℕ) (hT : ∀ k t, 1 ≤ k → trees.getD k none = some t → t.Sorted ∧ t.height ≤ H)
    (hR : ∀ k, hgt (tt.getD k Ordnode.nil) ≤ R) (lo : ℤ) (del : Bool) (k : ℕ) (hk : 1 ≤ k)
    (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    (predLC cM s tt trees lo del k α β v).2 ≤ predBound cM H R := by
  have h1 := probeC_cost cM s tt trees H R hT hR k hk lo (α - 1) v
  have h2 := ghatC_cost cM s tt trees H R hT hR lo del k hk α β v
  unfold predLC predBound
  simp only
  omega

theorem predRC_cost (cM : ℕ) (s : State) (tt : List (Ordnode ℤ)) (trees : List (Option PTree))
    (H R : ℕ) (hT : ∀ k t, 1 ≤ k → trees.getD k none = some t → t.Sorted ∧ t.height ≤ H)
    (hR : ∀ k, hgt (tt.getD k Ordnode.nil) ≤ R) (lo : ℤ) (del : Bool) (k : ℕ) (hk : 1 ≤ k)
    (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    (predRC cM s tt trees lo del k α β v).2 ≤ predBound cM H R := by
  have h2 := ghatC_cost cM s tt trees H R hT hR lo del k hk α β v
  unfold predRC predBound
  induction β using WithTop.recTopCoe with
  | top => simp only; omega
  | coe t =>
    have h1 := probeC_cost cM s tt trees H R hT hR k hk (max lo t) v v
    simp only
    omega

/-- **Cost of the wave of a phase** (`waveC`), from the shapes of the trees it reads. -/
theorem waveC_cost (cM : ℕ) (cs : CState) (r : Replayed) (H R : ℕ)
    (hT : ∀ k t, 1 ≤ k → cs.rs.ts.trees.getD k none = some t → t.Sorted ∧ t.height ≤ H)
    (hR : ∀ k, hgt (cs.rs.tt.getD k Ordnode.nil) ≤ R) :
    (waveC cM cs r).2 ≤ 2 * (hgt cs.wk + 1) +
      numBlocks r.s * (2 * ((hgt cs.wk + 1) * (predBound cM H R + 1)) + predBound cM H R + 1) + 2 := by
  unfold waveC
  rcases r.pair with _ | ⟨α, β⟩
  · simp only
    omega
  · simp only
    have hlo := minC_cost cs.wk
    have hvt := maxC_cost cs.wk
    have hl : (loC (r.s.arr.length : ℤ) cs.wk).2 ≤ hgt cs.wk + 1 := by
      unfold loC; dsimp only; split <;> simpa using hlo
    have hv : (vtopC (r.s.arr.length : ℤ) cs.wk).2 ≤ hgt cs.wk + 1 := by
      unfold vtopC; dsimp only; split <;> simpa using hvt
    have hw := waveFromC_cost cM r.s cs.rs.tt cs.rs.ts.trees cs.wk
      (loC (r.s.arr.length : ℤ) cs.wk).1 (vtopC (r.s.arr.length : ℤ) cs.wk).1 r.del
      (predBound cM H R)
      (fun k α β v hk => ⟨predLC_cost cM r.s cs.rs.tt cs.rs.ts.trees H R hT hR _ _ k hk α β v,
        predRC_cost cM r.s cs.rs.tt cs.rs.ts.trees H R hT hR _ _ k hk α β v⟩)
      (numBlocks r.s) (r.k₀ + 1) α β (by omega)
    omega

end DynLIS
