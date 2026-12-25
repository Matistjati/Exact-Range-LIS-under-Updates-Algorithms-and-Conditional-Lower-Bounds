import RangeLIS.KernelProductBridge
import Mathlib.Data.List.Sort

/-! Concrete sorted views for the prefix-maximum product. -/

namespace RangeLIS.KP

/-- Sort the labelled view by its outer coordinate. -/
def view (q : ℕ) (v : ℕ → ℕ) : View :=
  (raw q v).mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem view_perm (q : ℕ) (v : ℕ → ℕ) : (view q v).Perm (raw q v) :=
  List.mergeSort_perm _ _

theorem label_inj {q i j u v : ℕ} (hi : i < q) (hj : j < q)
    (h : label q u i = label q v j) : i = j := by
  have hm := congrArg (fun x => x % (q + 1)) h
  simpa [label, Nat.add_mod, Nat.mod_eq_of_lt (show i < q+1 by omega),
    Nat.mod_eq_of_lt (show j < q+1 by omega)] using hm

theorem raw_labels_nodup (q : ℕ) (v : ℕ → ℕ) :
    ((raw q v).map Prod.fst).Nodup := by
  simp only [raw, List.map_map, Function.comp_def]
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj h
  exact label_inj (List.mem_range.mp hi) (List.mem_range.mp hj) h

theorem view_labels (q : ℕ) (v : ℕ → ℕ) :
    ((view q v).map Prod.fst).Pairwise (· < ·) := by
  have hs : ((view q v).map Prod.fst).Pairwise (· ≤ ·) := by
    unfold view
    rw [List.pairwise_map]
    simpa using List.pairwise_mergeSort (le := fun a b : ℕ × Option ℕ => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simpa using Nat.le_trans (by simpa using hab) (by simpa using hbc))
      (fun a b => by simpa using Nat.le_total a.1 b.1) (raw q v)
  have hn : ((view q v).map Prod.fst).Nodup :=
    ((view_perm q v).map Prod.fst).nodup_iff.mpr (raw_labels_nodup q v)
  exact (hs.and hn).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem raw_mids (q : ℕ) (v : ℕ → ℕ) :
    (raw q v).filterMap Prod.snd = List.range q := by
  simp [raw, List.filterMap_map]

theorem view_mids_perm (q : ℕ) (v : ℕ → ℕ) :
    ((view q v).filterMap Prod.snd).Perm (List.range q) := by
  simpa [raw_mids] using (view_perm q v).filterMap Prod.snd

/-- All ant hypotheses follow from the concrete labels and sorting. -/
theorem view_antHyp (q d : ℕ) (L D : ℕ → ℕ) (hq : q ≤ 2 ^ d) :
    AntHyp d 0 (view q L) (view q D) := by
  refine ⟨view_labels q L, view_labels q D, ?_, ?_, ?_, ?_⟩
  · exact (view_mids_perm q L).nodup_iff.mpr List.nodup_range
  · exact (view_mids_perm q D).nodup_iff.mpr List.nodup_range
  · intro x hx
    have := List.mem_range.mp ((view_mids_perm q L).mem_iff.mp hx)
    simp only [Nat.zero_add]
    omega
  · intro x hx
    have := List.mem_range.mp ((view_mids_perm q D).mem_iff.mp hx)
    simp only [Nat.zero_add]
    omega

/-- A concrete product of sorted views, with no permutation or sorting assumptions. -/
def product (q d : ℕ) (L D : ℕ → ℕ) : (View × View) × ℕ :=
  ant d 0 (view q L) (view q D)

theorem entry_product (q d : ℕ) (L D : ℕ → ℕ) (a b : ℕ) (hq : q ≤ 2 ^ d) :
    entry q L D a b = (count q (fun i => decide (D i ≤ b)) : ℤ) -
      (rsum (product q d L D).1.1 ((a + 1) * (q + 1)) ((b + 1) * (q + 1)) : ℤ) :=
  entry_ant q d L D a b (view_perm q L) (view_perm q D) (view_antHyp q d L D hq)

/-- Only the ant is counted here; sorting and the query index have their own costs. -/
theorem product_steps (q d : ℕ) (L D : ℕ → ℕ) :
    (product q d L D).2 ≤ 24 * q * (d + 1) + 1 :=
  ant_steps q d L D (view_perm q L) (view_perm q D)

end RangeLIS.KP
