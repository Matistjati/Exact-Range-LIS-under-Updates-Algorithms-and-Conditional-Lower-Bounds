import RangeLIS.LowerFinal.RDefs
import RangeLIS.LowerFinal.Run

/-!
# The ranked gadget family is again a gadget

`rankGadget`: from a gadget `G` of `fam`, a `Gadget C R M` whose data is `(rankFam fam).data`
and whose initial array is `(rankFam fam).init`. Ranks are strictly increasing on `famVals`,
which contains every value of every array `G.arr v` (`vals_all`), so no answer changes.
-/

namespace RangeLIS.Lower.Final

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer RangeLIS.Lower.Small

section

variable (fam : GFam) (R C : ℕ) (M : ℕ → ℕ → Bool) (G : Gadget C R M)
  (hdata : G.toGadgetData = fam.data R C M)
  (hinit : (fam.init R C M).map some = G.arr (fun _ => false))
include hdata hinit

theorem vals_all : ∀ v, ValsIn {x | x ∈ famVals fam R C M} (G.arr v) := by
  have hT := tval_mem_famVals fam R C M G hdata hinit
  have hP : ∀ k v, (∀ i, k ≤ i → v i = false) → ValsIn {x | x ∈ famVals fam R C M} (G.arr v) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have : v = fun _ => false := funext (fun i => hv i (Nat.zero_le i))
      subst this
      intro x hx
      rw [← hinit] at hx
      obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
      cases he
      exact List.mem_append_left _ hy
    | succ k ih =>
      intro v hv
      set w := Function.update v k false
      have hw : ∀ i, k ≤ i → w i = false := by
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with h | h
        · subst h; simp [w]
        · simp only [w]; rw [Function.update_of_ne (show i ≠ k by omega)]; exact hv i (by omega)
      have hvw := ih w hw
      by_cases hk : k < R
      · have hv' : v = Function.update w k (v k) := by
          simp [w]
        rw [hv', G.toggle w k (v k) hk]
        intro x hx
        rcases List.mem_or_eq_of_mem_set hx with hx | hx
        · exact hvw x hx
        · cases hx
          have := hT k hk (v k)
          rw [hdata]; exact this
      · have : G.arr v = G.arr w := G.ext v w (fun i hi => by
          simp only [w]; rw [Function.update_of_ne (show i ≠ k by omega)])
        rw [this]; exact hvw
  intro v
  set v' : ℕ → Bool := fun i => if i < R then v i else false
  have : G.arr v = G.arr v' := G.ext v v' (fun i hi => by simp [v', hi])
  rw [this]
  exact hP R v' (fun i hi => by simp [v']; omega)

/-- **The ranked gadget.** -/
def rankGadget : Gadget C R M where
  toGadgetData := (rankFam fam).data R C M
  formula := fun v j hj => by
    change rangeLis (((fam.data R C M).arr v).map (Option.map (rk (famVals fam R C M))))
      ((fam.data R C M).ql j) ((fam.data R C M).qr j) = (fam.data R C M).K j + maxPlus R (M j) v
    rw [← hdata, rangeLis_map _ _ _ (rk_strictMonoOn _) (vals_all fam R C M G hdata hinit v)]
    exact G.formula v j hj
  toggle := fun v i b hi => by
    change ((fam.data R C M).arr (Function.update v i b)).map (Option.map (rk (famVals fam R C M))) =
      (((fam.data R C M).arr v).map (Option.map (rk (famVals fam R C M)))).set
        ((fam.data R C M).tpos i) (some (rk (famVals fam R C M) ((fam.data R C M).tval i b)))
    rw [← hdata, G.toggle v i b hi, List.map_set]
    rfl
  tpos_lt := fun v i hi => by
    change (fam.data R C M).tpos i <
      (((fam.data R C M).arr v).map (Option.map (rk (famVals fam R C M)))).length
    rw [List.length_map, ← hdata]
    exact G.tpos_lt v i hi
  ext := fun v v' h => by
    change ((fam.data R C M).arr v).map _ = ((fam.data R C M).arr v').map _
    rw [← hdata, G.ext v v' h]

theorem rankGadget_data : (rankGadget fam R C M G hdata hinit).toGadgetData =
    (rankFam fam).data R C M := rfl

theorem rankGadget_init :
    ((rankFam fam).init R C M).map some = (rankGadget fam R C M G hdata hinit).arr (fun _ => false) := by
  change ((fam.init R C M).map (rk (famVals fam R C M))).map some =
    ((fam.data R C M).arr (fun _ => false)).map (Option.map (rk (famVals fam R C M)))
  rw [← hdata, ← hinit, List.map_map, List.map_map]
  rfl

end

/-- The ranked min gadget. -/
theorem rankMin_gadget (R C : ℕ) (M : ℕ → ℕ → Bool) (hR : 0 < R) :
    ∃ G : Gadget C R M, G.toGadgetData = (rankFam minFam).data R C M ∧
      ((rankFam minFam).init R C M).map some = G.arr (fun _ => false) := by
  obtain ⟨hd, hi⟩ := minFam_gadget R C M hR
  exact ⟨rankGadget minFam R C M _ hd hi, rfl, rankGadget_init minFam R C M _ hd hi⟩

end RangeLIS.Lower.Final
