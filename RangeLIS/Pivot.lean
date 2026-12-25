import RangeLIS.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Q4, Q5: pivot decomposition and the combiner (`RESULT.md` §4)

For a present pivot `z` with value `v`: `leftLis a v l z` is the LIS of positions `[l, z)`
with values `< v` (the suffix query from `l` on the left instance of `z`), and
`rightLis a v z r` the LIS of positions `(z, r]` with values `> v` (the prefix query
through `r` on the right instance).
-/

namespace RangeLIS

/-- `P_z(l)`: LIS of positions `i ∈ [l, z)` with `A[i] < v`. -/
def leftLis (a : Arr) (v : ℤ) (l z : ℕ) : ℕ := lis ((vals (seg a l z)).filter (· < v))

/-- `R_z(r)`: LIS of positions `j ∈ (z, r]` with `A[j] > v`. -/
def rightLis (a : Arr) (v : ℤ) (z r : ℕ) : ℕ := lis ((vals (seg a (z + 1) (r + 1))).filter (v < ·))

/-- **Q4a** Every pivot estimate is a lower bound. -/
theorem pivot_le (a : Arr) (l r z : ℕ) (v : ℤ) (hl : l ≤ z) (hr : z ≤ r) (hv : get a z = some v) :
    leftLis a v l z + 1 + rightLis a v z r ≤ rangeLis a l r := by
  obtain ⟨sp, hsp, hpp, hlp⟩ := exists_lis ((vals (seg a l z)).filter (· < v))
  obtain ⟨sr, hsr, hpr, hlr⟩ := exists_lis ((vals (seg a (z + 1) (r + 1))).filter (v < ·))
  unfold leftLis rightLis rangeLis
  rw [← hlp, ← hlr]
  have hsub : (sp ++ v :: sr).Sublist (vals (seg a l (r + 1))) := by
    rw [vals_seg_split a hl (by omega : z < r + 1) hv]
    exact (hsp.trans List.filter_sublist).append ((hsr.trans List.filter_sublist).cons_cons v)
  have h1 : ∀ x ∈ sp, x < v := fun x hx => by simpa using (List.mem_filter.1 (hsp.subset hx)).2
  have h2 : ∀ y ∈ sr, v < y := fun y hy => by simpa using (List.mem_filter.1 (hsr.subset hy)).2
  have hinc : (sp ++ v :: sr).Pairwise (· < ·) := by
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpp, ⟨h2, hpr⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1 x hx
    · exact (h1 x hx).trans (h2 y hy)
  have := le_lis hsub hinc
  simp only [List.length_append, List.length_cons] at this
  omega

/-- **Q4b** Equality iff `z` lies on some maximum chain of `A[l..r]`. -/
theorem pivot_eq_iff (a : Arr) (l r z : ℕ) (v : ℤ) (hl : l ≤ z) (hr : z ≤ r)
    (hv : get a z = some v) :
    leftLis a v l z + 1 + rightLis a v z r = rangeLis a l r ↔
      ∃ c, IsChain a l r c ∧ c.length = rangeLis a l r ∧ z ∈ c := by
  have hle := pivot_le a l r z v hl hr hv
  constructor
  · intro heq
    obtain ⟨sp, hsp, hpp, hlp⟩ := exists_lis ((vals (seg a l z)).filter (· < v))
    obtain ⟨sr, hsr, hpr, hlr⟩ := exists_lis ((vals (seg a (z + 1) (r + 1))).filter (v < ·))
    obtain ⟨cp, hcp, hmp, hfp⟩ := vals_to_positions (hsp.trans List.filter_sublist)
    obtain ⟨cr, hcr, hmr, hfr⟩ := vals_to_positions (hsr.trans List.filter_sublist)
    have h1 : ∀ i ∈ cp, ∀ x ∈ get a i, x < v := fun i hi x hx => by
      have hx' : x ∈ sp := hfp ▸ List.mem_filterMap.2 ⟨i, hi, hx⟩
      simpa using (List.mem_filter.1 (hsp.subset hx')).2
    have h2 : ∀ j ∈ cr, ∀ y ∈ get a j, v < y := fun j hj y hy => by
      have hy' : y ∈ sr := hfr ▸ List.mem_filterMap.2 ⟨j, hj, hy⟩
      simpa using (List.mem_filter.1 (hsr.subset hy')).2
    have hc : IsChain a l r (cp ++ z :: cr) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases List.mem_append.1 hi with hi | hi
        · have := hmp i hi; exact ⟨this.1, by omega, this.2.2⟩
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact ⟨hl, hr, by simp [hv]⟩
          · have := hmr i hi; exact ⟨by omega, by omega, this.2.2⟩
      · rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨hcp.and (pairwise_vals_iff.1 (hfp ▸ hpp)), ⟨fun j hj => ⟨?_, ?_⟩,
          hcr.and (pairwise_vals_iff.1 (hfr ▸ hpr))⟩, fun i hi j hj => ⟨?_, ?_⟩⟩
        · have := hmr j hj; omega
        · intro x hx y hy
          rw [hv, Option.mem_some_iff] at hx
          exact hx ▸ h2 j hj y hy
        · have := (hmp i hi).2.1
          rcases List.mem_cons.1 hj with rfl | hj
          · exact this
          · have := (hmr j hj).1; omega
        · intro x hx y hy
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [hv, Option.mem_some_iff] at hy
            exact hy ▸ h1 i hi x hx
          · exact (h1 i hi x hx).trans (h2 j hj y hy)
    refine ⟨cp ++ z :: cr, hc, le_antisymm hc.length_le ?_, by simp⟩
    have e1 := List.length_filterMap_le (get a) cp
    have e2 := List.length_filterMap_le (get a) cr
    rw [hfp] at e1
    rw [hfr] at e2
    unfold leftLis rightLis at heq
    simp only [List.length_append, List.length_cons]
    omega
  · rintro ⟨c, hc, hlen, hz⟩
    obtain ⟨c₁, c₂, rfl⟩ := List.append_of_mem hz
    have hpw := hc.2
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    obtain ⟨hp₁, ⟨hz₂, hp₂⟩, hx⟩ := hpw
    have hm := hc.1
    -- the part before `z`
    have hA : c₁.length ≤ leftLis a v l z := by
      obtain ⟨hs, hp, hlen'⟩ := chain_to_vals (a := a) (l' := l) (r' := z) hp₁ fun i hi =>
        ⟨(hm i (by simp [hi])).1, (hx i hi z (by simp)).1, (hm i (by simp [hi])).2.2⟩
      refine hlen' ▸ le_lis (sublist_filter_of hs fun x hxm => ?_) hp
      obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.1 hxm
      simpa using (hx i hi z (by simp)).2 x hxi v hv
    have hB : c₂.length ≤ rightLis a v z r := by
      obtain ⟨hs, hp, hlen'⟩ := chain_to_vals (a := a) (l' := z + 1) (r' := r + 1) hp₂ fun j hj =>
        ⟨(hz₂ j hj).1, by have := (hm j (by simp [hj])).2.1; omega, (hm j (by simp [hj])).2.2⟩
      refine hlen' ▸ le_lis (sublist_filter_of hs fun y hym => ?_) hp
      obtain ⟨j, hj, hyj⟩ := List.mem_filterMap.1 hym
      simpa using (hz₂ j hj).2 v hv y hyj
    simp only [List.length_append, List.length_cons] at hlen
    omega

/-- The combiner of `RESULT.md` §4: the capped answer, maxed with the pivot estimates
`est z` of the sampled present positions `z ∈ S ∩ [l, r]`. -/
def combine (capped : ℕ) (S : Finset ℕ) (a : Arr) (l r : ℕ) (est : ℕ → ℕ) : ℕ :=
  max capped ((S.filter (fun z => l ≤ z ∧ z ≤ r ∧ (get a z).isSome)).sup est)

/-- **Q5a** With exact one-sided answers, the combiner is exact whenever the range LIS is
at most `τ` or the sample meets some maximum chain. -/
theorem combine_exact (τ : ℕ) (a : Arr) (l r : ℕ) (S : Finset ℕ) (Pe Re : ℕ → ℕ)
    (hP : ∀ z ∈ S, ∀ v, l ≤ z → z ≤ r → get a z = some v → Pe z = leftLis a v l z)
    (hR : ∀ z ∈ S, ∀ v, l ≤ z → z ≤ r → get a z = some v → Re z = rightLis a v z r)
    (h : rangeLis a l r ≤ τ ∨
      ∃ c, IsChain a l r c ∧ c.length = rangeLis a l r ∧ ∃ z ∈ c, z ∈ S) :
    combine (min (rangeLis a l r) τ) S a l r (fun z => Pe z + 1 + Re z) = rangeLis a l r := by
  unfold combine
  apply le_antisymm
  · refine max_le (min_le_left _ _) (Finset.sup_le fun z hz => ?_)
    simp only [Finset.mem_filter] at hz
    obtain ⟨hzS, hlz, hzr, hpres⟩ := hz
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpres
    rw [hP z hzS v hlz hzr hv, hR z hzS v hlz hzr hv]
    exact pivot_le a l r z v hlz hzr hv
  · rcases h with hτ | ⟨c, hc, hlen, z, hzc, hzS⟩
    · exact le_max_of_le_left (le_min le_rfl hτ)
    · obtain ⟨hlz, hzr, hpres⟩ := hc.1 z hzc
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpres
      refine le_max_of_le_right ?_
      have hmem : z ∈ S.filter (fun z => l ≤ z ∧ z ≤ r ∧ (get a z).isSome) := by
        simp only [Finset.mem_filter]; exact ⟨hzS, hlz, hzr, hpres⟩
      refine le_trans ?_ (Finset.le_sup (f := fun z => Pe z + 1 + Re z) hmem)
      rw [hP z hzS v hlz hzr hv, hR z hzS v hlz hzr hv]
      exact ((pivot_eq_iff a l r z v hlz hzr hv).mpr ⟨c, hc, hlen, hzc⟩).ge

/-- **Q5b** With one-sided lower bounds (e.g. a failed copy reporting `0`) and a capped
answer that is a lower bound, the combiner never overestimates. -/
theorem combine_le (capped : ℕ) (a : Arr) (l r : ℕ) (S : Finset ℕ) (Pe Re : ℕ → ℕ)
    (hP : ∀ z ∈ S, ∀ v, l ≤ z → z ≤ r → get a z = some v → Pe z ≤ leftLis a v l z)
    (hR : ∀ z ∈ S, ∀ v, l ≤ z → z ≤ r → get a z = some v → Re z ≤ rightLis a v z r)
    (hc : capped ≤ rangeLis a l r) :
    combine capped S a l r (fun z => Pe z + 1 + Re z) ≤ rangeLis a l r := by
  unfold combine
  refine max_le hc (Finset.sup_le fun z hz => ?_)
  simp only [Finset.mem_filter] at hz
  obtain ⟨hzS, hlz, hzr, hpres⟩ := hz
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpres
  have h1 := hP z hzS v hlz hzr hv
  have h2 := hR z hzS v hlz hzr hv
  have h3 := pivot_le a l r z v hlz hzr hv
  omega

end RangeLIS
