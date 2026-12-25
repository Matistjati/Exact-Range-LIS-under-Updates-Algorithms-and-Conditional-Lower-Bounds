import RangeLIS.BulkStoreBuild
import RangeLIS.BulkStorePhase

/-!
# Installing one TT node (`bulkNode`): exact stores and an `O(k log k)` count

For a node with elements `D` (position order, positions `< n`) and stored deaths `φ` true on
`1..n` (TT's node invariant `KerOK`, φ part):
* `bulkNode_dom`: the dominance store holds exactly the points `(p+1, φ(p+1))`, sorted catalogs,
  live set `rowsOf D`, no tombstone (what `node_phase_store` assumes);
* `bulkNode_cmap`: the column map is the inverse of the finite deaths, sorted by column, and each
  entry is `(c, λ(c))` of the true kernel;
* `bulkNode_unm`: the unmatched columns are exactly the node's columns with `λ = 0`, increasing;
* `bulkNode_cost`: `≤ 9kΛ + 9k + 4` SO-model steps, `Λ = ⌊log₂ k⌋ + 1`.
-/

namespace RangeLIS

namespace BS

/-! ### The unmatched-column scan -/

theorem unmScan_spec : ∀ (m : ℕ) (ks : List ℕ) (cm : List (ℕ × ℕ)), ks.length + cm.length = m →
    ks.Pairwise (· < ·) → cm.Pairwise (fun a b => a.1 ≤ b.1) →
    (unmScan ks cm).1 = ks.filter (fun r => decide (r ∉ cm.map Prod.fst)) ∧
      (unmScan ks cm).2 ≤ ks.length + cm.length + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ks cm hm hks hcm
    match ks, cm with
    | [], cm => simp [unmScan]
    | r :: ks, [] =>
      obtain ⟨h1, h2⟩ := ih ks.length (by simp at hm; omega) ks [] (by simp)
        (List.pairwise_cons.1 hks).2 List.Pairwise.nil
      simp only [unmScan, h1]
      refine ⟨by simp, by simp at h2 ⊢; omega⟩
    | r :: ks, c :: cm =>
      have hks' := List.pairwise_cons.1 hks
      have hcm' := List.pairwise_cons.1 hcm
      simp only [List.length_cons] at hm
      by_cases h1 : r < c.1
      · obtain ⟨a1, a2⟩ := ih (ks.length + (cm.length + 1)) (by omega) ks (c :: cm) (by simp)
          hks'.2 hcm
        simp only [unmScan, h1, ite_true, a1]
        refine ⟨?_, by simp at a2 ⊢; omega⟩
        rw [List.filter_cons_of_pos]
        simp only [decide_eq_true_eq, List.map_cons, List.mem_cons, not_or, List.mem_map]
        refine ⟨by omega, fun ⟨e, he, hr⟩ => ?_⟩
        have := hcm'.1 e he; omega
      · by_cases h2 : r = c.1
        · obtain ⟨a1, a2⟩ := ih (ks.length + cm.length) (by omega) ks cm rfl hks'.2 hcm'.2
          have e : unmScan (r :: ks) (c :: cm) = ((unmScan ks cm).1, (unmScan ks cm).2 + 1) := by
            rw [unmScan]; split_ifs; rfl
          rw [e, a1]
          refine ⟨?_, by simp only [List.length_cons]; omega⟩
          rw [List.filter_cons_of_neg (by simp [h2])]
          refine List.filter_congr fun q hq => ?_
          have : q ≠ c.1 := by have := hks'.1 q hq; omega
          simp [this]
        · obtain ⟨a1, a2⟩ := ih (ks.length + 1 + cm.length) (by omega) (r :: ks) cm (by simp)
            hks hcm'.2
          have e : unmScan (r :: ks) (c :: cm) =
              ((unmScan (r :: ks) cm).1, (unmScan (r :: ks) cm).2 + 1) := by
            rw [unmScan]; split_ifs; rfl
          rw [e, a1]
          refine ⟨?_, by simp only [List.length_cons] at a2 ⊢; omega⟩
          refine List.filter_congr fun q hq => ?_
          have : r ≤ q := by
            rcases List.mem_cons.1 hq with rfl | hq
            · exact le_rfl
            · exact (hks'.1 q hq).le
          have : q ≠ c.1 := by omega
          simp [this]

/-- `msort fstLe` sorts by the first coordinate (enough fuel). -/
theorem msort_fstLe_pairwise (fuel : ℕ) (L : List (ℕ × ℕ)) (hf : L.length ≤ fuel) :
    (msort fstLe fuel L).1.Pairwise (fun p q => p.1 ≤ q.1) := by
  suffices h : (msort fstLe fuel L).1.Pairwise (fun p q => fstLe p q = true) from
    h.imp (fun h' => by simpa [fstLe] using h')
  induction fuel generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs with h1
    · match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [fstLe, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · intro a b
        simp only [fstLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
      · exact ih _ (by simp; omega)
      · exact ih _ (by simp; omega)

/-! ### Kernel facts used by the column stores -/

/-- A finite death `c` of a present row `s` has `λ(c) = s`. -/
theorem lam_of_death (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) {p : Pt} (hp : p ∈ D) {c : ℕ}
    (hc : kPhi (posC τ D) n (p.1 + 1) = c) (hcn : c ≤ n) : kLam (posC τ D) c = p.1 + 1 := by
  have hC : KWin n (posC τ D) := posC_kwin τ hD n
  have hpn := hn p hp
  by_cases hτ : τ = 0
  · subst hτ
    have hz : ∀ a b, posC 0 D a b = 0 := fun a b => by simp [posC]
    have hphi : kPhi (posC 0 D) n (p.1 + 1) = p.1 + 1 :=
      SC.kPhi_eq_of (Or.inr ⟨le_rfl, by omega, by rw [hz, hz]⟩) (fun b h1 h2 _ => by omega)
    rw [hphi] at hc
    subst hc
    rcases kLam_spec' (posC 0 D) (p.1 + 1) with h | ⟨_, h⟩
    · exact h
    · rw [hz, hz] at h; omega
  · have hτ1 : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 hτ
    have hgt : p.1 + 1 < kPhi (posC τ D) n (p.1 + 1) := by
      refine (kPhi_lt_iff hC (by omega) le_rfl (by omega)).2 ?_
      rw [Nat.add_sub_cancel, SC.posC_self hτ1 hD hp, hC.diag _ (by omega)]
      omega
    exact (kernel_match hC (by omega) (by omega) hcn).1 hc

/-- A present column `c` is unmatched (`λ(c) = 0`) iff no present row dies at `c`. -/
theorem lam_zero_iff (τ n : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hn : ∀ p ∈ D, p.1 < n) {q : Pt} (hq : q ∈ D) :
    kLam (posC τ D) (q.1 + 1) = 0 ↔ ∀ p ∈ D, kPhi (posC τ D) n (p.1 + 1) ≠ q.1 + 1 := by
  have hqn := hn q hq
  rw [← scNode_colLam τ n hD hn (by omega) (by omega), scNode_correct τ n hD hn]
  have hany : (D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1)))).any
      (fun e => decide (e.1 = q.1 + 1)) = true :=
    List.any_eq_true.2 ⟨_, List.mem_map_of_mem hq, by simp⟩
  unfold colLam
  simp only [hany, ↓reduceIte]
  cases hf : (D.map (fun p => (p.1 + 1, kPhi (posC τ D) n (p.1 + 1)))).find?
      (fun e => decide (e.2 = q.1 + 1)) with
  | none =>
    rw [List.find?_eq_none] at hf
    simp only [Option.map_none, Option.getD_none, true_iff]
    intro p hp e
    exact absurd (by simpa using e) (hf _ (List.mem_map_of_mem hp))
  | some x =>
    have h1 := List.find?_some hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    simp only [decide_eq_true_eq] at h1
    simp only [Option.map_some, Option.getD_some]
    constructor
    · intro h; omega
    · intro h; exact absurd h1 (h p hp)

end BS

end RangeLIS
