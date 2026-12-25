import RangeLIS.StaticCapDefs
import RangeLIS.TTreeKernel

/-!
# Static capped node build: the coordinate lemmas (proof-only)

Added 2026-11-18 (agent "staticcap"). Definitions: `StaticCapDefs.lean`.

* `kPhi_eq_of`, `kPhi_congr`, `kwin_congr`: a death is determined by its least-witness
  characterisation; it and `KWin` only read the grid `b ≤ N`.
* `cpts D`: the compact points `(j, D[j].2)`; `pts_scArr`: they are SO's points of `scArr D`.
* `pcnt D a`: the number of elements at positions `< a`; for a position-sorted `D`,
  `lt_pcnt_iff`: `D[j].1 < a ↔ j < pcnt D a`.
* `posC_transport`: `posC τ D a b = posC τ (cpts D) (pcnt D a) (pcnt D b)` (every `a`, `b`).
* `kPhi_transport`: the death of the grid row of element `j` is the translated compact death.
* `kPhi_absent`: a grid row without an element dies at once.
-/

namespace RangeLIS

namespace SC

/-! ### Deaths by their characterisation -/

theorem kPhi_eq_of {C : ℕ → ℕ → ℕ} {N s T : ℕ}
    (hT : T = N + 1 ∨ (s ≤ T ∧ T ≤ N ∧ C (s - 1) T ≤ C s T))
    (hmin : ∀ b, s ≤ b → b < T → b ≤ N → ¬ C (s - 1) b ≤ C s b) : kPhi C N s = T := by
  apply le_antisymm (kPhi_le_of C hT)
  by_contra h
  push Not at h
  rcases kPhi_spec' C N s with h1 | ⟨h1, h2, h3⟩
  · rcases hT with hT | hT <;> omega
  · exact hmin _ h1 h (by omega) h3

theorem kPhi_congr_le {C C' : ℕ → ℕ → ℕ} {N : ℕ} (h : ∀ a b, b ≤ N → C a b = C' a b) (s : ℕ) :
    kPhi C N s = kPhi C' N s := by
  apply kPhi_eq_of
  · rcases kPhi_spec' C' N s with h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, by rw [h _ _ h2, h _ _ h2]; exact h3⟩
  · intro b hsb hb hbN hP
    rw [h _ _ hbN, h _ _ hbN] at hP
    have := kPhi_le_of C' (Or.inr ⟨hsb, hbN, hP⟩)
    omega

theorem kwin_congr_le {C C' : ℕ → ℕ → ℕ} {N : ℕ} (hC : KWin N C)
    (h : ∀ a b, b ≤ N → C' a b = C a b) : KWin N C' := by
  refine ⟨fun a ha => ?_, fun a b hab hb => ?_, fun a b hab hb => ?_,
    fun a a' b b' h1 h2 h3 h4 => ?_⟩
  · rw [h _ _ ha]; exact hC.diag a ha
  · rw [h _ _ hb.le, h _ _ hb]; exact hC.stepR a b hab hb
  · rw [h _ _ hb, h _ _ hb]; exact hC.stepL a b hab hb
  · rw [h _ _ h4, h _ _ (by omega), h _ _ (by omega), h _ _ h4]
    exact hC.monge a a' b b' h1 h2 h3 h4

/-! ### Compact points -/

/-- The compact points of a node: `(j, D[j].2)`. -/
def cpts (D : List Pt) : List Pt := D.zipIdx.map (fun x => (x.2, x.1.2))

theorem scArr_length (D : List Pt) : (scArr D).length = D.length := by simp [scArr]

theorem pts_scArr (D : List Pt) : pts (scArr D) 0 ((scArr D).length - 1) = cpts D := by
  rw [← sPts_eq]
  unfold sPts scArr cpts
  simp only [List.zipIdx_map]
  rw [List.filterMap_map]
  show List.filterMap (some ∘ (fun x : Pt × ℕ => (x.2, x.1.2))) D.zipIdx = _
  rw [List.filterMap_eq_map]

theorem cpts_length (D : List Pt) : (cpts D).length = D.length := by simp [cpts]

theorem cpts_map_fst (D : List Pt) : (cpts D).map Prod.fst = List.range' 0 D.length := by
  unfold cpts; rw [List.map_map]; exact List.zipIdx_map_snd 0 D

theorem cpts_pairwise (D : List Pt) : (cpts D).Pairwise (fun x y => x.1 < y.1) := by
  rw [← List.pairwise_map (R := (· < ·)), cpts_map_fst]
  exact List.pairwise_lt_range'

/-! ### Counting positions -/

/-- The number of elements at positions `< a`. -/
def pcnt (D : List Pt) (a : ℕ) : ℕ := (D.filter (fun p => decide (p.1 < a))).length

theorem pcnt_le (D : List Pt) (a : ℕ) : pcnt D a ≤ D.length := List.length_filter_le _ _

theorem lt_pcnt_iff {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (a : ℕ) :
    ∀ j (hj : j < D.length), D[j].1 < a ↔ j < pcnt D a := by
  induction D with
  | nil => intro j hj; simp at hj
  | cons p D ih =>
    rw [List.pairwise_cons] at hD
    have ih := ih hD.2
    have hz : ¬ p.1 < a → pcnt D a = 0 := by
      intro hp
      unfold pcnt
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      have := hD.1 q hq
      simp only [decide_eq_true_eq]; omega
    have hc : pcnt (p :: D) a = (if p.1 < a then 1 else 0) + pcnt D a := by
      unfold pcnt
      rw [List.filter_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
    intro j hj
    rcases j with _ | j
    · simp only [List.getElem_cons_zero]
      by_cases hp : p.1 < a
      · simp [hc, hp]
      · simp [hc, hp, hz hp]
    · simp only [List.getElem_cons_succ]
      have hj' : j < D.length := by simpa using hj
      rw [ih j hj']
      by_cases hp : p.1 < a
      · simp only [hc, hp, ↓reduceIte]
        constructor <;> (intro; omega)
      · have := hz hp
        simp only [hc, hp, ↓reduceIte, this]
        omega

theorem pcnt_eq_of {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {a k : ℕ}
    (hk : k ≤ D.length) (h : ∀ j (hj : j < D.length), D[j].1 < a ↔ j < k) : pcnt D a = k := by
  have h1 := pcnt_le D a
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have e1 := lt_pcnt_iff hD a (pcnt D a) (by omega)
    have e2 := h (pcnt D a) (by omega)
    exact lt_irrefl _ (e1.1 (e2.2 hl))
  · have e1 := lt_pcnt_iff hD a k (by omega)
    have e2 := h k (by omega)
    exact lt_irrefl _ (e2.1 (e1.2 hl))

theorem sorted_lt_iff {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {i j : ℕ}
    (hi : i < D.length) (hj : j < D.length) : D[i].1 < D[j].1 ↔ i < j := by
  have hp := List.pairwise_iff_getElem.1 hD
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge j i with h'' | h''
    · have := hp j i hj hi h''; omega
    · have : i = j := by omega
      subst this; omega
  · intro h; exact hp i j hi hj h

theorem pcnt_at {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {k : ℕ}
    (hk : k < D.length) : pcnt D D[k].1 = k := by
  refine pcnt_eq_of hD hk.le fun j hj => sorted_lt_iff hD hj hk

theorem pcnt_at_succ {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {k : ℕ}
    (hk : k < D.length) : pcnt D (D[k].1 + 1) = k + 1 := by
  refine pcnt_eq_of hD hk fun j hj => ?_
  rw [Nat.lt_succ_iff, Nat.lt_succ_iff, ← not_lt, ← not_lt, sorted_lt_iff hD hk hj]

theorem pcnt_mono (D : List Pt) {a b : ℕ} (h : a ≤ b) : pcnt D a ≤ pcnt D b := by
  unfold pcnt
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; omega

/-! ### Transport of the position matrix -/

theorem posC_transport (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) (a b : ℕ) :
    posC τ D a b = posC τ (cpts D) (pcnt D a) (pcnt D b) := by
  unfold posC cpts
  congr 2
  conv_lhs => rw [← List.zipIdx_map_fst 0 D]
  rw [List.filter_map, List.map_map, List.filter_map, List.map_map]
  have hf : (D.zipIdx.filter (inPos a b ∘ Prod.fst)) =
      D.zipIdx.filter (inPos (pcnt D a) (pcnt D b) ∘ fun x => (x.2, x.1.2)) := by
    apply List.filter_congr
    rintro ⟨p, j⟩ hx
    obtain ⟨hj, hp⟩ := List.mem_zipIdx' hx
    have e1 := lt_pcnt_iff hD a j hj
    have e2 := lt_pcnt_iff hD b j hj
    have : (a ≤ D[j].1 ∧ D[j].1 < b) ↔ (pcnt D a ≤ j ∧ j < pcnt D b) := by
      rw [← not_lt, e1, e2, not_lt]
    simp only [Function.comp, inPos]
    rw [hp]
    exact decide_eq_decide.2 this
  rw [hf]
  rfl

/-! ### Deaths under the transport -/

/-- A row without an element dies at once. -/
theorem kPhi_absent (τ : ℕ) (D : List Pt) {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (habs : ∀ p ∈ D, p.1 + 1 ≠ i) : kPhi (posC τ D) n i = i := by
  apply kPhi_eq_of (Or.inr ⟨le_rfl, hin, ?_⟩) (fun b h1 h2 _ => absurd h2 (by omega))
  have : D.filter (inPos (i - 1) i) = [] := List.filter_eq_nil_iff.2 fun p hp => by
    have := habs p hp
    simp only [inPos, decide_eq_true_eq]; omega
  simp [posC, this, lis_nil]

/-- The grid row of element `j` dies at the translated compact death of compact row `j + 1`. -/
theorem kPhi_transport (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) {n : ℕ}
    (hn : ∀ p ∈ D, p.1 < n) {j : ℕ} (hj : j < D.length) :
    kPhi (posC τ D) n (D[j].1 + 1) =
      (if kPhi (posC τ (cpts D)) D.length (j + 1) ≤ D.length then
        (D.map (fun p => p.1 + 1)).getD (kPhi (posC τ (cpts D)) D.length (j + 1) - 1) 0
      else n + 1) := by
  set C' := posC τ (cpts D)
  have hP : ∀ b, posC τ D (D[j].1 + 1 - 1) b ≤ posC τ D (D[j].1 + 1) b ↔
      C' (j + 1 - 1) (pcnt D b) ≤ C' (j + 1) (pcnt D b) := by
    intro b
    rw [posC_transport τ hD, posC_transport τ hD (D[j].1 + 1), Nat.add_sub_cancel,
      Nat.add_sub_cancel, pcnt_at hD hj, pcnt_at_succ hD hj]
  have hlo : ∀ b, D[j].1 + 1 ≤ b → j + 1 ≤ pcnt D b := fun b hb =>
    (pcnt_at_succ hD hj).symm.le.trans (pcnt_mono D hb)
  have hcge := kPhi_ge C' (N := D.length) (s := j + 1) (by omega)
  have hspec := kPhi_spec' C' D.length (j + 1)
  have hleast : ∀ b, j + 1 ≤ b → b ≤ D.length → C' (j + 1 - 1) b ≤ C' (j + 1) b →
      kPhi C' D.length (j + 1) ≤ b := fun b h1 h2 h3 => kPhi_le_of C' (Or.inr ⟨h1, h2, h3⟩)
  generalize kPhi C' D.length (j + 1) = c at hcge hspec hleast ⊢
  split_ifs with hcm
  · have hc1 : c - 1 < D.length := by omega
    have hget : (D.map (fun p => p.1 + 1)).getD (c - 1) 0 = D[c - 1].1 + 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc1]; rfl
    rw [hget]
    have hPc : C' (j + 1 - 1) c ≤ C' (j + 1) c := by
      rcases hspec with h | ⟨_, _, h⟩
      · omega
      · exact h
    have hjc : D[j].1 ≤ D[c - 1].1 := by
      rcases Nat.lt_or_ge j (c - 1) with h | h
      · exact ((sorted_lt_iff hD hj hc1).2 h).le
      · have : c - 1 = j := by omega
        simp [this]
    apply kPhi_eq_of (Or.inr ⟨by omega, hn _ (List.getElem_mem _), ?_⟩)
    · intro b h1 h2 h3 hb
      have h4 := (hP b).1 hb
      have h5 := pcnt_mono D (show b ≤ D[c - 1].1 by omega)
      rw [pcnt_at hD hc1] at h5
      have := hleast _ (hlo b h1) (pcnt_le D b) h4
      omega
    · rw [hP, pcnt_at_succ hD hc1, Nat.sub_add_cancel (by omega)]
      exact hPc
  · apply kPhi_eq_of (Or.inl rfl)
    intro b h1 _ _ hb
    have h4 := (hP b).1 hb
    have := hleast _ (hlo b h1) (pcnt_le D b) h4
    have := pcnt_le D b
    omega

end SC

end RangeLIS
