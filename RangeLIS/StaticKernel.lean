import RangeLIS.StaticAnt
import RangeLIS.StaticAntA
import RangeLIS.TTreePos

/-!
# The kernel recursion on a key split

Blueprint: `BLUEPRINT_2.md` §K0–§K4. Proof package **D** (needs `ant_correct`, `ant_transp`
as statements, and the library's `posC_product`).

The *deficiency* of an element set `D` on the position window `a .. b−1` is
`dfc D a b = #D[a,b) − LIS(D[a,b))`. A node's views `(R, K)` are correct (`NodeInv`) when both
carry the labels of `D`, list the same points, and have the deficiency as dominance sums at the
shifted thresholds: `R^Σ(a+1, b+1) = dfc D a b`. (`transp` rather than a second sum identity:
sums at thresholds `≥ 1` do not see a partner `0` in the col view.)
A label is a position plus one.
-/

namespace RangeLIS

/-- Elements at positions `a .. b−1`. -/
def cntP (D : List Pt) (a b : ℕ) : ℕ := (D.filter (inPos a b)).length

/-- The deficiency `#D[a,b) − LIS(D[a,b))` (with `τ ≥ |D|` the cap in `posC` is void). -/
def dfc (τ : ℕ) (D : List Pt) (a b : ℕ) : ℕ := cntP D a b - posC τ D a b

/-- The labels of the elements. -/
def labs (D : List Pt) : List ℕ := D.map (fun p => p.1 + 1)

/-- The two views are the kernel of `D` (`D` in position order). -/
structure NodeInv (τ : ℕ) (D : List Pt) (RK : View × View) : Prop where
  rows : RK.1.map Prod.fst = labs D
  cols : RK.2.map Prod.fst = labs D
  rsum_eq : ∀ a b, rsum RK.1 (a + 1) (b + 1) = dfc τ D a b
  transp : Transp RK.1 RK.2

namespace SD

/-! ### Auxiliary facts (proof-only) -/

theorem labs_pairwise {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1)) :
    (labs D).Pairwise (· < ·) := by
  unfold labs; rw [List.pairwise_map]; exact hD.imp fun h => by omega

theorem nodup_of_pos {L : List Pt} (h : L.Pairwise (fun x y => x.1 < y.1)) : L.Nodup :=
  h.imp fun h e => by subst e; exact lt_irrefl _ h

theorem lis_le_length (l : List ℤ) : lis l ≤ l.length := by
  obtain ⟨s, hs, _, hl⟩ := exists_lis l
  rw [← hl]; exact hs.length_le

theorem lis_single (v : ℤ) : lis [v] = 1 :=
  le_antisymm (lis_le_length _) (le_lis (List.Sublist.refl _) (List.pairwise_singleton _ _))

theorem cntP_eq_zero_of_le (D : List Pt) {a b : ℕ} (h : b ≤ a) : cntP D a b = 0 := by
  unfold cntP
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro p _
  simp only [inPos, decide_eq_true_eq]
  omega

theorem cntP_eq_countP (D : List Pt) (a b : ℕ) : cntP D a b = D.countP (inPos a b) :=
  List.countP_eq_length_filter.symm

theorem cntP_split (D : List Pt) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    cntP D a b = cntP D a m + cntP D m b := by
  simp only [cntP_eq_countP]
  induction D with
  | nil => simp
  | cons p D ih =>
    simp only [List.countP_cons, ih, inPos]
    by_cases h1 : a ≤ p.1 <;> by_cases h2 : p.1 < m <;> by_cases h3 : p.1 < b <;>
      by_cases h4 : m ≤ p.1 <;> simp [h1, h2, h3, h4] <;> omega

theorem cntP_perm {D D' : List Pt} (h : D.Perm D') (a b : ℕ) : cntP D a b = cntP D' a b :=
  (h.filter _).length_eq

theorem cntP_append (c u : List Pt) (a b : ℕ) : cntP (c ++ u) a b = cntP c a b + cntP u a b := by
  simp [cntP, List.filter_append]

theorem nodup_append_of_ne {c u : List Pt} (hc : c.Nodup) (hu : u.Nodup)
    (hne : ∀ p ∈ c, ∀ q ∈ u, p ≠ q) : (c ++ u).Nodup :=
  List.nodup_append.2 ⟨hc, hu, hne⟩

theorem perm_of_split {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u) :
    D.Perm (c ++ u) := by
  have hcu' : (c ++ u).Nodup := nodup_append_of_ne (nodup_of_pos hc) (nodup_of_pos hu)
    fun p hp q hq e => by subst e; exact lt_irrefl _ (hcu p hp p hq)
  exact (List.perm_ext_iff_of_nodup (nodup_of_pos hD) hcu').2 fun x => by
    rw [hmem, List.mem_append]

end SD

/-- K0. The col view of a node has the same sums (from `transp` and `sums_of_transp`). -/
theorem NodeInv.csum_eq {τ : ℕ} {D : List Pt} {RK : View × View} (h : NodeInv τ D RK)
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (a b : ℕ) :
    csum RK.2 (a + 1) (b + 1) = dfc τ D a b := by
  have hR : (RK.1.map Prod.fst).Pairwise (· < ·) := by rw [h.rows]; exact SD.labs_pairwise hD
  have hK : (RK.2.map Prod.fst).Pairwise (· < ·) := by rw [h.cols]; exact SD.labs_pairwise hD
  rw [← sums_of_transp hR hK h.transp, h.rsum_eq]

/-- K0. An LIS is at most the number of elements. -/
theorem posC_le_cntP (τ : ℕ) (D : List Pt) (a b : ℕ) : posC τ D a b ≤ cntP D a b := by
  unfold posC cntP
  exact (min_le_left _ _).trans ((SD.lis_le_length _).trans (by rw [List.length_map]))

/-- K0. An empty or reversed window has deficiency 0. -/
theorem dfc_diag (τ : ℕ) (D : List Pt) {a b : ℕ} (h : b ≤ a) : dfc τ D a b = 0 := by
  unfold dfc; rw [SD.cntP_eq_zero_of_le D h]; simp

/-- K0. One element: deficiency 0 everywhere. -/
theorem dfc_single (τ : ℕ) (hτ : 1 ≤ τ) (p : Pt) (a b : ℕ) : dfc τ [p] a b = 0 := by
  unfold dfc posC cntP
  cases hp : inPos a b p <;> simp [hp, SD.lis_single]; omega

/-- K1 (`dfc_product`). The deficiency form of `posC_product`: for a key split of `D` into `c`
(low keys) and `u`, and `a ≤ b`,
`dfc D a b = min_{a ≤ m ≤ b} (dfc c a m + #u[a,m)) + (dfc u m b + #c[m,b))`. -/
theorem dfc_product (τ : ℕ) {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u)
    (hτ : D.length ≤ τ) {a b : ℕ} (hab : a ≤ b) :
    (∀ m, a ≤ m → m ≤ b →
      dfc τ D a b ≤ (dfc τ c a m + cntP u a m) + (dfc τ u m b + cntP c m b)) ∧
    ∃ m, a ≤ m ∧ m ≤ b ∧
      dfc τ D a b = (dfc τ c a m + cntP u a m) + (dfc τ u m b + cntP c m b) := by
  have hp := SD.perm_of_split hc hu hD hcu hmem
  have hcnt : ∀ x y, cntP D x y = cntP c x y + cntP u x y := fun x y => by
    rw [SD.cntP_perm hp, SD.cntP_append]
  have hP := posC_product τ hc hu hD hcu hmem hab
  set S := (Finset.Icc a b).sup (fun m => posC τ c a m + posC τ u m b) with hS
  have hSle : S ≤ cntP D a b := by
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_Icc] at hm
    have h1 := posC_le_cntP τ c a m
    have h2 := posC_le_cntP τ u m b
    rw [hcnt, SD.cntP_split c hm.1 hm.2, SD.cntP_split u hm.1 hm.2]
    omega
  have hDle : cntP D a b ≤ τ := (List.length_filter_le _ _).trans hτ
  have hPD : posC τ D a b = S := by rw [hP]; exact min_eq_left (hSle.trans hDle)
  have key : ∀ m, a ≤ m → m ≤ b → (dfc τ c a m + cntP u a m) + (dfc τ u m b + cntP c m b) +
      (posC τ c a m + posC τ u m b) = cntP D a b := by
    intro m ham hmb
    unfold dfc
    have h1 := posC_le_cntP τ c a m
    have h2 := posC_le_cntP τ u m b
    rw [hcnt, SD.cntP_split c ham hmb, SD.cntP_split u ham hmb]
    omega
  refine ⟨fun m ham hmb => ?_, ?_⟩
  · have hle : posC τ c a m + posC τ u m b ≤ S :=
      Finset.le_sup (f := fun m => posC τ c a m + posC τ u m b) (Finset.mem_Icc.2 ⟨ham, hmb⟩)
    have := key m ham hmb
    show cntP D a b - posC τ D a b ≤ _
    rw [hPD]; omega
  · obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc a b) (Finset.nonempty_Icc.2 hab)
      (fun m => posC τ c a m + posC τ u m b)
    rw [Finset.mem_Icc] at hm
    refine ⟨m, hm.1, hm.2, ?_⟩
    have := key m hm.1 hm.2
    show cntP D a b - posC τ D a b = _
    rw [hPD, hS, hmeq]; omega

namespace SD

theorem rsum_mergeL (V W : View) (i k : ℕ) : rsum (mergeL V W) i k = rsum V i k + rsum W i k := by
  unfold rsum; exact length_filter_mergeL _ _ _

theorem csum_mergeL (V W : View) (i k : ℕ) : csum (mergeL V W) i k = csum V i k + csum W i k := by
  unfold csum; exact length_filter_mergeL _ _ _

theorem diagV_eq (R : View) : diagV R = (R.map Prod.fst).map (fun x => (x, some x)) := by
  simp [diagV, Function.comp_def]

theorem rsum_diagV (R : View) {D : List Pt} (h : R.map Prod.fst = labs D) (a m : ℕ) :
    rsum (diagV R) (a + 1) (m + 1) = cntP D a m := by
  unfold rsum cntP
  rw [diagV_eq, h, labs, List.map_map, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun p _ => ?_)
  simp only [Function.comp_apply, oLt, inPos]
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem csum_diagV (R : View) {D : List Pt} (h : R.map Prod.fst = labs D) (a m : ℕ) :
    csum (diagV R) (a + 1) (m + 1) = cntP D a m := by
  unfold csum cntP
  rw [diagV_eq, h, labs, List.map_map, List.filter_map, List.length_map]
  refine congrArg List.length (List.filter_congr fun p _ => ?_)
  simp only [Function.comp_apply, oGe, inPos]
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

end SD

/-- K2 (`expand_rows`, `expand_cols`). The low kernel completed by the identity on the high
labels, and the high kernel completed by the identity on the low labels. -/
theorem expand_views (τ : ℕ) {c u : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) {RKc RKu : View × View}
    (ic : NodeInv τ c RKc) (iu : NodeInv τ u RKu) (a m : ℕ) :
    rsum (mergeL RKc.1 (diagV RKu.1)) (a + 1) (m + 1) = dfc τ c a m + cntP u a m ∧
    csum (mergeL RKu.2 (diagV RKc.2)) (a + 1) (m + 1) = dfc τ u a m + cntP c a m := by
  constructor
  · rw [SD.rsum_mergeL, ic.rsum_eq, SD.rsum_diagV _ iu.rows]
  · rw [SD.csum_mergeL, iu.csum_eq hu, SD.csum_diagV _ ic.cols]

namespace SD

theorem rsum_mono (V : View) (i : ℕ) {j j' : ℕ} (h : j ≤ j') : rsum V i j ≤ rsum V i j' := by
  unfold rsum
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro e _ he
  cases hx : e.2 <;> simp_all [oLt]
  omega

theorem csum_anti (V : View) (k : ℕ) {j j' : ℕ} (h : j ≤ j') : csum V j' k ≤ csum V j k := by
  unfold csum
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro e _ he
  cases hx : e.2 <;> simp_all [oGe]
  omega

end SD

/-- K3 (`dfc_minplus`). The parent's deficiency is the UNRESTRICTED (min,+) product of the two
completed kernels (every middle index `j`, also `j = 0` and `j` beyond the grid). -/
theorem dfc_minplus (τ : ℕ) {c u D : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hD : D.Pairwise (fun x y => x.1 < y.1))
    (hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q) (hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u)
    (hτ : D.length ≤ τ) {RKc RKu : View × View}
    (ic : NodeInv τ c RKc) (iu : NodeInv τ u RKu) (a b : ℕ) :
    MinPlusAt (mergeL RKc.1 (diagV RKu.1)) (mergeL RKu.2 (diagV RKc.2)) (a + 1) (b + 1)
      (dfc τ D a b) := by
  set A := mergeL RKc.1 (diagV RKu.1)
  set B := mergeL RKu.2 (diagV RKc.2)
  have hα : ∀ m, rsum A (a + 1) (m + 1) = dfc τ c a m + cntP u a m :=
    fun m => (expand_views τ hc hu ic iu a m).1
  have hβ : ∀ m, csum B (m + 1) (b + 1) = dfc τ u m b + cntP c m b :=
    fun m => (expand_views τ hc hu ic iu m b).2
  rcases le_or_gt a b with hab | hba
  · obtain ⟨hle, m, ham, hmb, heq⟩ := dfc_product τ hc hu hD hcu hmem hτ hab
    refine ⟨fun j => ?_, m + 1, by rw [hα, hβ]; exact heq⟩
    rcases Nat.lt_or_ge j (a + 1) with hj | hj
    · have h1 := SD.csum_anti B (b + 1) (show j ≤ a + 1 by omega)
      have h2 := hle a le_rfl hab
      have h3 := hβ a
      rw [dfc_diag τ c (le_refl a), SD.cntP_eq_zero_of_le u (le_refl a)] at h2
      omega
    · rcases Nat.lt_or_ge (b + 1) j with hj' | hj'
      · have h1 := SD.rsum_mono A (a + 1) (show b + 1 ≤ j by omega)
        have h2 := hle b hab le_rfl
        rw [dfc_diag τ u (le_refl b), SD.cntP_eq_zero_of_le c (le_refl b)] at h2
        have h3 := hα b
        omega
      · obtain ⟨m', rfl⟩ : ∃ m', j = m' + 1 := ⟨j - 1, by omega⟩
        rw [hα, hβ]; exact hle m' (by omega) (by omega)
  · rw [dfc_diag τ D hba.le]
    refine ⟨fun j => Nat.zero_le _, a + 1, ?_⟩
    rw [hα a, hβ a, dfc_diag τ c (le_refl a), SD.cntP_eq_zero_of_le u (le_refl a),
      dfc_diag τ u hba.le, SD.cntP_eq_zero_of_le c hba.le]

theorem SD.eq_of_mem_label {α : Type} {V : List (ℕ × α)} (h : (V.map Prod.fst).Nodup) {x : ℕ}
    {o o' : α} (h1 : (x, o) ∈ V) (h2 : (x, o') ∈ V) : o = o' := by
  have := List.inj_on_of_nodup_map h h1 h2 rfl
  simpa using this

theorem SD.transp_symm {R K : View} (ht : Transp R K) : Transp K R := fun r c => (ht c r).symm

theorem SD.partners_mem {R K : View} (ht : Transp R K) {x : ℕ} (hx : x ∈ R.filterMap Prod.snd) :
    x ∈ K.map Prod.fst := by
  obtain ⟨e, he, hex⟩ := List.mem_filterMap.1 hx
  have : (e.1, some x) ∈ R := by rw [← hex]; exact he
  exact List.mem_map.2 ⟨_, (ht _ _).1 this, rfl⟩

theorem SD.partners_nodup {R K : View} (ht : Transp R K) (hR : (R.map Prod.fst).Nodup)
    (hK : (K.map Prod.fst).Nodup) : (R.filterMap Prod.snd).Nodup := by
  have hR' : R.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.1 hR
  refine List.pairwise_filterMap.2 (hR'.imp_of_mem fun {a b} ha hb hne => ?_)
  intro x hx y hy hxy
  subst hxy
  have h1 : (x, some a.1) ∈ K := (ht a.1 x).1 (by rw [← hx]; exact ha)
  have h2 : (x, some b.1) ∈ K := (ht b.1 x).1 (by rw [← hy]; exact hb)
  exact hne (Option.some.inj (SD.eq_of_mem_label hK h1 h2))

theorem SD.diagV_map_fst (R : View) : (diagV R).map Prod.fst = R.map Prod.fst := by
  simp [diagV]

theorem SD.diagV_filterMap (R : View) : (diagV R).filterMap Prod.snd = R.map Prod.fst := by
  induction R with
  | nil => rfl
  | cons e R ih => simp only [diagV, List.map_cons, List.filterMap_cons] at ih ⊢; rw [ih]

theorem SD.nodup_of_lt {L : List ℕ} (h : L.Pairwise (· < ·)) : L.Nodup := h.imp (ne_of_lt)

/-- The labels of a label-merge of two label-sorted lists with distinct labels increase. -/
theorem SD.mergeL_fst_lt {α : Type} (xs ys : List (ℕ × α))
    (hx : (xs.map Prod.fst).Pairwise (· ≤ ·)) (hy : (ys.map Prod.fst).Pairwise (· ≤ ·))
    (hn : (xs.map Prod.fst ++ ys.map Prod.fst).Nodup) :
    ((mergeL xs ys).map Prod.fst).Pairwise (· < ·) := by
  have hm : (mergeL xs ys).Pairwise (fun a b => decide (a.1 ≤ b.1) = true) := by
    unfold mergeL
    exact List.pairwise_merge (le := fun a b : ℕ × α => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs ys
      (by simpa [List.pairwise_map] using hx) (by simpa [List.pairwise_map] using hy)
  have hm' : ((mergeL xs ys).map Prod.fst).Pairwise (· ≤ ·) := by
    simpa [List.pairwise_map] using hm
  have hp : ((mergeL xs ys).map Prod.fst).Perm (xs.map Prod.fst ++ ys.map Prod.fst) := by
    rw [← List.map_append]; exact (List.merge_perm_append _).map _
  exact (hm'.and (hp.nodup_iff.2 hn)).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

/-- One completed factor of the product satisfies its half of `AntHyp`. -/
theorem SD.antHyp_half {d : ℕ} {R₁ K₁ W : View} {L₁ L₂ : List ℕ} (ht : Transp R₁ K₁)
    (hR : R₁.map Prod.fst = L₁) (hK : K₁.map Prod.fst = L₁) (hW : W.map Prod.fst = L₂)
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·)) (hdis : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y)
    (hd : ∀ x ∈ L₁ ++ L₂, x < 2 ^ d) :
    ((mergeL R₁ (diagV W)).map Prod.fst).Pairwise (· < ·) ∧
    ((mergeL R₁ (diagV W)).filterMap Prod.snd).Nodup ∧
    ∀ x ∈ (mergeL R₁ (diagV W)).filterMap Prod.snd, 0 ≤ x ∧ x < 0 + 2 ^ d := by
  have hpf : ((mergeL R₁ (diagV W)).filterMap Prod.snd).Perm
      (R₁.filterMap Prod.snd ++ L₂) := by
    rw [← hW, ← SD.diagV_filterMap, ← List.filterMap_append]
    exact (List.merge_perm_append _).filterMap _
  have hmem : ∀ x ∈ R₁.filterMap Prod.snd, x ∈ L₁ := fun x hx => hK ▸ SD.partners_mem ht hx
  refine ⟨SD.mergeL_fst_lt _ _ ?_ ?_ ?_, ?_, ?_⟩
  · rw [hR]; exact h1.imp le_of_lt
  · rw [SD.diagV_map_fst, hW]; exact h2.imp le_of_lt
  · rw [SD.diagV_map_fst, hR, hW]; exact List.nodup_append.2 ⟨SD.nodup_of_lt h1, SD.nodup_of_lt h2, hdis⟩
  · refine hpf.nodup_iff.2 (List.nodup_append.2 ⟨SD.partners_nodup ht (hR ▸ SD.nodup_of_lt h1)
      (hK ▸ SD.nodup_of_lt h1), SD.nodup_of_lt h2, fun x hx y hy => hdis x (hmem x hx) y hy⟩)
  · intro x hx
    rcases List.mem_append.1 (hpf.subset hx) with hx | hx
    · exact ⟨Nat.zero_le _, by have := hd x (List.mem_append_left _ (hmem x hx)); omega⟩
    · exact ⟨Nat.zero_le _, by have := hd x (List.mem_append_right _ hx); omega⟩

/-- K4h. The completed kernels satisfy the hypotheses of the product. -/
theorem kern_antHyp (τ d : ℕ) {c u : List Pt} (hc : c.Pairwise (fun x y => x.1 < y.1))
    (hu : u.Pairwise (fun x y => x.1 < y.1)) (hdis : ∀ p ∈ c, ∀ q ∈ u, p.1 ≠ q.1)
    (hd : ∀ p ∈ c ++ u, p.1 + 1 < 2 ^ d) {RKc RKu : View × View}
    (ic : NodeInv τ c RKc) (iu : NodeInv τ u RKu) :
    AntHyp d 0 (mergeL RKc.1 (diagV RKu.1)) (mergeL RKu.2 (diagV RKc.2)) := by
  have hl : ∀ {x : ℕ} {D : List Pt}, x ∈ labs D → ∃ p ∈ D, x = p.1 + 1 := fun hx => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hx; exact ⟨p, hp, e.symm⟩
  have hdis' : ∀ x ∈ labs c, ∀ y ∈ labs u, x ≠ y := fun x hx y hy e => by
    obtain ⟨p, hp, rfl⟩ := hl hx; obtain ⟨q, hq, hq'⟩ := hl hy
    exact hdis p hp q hq (by omega)
  have hd' : ∀ x ∈ labs c ++ labs u, x < 2 ^ d := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := hl hx; exact hd p (List.mem_append_left _ hp)
    · obtain ⟨p, hp, rfl⟩ := hl hx; exact hd p (List.mem_append_right _ hp)
  have hd'' : ∀ x ∈ labs u ++ labs c, x < 2 ^ d := fun x hx =>
    hd' x (List.perm_append_comm.subset hx)
  obtain ⟨a1, a2, a3⟩ := SD.antHyp_half ic.transp ic.rows ic.cols iu.rows
    (SD.labs_pairwise hc) (SD.labs_pairwise hu) hdis' hd'
  obtain ⟨b1, b2, b3⟩ := SD.antHyp_half (SD.transp_symm iu.transp) iu.cols iu.rows ic.cols
    (SD.labs_pairwise hu) (SD.labs_pairwise hc) (fun x hx y hy e => hdis' y hy x hx e.symm) hd''
  exact ⟨a1, b1, a2, b2, a3, b3⟩

namespace SD

/-- A node with at most one element: no points. -/
theorem nodeInv_small (τ : ℕ) {D : List Pt} (h1 : D.length ≤ 1) (hτ : D.length ≤ τ) :
    NodeInv τ D ((labs D).map (fun s => (s, none)), (labs D).map (fun s => (s, none))) := by
  have hz : ∀ i k, rsum ((labs D).map (fun s => (s, (none : Option ℕ)))) i k = 0 := by
    intro i k
    unfold rsum
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.1 he
    simp [oLt]
  refine ⟨by simp [List.map_map, Function.comp_def], by simp [List.map_map, Function.comp_def],
    fun a b => ?_, fun r c => ?_⟩
  · rw [hz]
    match D, h1, hτ with
    | [], _, _ => simp [dfc, cntP]
    | [p], _, hτ => exact (dfc_single τ (by simpa using hτ) p a b).symm
  · simp

/-- A permutation of a list of length at most one is the list itself. -/
theorem eq_of_perm_small {D S : List Pt} (hp : D.Perm S) (h : S.length ≤ 1) : D = S := by
  match S, h with
  | [], _ => exact hp.eq_nil
  | [p], _ => exact List.perm_singleton.1 hp

end SD

/-- **K4 (`kern_inv`).** `kern` on the labels of a key-sorted list `S` returns the kernel of
its elements `D` (the same elements in position order). -/
theorem kern_inv (fuel d τ : ℕ) (S D : List Pt) (hS : S.Pairwise (fun p q => key p < key q))
    (hD : D.Pairwise (fun x y => x.1 < y.1)) (hperm : D.Perm S)
    (hd : ∀ p ∈ D, p.1 + 1 < 2 ^ d) (hτ : D.length ≤ τ) (hf : S.length ≤ fuel) :
    NodeInv τ D (kern fuel d (S.map (fun p => p.1 + 1))).1 := by
  induction fuel generalizing S D with
  | zero =>
    have hDS := SD.eq_of_perm_small hperm (by omega)
    subst hDS
    rw [kern]
    exact SD.nodeInv_small τ (by omega) hτ
  | succ fuel ih =>
    by_cases hlen : S.length ≤ 1
    · have hDS := SD.eq_of_perm_small hperm hlen
      subst hDS
      rw [kern, List.length_map]; simp only [hlen, ↓reduceIte]
      exact SD.nodeInv_small τ hlen hτ
    · set n := S.length / 2 with hn
      set Sc := S.take n with hSc
      set Su := S.drop n with hSu
      have hnd : S.Nodup := hS.imp fun h e => by subst e; exact lt_irrefl _ h
      have hSapp : S = Sc ++ Su := (List.take_append_drop n S).symm
      set c := D.filter (fun p => decide (p ∈ Sc)) with hcdef
      set u := D.filter (fun p => decide (p ∈ Su)) with hudef
      have hc : c.Pairwise (fun x y => x.1 < y.1) := hD.sublist List.filter_sublist
      have hu : u.Pairwise (fun x y => x.1 < y.1) := hD.sublist List.filter_sublist
      have hmc : ∀ x, x ∈ c ↔ x ∈ Sc := fun x => by
        rw [hcdef, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hperm.mem_iff.2 (List.mem_of_mem_take h), h⟩⟩
      have hmu : ∀ x, x ∈ u ↔ x ∈ Su := fun x => by
        rw [hudef, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hperm.mem_iff.2 (List.mem_of_mem_drop h), h⟩⟩
      have hpc : c.Perm Sc := (List.perm_ext_iff_of_nodup (SD.nodup_of_pos hc)
        (hnd.sublist (List.take_sublist _ _))).2 hmc
      have hpu : u.Perm Su := (List.perm_ext_iff_of_nodup (SD.nodup_of_pos hu)
        (hnd.sublist (List.drop_sublist _ _))).2 hmu
      have hcu : ∀ p ∈ c, ∀ q ∈ u, key p < key q := by
        intro p hp q hq
        have hS' := hS
        rw [hSapp] at hS'
        exact (List.pairwise_append.1 hS').2.2 p ((hmc p).1 hp) q ((hmu q).1 hq)
      have hmem : ∀ x, x ∈ D ↔ x ∈ c ∨ x ∈ u := fun x => by
        rw [hmc, hmu, ← List.mem_append, ← hSapp, hperm.mem_iff]
      have hdis : ∀ p ∈ c, ∀ q ∈ u, p.1 ≠ q.1 := by
        intro p hp q hq
        have hne : p ≠ q := fun e => by subst e; exact lt_irrefl _ (hcu p hp p hq)
        have hnd' : (D.map Prod.fst).Nodup := (List.pairwise_map.2 hD).imp ne_of_lt
        exact fun e => hne (List.inj_on_of_nodup_map hnd' ((hmem p).2 (Or.inl hp))
          ((hmem q).2 (Or.inr hq)) e)
      have hfc : Sc.length ≤ fuel := by rw [hSc, List.length_take]; omega
      have hfu : Su.length ≤ fuel := by rw [hSu, List.length_drop]; omega
      have ic := ih Sc c (hS.sublist (List.take_sublist _ _)) hc hpc
        (fun p hp => hd p (List.mem_of_mem_filter hp)) ((List.length_filter_le _ _).trans hτ) hfc
      have iu := ih Su u (hS.sublist (List.drop_sublist _ _)) hu hpu
        (fun p hp => hd p (List.mem_of_mem_filter hp)) ((List.length_filter_le _ _).trans hτ) hfu
      have hA := kern_antHyp τ d hc hu hdis
        (fun p hp => hd p ((hmem p).2 (List.mem_append.1 hp))) ic iu
      obtain ⟨h1, h2, h3⟩ := ant_correct hA
      have ht := ant_transp hA
      have hk : (kern (fuel + 1) d (S.map (fun p => p.1 + 1))).1 =
          (ant d 0 (mergeL (kern fuel d (Sc.map (fun p => p.1 + 1))).1.1
            (diagV (kern fuel d (Su.map (fun p => p.1 + 1))).1.1))
            (mergeL (kern fuel d (Su.map (fun p => p.1 + 1))).1.2
            (diagV (kern fuel d (Sc.map (fun p => p.1 + 1))).1.2))).1 := by
        rw [kern, List.length_map]; simp only [hlen, ↓reduceIte]
        rw [hSc, hSu, List.map_take, List.map_drop]
      have hDcu := SD.perm_of_split hc hu hD hcu hmem
      have hlab : (labs c ++ labs u).Perm (labs D) := by
        unfold labs; rw [← List.map_append]; exact (hDcu.map _).symm
      rw [hk]
      refine ⟨?_, ?_, fun a b => ?_, ht⟩
      · rw [h1]
        refine SD.mergeL_map_fst _ _ _ ?_ ?_ (SD.labs_pairwise hD) ?_
        · rw [ic.rows]; exact (SD.labs_pairwise hc).imp le_of_lt
        · rw [SD.diagV_map_fst, iu.rows]; exact (SD.labs_pairwise hu).imp le_of_lt
        · rw [ic.rows, SD.diagV_map_fst, iu.rows]; exact hlab
      · rw [h2]
        refine SD.mergeL_map_fst _ _ _ ?_ ?_ (SD.labs_pairwise hD) ?_
        · rw [iu.cols]; exact (SD.labs_pairwise hu).imp le_of_lt
        · rw [SD.diagV_map_fst, ic.cols]; exact (SD.labs_pairwise hc).imp le_of_lt
        · rw [iu.cols, SD.diagV_map_fst, ic.cols]; exact List.perm_append_comm.trans hlab
      · exact minPlusAt_unique (h3 (a + 1) (b + 1)).1 (dfc_minplus τ hc hu hD hcu hmem hτ ic iu a b)

end RangeLIS
