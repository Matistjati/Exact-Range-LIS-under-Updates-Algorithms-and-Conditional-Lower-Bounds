import RangeLIS.TreeAlgNode
import RangeLIS.TTreeRealRun

/-!
# The transposed kernel tree with stored points: the tree holds the right cells and kernels

Definitions: `TreeAlgDefs.lean`. `cellsT t` are the cells of a tree, in the order of its leaves. `KTOK τ n t` says that
every node stores the kernel of its cells and that its key separates its two parts.
* `mkT_ok`: a tree made from a list of cells holds this list and is `KTOK`;
* `node_spec`: one node on the way back of a phase, from `nodeStep_spec` and `tt_pos_nodePhase`;
* `phase_ok`: a phase keeps `KTOK` and edits the list of cells (`editL`).
-/

namespace RangeLIS.TreeAlg

open Steps

/-! ### Cells -/

/-- The cells of a tree, in the order of its leaves. -/
def cellsT : KT → List Pt
  | .leaf _ p => p.toList
  | .node _ _ _ _ l r => cellsT l ++ cellsT r

/-- Every node stores the kernel of its cells, and its key separates its two parts. -/
def KTOK (τ n : ℕ) : KT → Prop
  | .leaf S p => KerOf n (posC τ (posSort p.toList)) S
  | .node S _ _ q l r => KerOf n (posC τ (posSort (cellsT l ++ cellsT r))) S ∧
      (∀ p ∈ cellsT l, key p < q) ∧ (∀ p ∈ cellsT r, q ≤ key p) ∧ KTOK τ n l ∧ KTOK τ n r

/-- Cells by strictly increasing key, at distinct positions below `n`. -/
structure Cells (n : ℕ) (L : List Pt) : Prop where
  inc : L.Pairwise (fun p q => key p < key q)
  pos : (L.map Prod.fst).Nodup
  lt : ∀ p ∈ L, p.1 < n

theorem Cells.sub {n : ℕ} {L L' : List Pt} (h : Cells n L) (s : L'.Sublist L) : Cells n L' :=
  ⟨h.inc.sublist s, h.pos.sublist (s.map _), fun p hp => h.lt p (s.subset hp)⟩

/-- There are at most `n` cells. -/
theorem Cells.length_le {n : ℕ} {L : List Pt} (h : Cells n L) : L.length ≤ n := by
  have h1 : (L.map Prod.fst).Subperm (List.range n) := h.pos.subperm fun i hi => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    exact List.mem_range.2 (h.lt p hp)
  simpa using h1.length_le

theorem KTOK.ker {τ n : ℕ} : ∀ {t : KT}, KTOK τ n t → KerOf n (posC τ (posSort (cellsT t))) t.ker
  | .leaf _ _, h => h
  | .node _ _ _ _ _ _, h => h.1

theorem posC_le (τ : ℕ) (D : List Pt) (a b : ℕ) : posC τ D a b ≤ τ := min_le_right _ _

theorem kwin_le {n : ℕ} {C : ℕ → ℕ → ℕ} (h : KWin n C) (a : ℕ) : ∀ b, a ≤ b → b ≤ n → C a b ≤ b - a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro hb; simp [h.diag a hb]
  | succ b hab ih =>
    intro hb
    have := (h.stepR a b hab (by omega)).2
    have := ih (by omega)
    omega

/-- The windows are at most `min τ n`. -/
theorem posC_le_min (τ : ℕ) {n : ℕ} {D : List Pt} (hD : (D.map Prod.fst).Nodup) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    posC τ (posSort D) a b ≤ min τ n := by
  have := kwin_le (posC_kwin τ (posSort_strict hD) n) a b hab hb
  exact le_min (posC_le _ _ _ _) (by omega)

/-- The kernel of no cells. -/
theorem kerOf_nil (τ n : ℕ) : KerOf n (posC τ (posSort [])) ⟨.nil, []⟩ := by
  have h0 : ∀ a b, posC τ (posSort []) a b = 0 := fun a b => by
    have : posSort [] = [] := rfl
    simp [posC, this, lis_nil]
  refine ⟨fun s h1 hs => ?_, List.Pairwise.nil, fun r => by simp [h0]⟩
  exact Nat.find_min' _ (Or.inr ⟨le_rfl, by omega, by simp [h0]⟩)

/-! ### Making a tree -/

theorem mkT_leaf (τ n f : ℕ) {L : List Pt} (h : L.length ≤ 1) :
    (mkT τ n (f + 1) L).val = .leaf (mkStore τ n L).val L.head? ∧
      (mkT τ n (f + 1) L).cost = (mkStore τ n L).cost + L.length + 4 := by
  have e : L.length / 2 = 0 := by omega
  simp only [mkT, val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_takeL, cost_takeL, cost_dropL, e,
    List.take_zero, val_pure, cost_pure, true_and]
  omega

theorem mkT_node (τ n f : ℕ) {L : List Pt} (h : 2 ≤ L.length) :
    ∃ q b, L.drop (L.length / 2) = q :: b ∧
      (mkT τ n (f + 1) L).val = .node (mkStore τ n L).val L.length 0 (key q)
        (mkT τ n f (L.take (L.length / 2))).val (mkT τ n f (L.drop (L.length / 2))).val ∧
      (mkT τ n (f + 1) L).cost = (mkStore τ n L).cost + L.length + 2 * (L.length / 2) + 4 +
        (mkT τ n f (L.take (L.length / 2))).cost + (mkT τ n f (L.drop (L.length / 2))).cost := by
  rcases ha : L.take (L.length / 2) with _ | ⟨p, a⟩
  · have := congrArg List.length ha
    simp only [List.length_take, List.length_nil] at this; omega
  rcases hb : L.drop (L.length / 2) with _ | ⟨q, b⟩
  · have := congrArg List.length hb
    simp only [List.length_drop, List.length_nil] at this; omega
  refine ⟨q, b, rfl, ?_⟩
  simp only [mkT, val_bind, cost_bind, cost_tick, val_lenL, cost_lenL, val_takeL, cost_takeL, val_dropL, cost_dropL,
    ha, hb, val_pure, cost_pure, true_and]
  omega

/-- **A tree made from cells** holds these cells, with the right kernels. -/
theorem mkT_ok (τ : ℕ) {n : ℕ} : ∀ (f : ℕ) (L : List Pt), Cells n L → L.length ≤ f →
    KTOK τ n (mkT τ n f L).val ∧ cellsT (mkT τ n f L).val = L
  | 0, L, _, hf => by
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨kerOf_nil τ n, rfl⟩
  | f + 1, L, hL, hf => by
    have hS := (mkStore_spec τ hL.pos hL.lt).1
    rcases Nat.lt_or_ge L.length 2 with h | h
    · rw [(mkT_leaf τ n f (by omega : L.length ≤ 1)).1]
      have e : L.head?.toList = L := by
        rcases L with _ | ⟨p, _ | ⟨q, L⟩⟩
        · rfl
        · rfl
        · simp at h
      exact ⟨by simpa only [KTOK, e] using hS, e⟩
    · obtain ⟨q, b, hb, hv, -⟩ := mkT_node τ n f h
      rw [hv]
      obtain ⟨l1, l2⟩ := mkT_ok τ f (L.take (L.length / 2)) (hL.sub (List.take_sublist _ _))
        (by rw [List.length_take]; omega)
      obtain ⟨r1, r2⟩ := mkT_ok τ f (L.drop (L.length / 2)) (hL.sub (List.drop_sublist _ _))
        (by rw [List.length_drop]; omega)
      have hinc := hL.inc
      rw [← List.take_append_drop (L.length / 2) L, List.pairwise_append] at hinc
      refine ⟨⟨by rw [l2, r2, List.take_append_drop]; exact hS, ?_, ?_, l1, r1⟩, ?_⟩
      · rw [l2]; exact fun p hp => hinc.2.2 p hp q (by rw [hb]; simp)
      · rw [r2]
        intro p hp
        have h2 := hinc.2.1
        rw [hb] at hp h2
        rcases List.mem_cons.1 hp with rfl | hp
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.1 h2).1 p hp)
      · simp only [cellsT, l2, r2, List.take_append_drop]

theorem flatT_val : ∀ (t : KT) (acc : List Pt), (flatT t acc).val = cellsT t ++ acc
  | .leaf _ none, _ => rfl
  | .leaf _ (some _), _ => rfl
  | .node _ _ _ _ l r, acc => by
    simp only [flatT, val_bind, flatT_val r, flatT_val l, cellsT, List.append_assoc]

/-! ### Editing the list of cells -/

/-- The cells `L` with the one of key `κ` replaced by `o`. -/
def ed (κ : Key) (o : Option Pt) (L : List Pt) : List Pt := (editL κ o L).val

theorem ed_nil (κ : Key) (o : Option Pt) : ed κ o [] = o.toList := by cases o <;> rfl

theorem consO_eq (o : Option Pt) (L : List Pt) : consO o L = o.toList ++ L := by cases o <;> rfl

theorem ed_cons (κ : Key) (o : Option Pt) (p : Pt) (L : List Pt) : ed κ o (p :: L) =
    if key p < κ then p :: ed κ o L else if κ < key p then o.toList ++ p :: L else o.toList ++ L := by
  simp only [ed, editL, val_bind, val_ite, val_pure, consO_eq]

theorem ed_length (κ : Key) (o : Option Pt) : ∀ L, (ed κ o L).length ≤ L.length + 1
  | [] => by rw [ed_nil]; cases o <;> simp
  | p :: L => by
    have := ed_length κ o L
    have ho : o.toList.length ≤ 1 := by cases o <;> simp
    rw [ed_cons]
    split_ifs <;> simp only [List.length_cons, List.length_append] <;> omega

theorem ed_left {κ q : Key} (o : Option Pt) (h : κ < q) {L₂ : List Pt} (h2 : ∀ p ∈ L₂, q ≤ key p) :
    ∀ L₁, ed κ o (L₁ ++ L₂) = ed κ o L₁ ++ L₂
  | [] => by
    rw [List.nil_append, ed_nil]
    rcases L₂ with _ | ⟨p, L₂⟩
    · rw [ed_nil, List.append_nil]
    · have hp := lt_of_lt_of_le h (h2 p (by simp))
      rw [ed_cons, ite_eq_right (not_lt.2 hp.le), ite_eq_left hp]
  | p :: L₁ => by
    rw [List.cons_append, ed_cons, ed_cons, ed_left o h h2 L₁]
    split_ifs <;> simp

theorem ed_right {κ q : Key} (o : Option Pt) (h : q ≤ κ) (L₂ : List Pt) :
    ∀ L₁, (∀ p ∈ L₁, key p < q) → ed κ o (L₁ ++ L₂) = L₁ ++ ed κ o L₂
  | [], _ => rfl
  | p :: L₁, h1 => by
    rw [List.cons_append, ed_cons, ed_right o h L₂ L₁ fun p hp => h1 p (by simp [hp]),
      ite_eq_left (lt_of_lt_of_le (h1 p (by simp)) h), List.cons_append]

theorem mem_ed {κ : Key} {o : Option Pt} {y : Pt} : ∀ {L : List Pt}, L.Pairwise (fun p q => key p < key q) →
    (y ∈ ed κ o L ↔ (y ∈ L ∧ key y ≠ κ) ∨ y ∈ o.toList)
  | [], _ => by simp [ed_nil]
  | p :: L, h => by
    obtain ⟨hp, hL⟩ := List.pairwise_cons.1 h
    have ih := mem_ed (κ := κ) (o := o) (y := y) hL
    rw [ed_cons]
    split_ifs with h1 h2
    · rw [List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h3, h4⟩ | h3)
        · exact Or.inl ⟨Or.inl rfl, h1.ne⟩
        · exact Or.inl ⟨Or.inr h3, h4⟩
        · exact Or.inr h3
      · rintro (⟨h3 | h3, h4⟩ | h3)
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h3, h4⟩)
        · exact Or.inr (Or.inr h3)
    · rw [List.mem_append, List.mem_cons]
      have h3 : y = p ∨ y ∈ L → key y ≠ κ := by
        rintro (rfl | h3)
        · exact h2.ne'
        · exact (h2.trans (hp y h3)).ne'
      tauto
    · have e : key p = κ := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      rw [List.mem_append, List.mem_cons]
      have h3 : y ∈ L → key y ≠ κ := fun h3 => by rw [← e]; exact (hp y h3).ne'
      have h4 : y = p → key y = κ := fun h4 => by rw [h4, e]
      tauto

theorem ed_inc {κ : Key} {o : Option Pt} (ho : ∀ p ∈ o.toList, key p = κ) : ∀ {L : List Pt},
    L.Pairwise (fun p q => key p < key q) → (ed κ o L).Pairwise (fun p q => key p < key q)
  | [], _ => by rw [ed_nil]; cases o <;> simp
  | p :: L, h => by
    obtain ⟨hp, hL⟩ := List.pairwise_cons.1 h
    have ho1 : o.toList.Pairwise (fun p q => key p < key q) := by cases o <;> simp
    rw [ed_cons]
    split_ifs with h1 h2
    · refine List.pairwise_cons.2 ⟨fun y hy => ?_, ed_inc ho hL⟩
      rcases (mem_ed hL).1 hy with hy | hy
      · exact hp y hy.1
      · rw [ho y hy]; exact h1
    · refine List.pairwise_append.2 ⟨ho1, h, fun a ha y hy => ?_⟩
      rw [ho a ha]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h2
      · exact h2.trans (hp y hy)
    · refine List.pairwise_append.2 ⟨ho1, hL, fun a ha y hy => ?_⟩
      rw [ho a ha]
      exact lt_of_le_of_lt (not_lt.1 h1) (hp y hy)

/-- The edit `(κ, o)` is about position `x`, and `L` has no cell there, or only the one that leaves. -/
structure Edit (n x : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) : Prop where
  lt : x < n
  at_x : ∀ p, key p = κ → p.1 = x
  new : ∀ p ∈ o.toList, key p = κ
  old : ∀ p ∈ L, p.1 = x → o = none ∧ key p = κ

theorem Edit.sub {n x : ℕ} {κ : Key} {o : Option Pt} {L L' : List Pt} (h : Edit n x κ o L) (s : L'.Sublist L) :
    Edit n x κ o L' :=
  ⟨h.lt, h.at_x, h.new, fun p hp => h.old p (s.subset hp)⟩

theorem Cells.edit {n x : ℕ} {κ : Key} {o : Option Pt} {L : List Pt} (h : Cells n L) (e : Edit n x κ o L) :
    Cells n (ed κ o L) := by
  have hi := ed_inc e.new h.inc
  refine ⟨hi, List.Nodup.map_on (fun y hy z hz hyz => ?_) (hi.imp fun h e => by subst e; exact lt_irrefl _ h),
    fun y hy => ?_⟩
  · rcases (mem_ed h.inc).1 hy with ⟨h1, h2⟩ | h1 <;> rcases (mem_ed h.inc).1 hz with ⟨h3, h4⟩ | h3
    · exact eq_of_fst_eq h.pos h1 h3 hyz
    · exact absurd (e.old y h1 (hyz.trans (e.at_x z (e.new z h3)))).2 h2
    · exact absurd (e.old z h3 (hyz.symm.trans (e.at_x y (e.new y h1)))).2 h4
    · exact key_inj ((e.new y h1).trans (e.new z h3).symm)
  · rcases (mem_ed h.inc).1 hy with h1 | h1
    · exact h.lt y h1.1
    · rw [e.at_x y (e.new y h1)]; exact e.lt

/-! ### One phase -/

/-- **One node on the way back**: `D` are its cells before the phase, `L₁`, `L₂` those of its parts after it. -/
theorem node_spec (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {D L₁ L₂ : List Pt} {S c u : KS} (hD : Cells n D)
    (e : Edit n x κ o D) (hed : ed κ o D = L₁ ++ L₂) (hS : KerOf n (posC τ (posSort D)) S)
    (hc : KerOf n (posC τ (posSort L₁)) c) (hu : KerOf n (posC τ (posSort L₂)) u) :
    KerOf n (posC τ (posSort (L₁ ++ L₂))) (nodeStep τ n (x + 1) S c u).val ∧
      (nodeStep τ n (x + 1) S c u).cost ≤ cNode * (min τ n + 1) * lgn n ^ 3 := by
  have hD' := hD.edit e
  have hm := fun y => mem_ed (κ := κ) (o := o) (y := y) hD.inc
  rw [hed] at hD' hm
  have h1 : Cells n L₁ := hD'.sub (List.sublist_append_left _ _)
  have h2 : Cells n L₂ := hD'.sub (List.sublist_append_right _ _)
  have hoff : ∀ y : Pt, y.1 ≠ x → (y ∈ D ↔ y ∈ L₁ ++ L₂) := fun y hy => by
    rw [hm]
    have h3 : key y ≠ κ := fun h => hy (e.at_x y h)
    have h4 : y ∉ o.toList := fun h => h3 (e.new y h)
    tauto
  have habs : (∀ y ∈ posSort D, y.1 ≠ x) ∨ (∀ y ∈ posSort (L₁ ++ L₂), y.1 ≠ x) := by
    by_cases h : ∀ y ∈ D, y.1 ≠ x
    · exact Or.inl fun y hy => h y (mem_posSort.1 hy)
    · push Not at h
      obtain ⟨z, hz, hzx⟩ := h
      have ho := (e.old z hz hzx).1
      refine Or.inr fun y hy hyx => ?_
      rcases (hm y).1 (mem_posSort.1 hy) with h5 | h5
      · exact h5.2 (e.old y h5.1 hyx).2
      · rw [ho] at h5; simp at h5
  have sD := posSort_strict hD.pos
  have sD' := posSort_strict hD'.pos
  have hP := tt_pos_nodePhase τ e.lt sD sD' (posSort_strict h1.pos) (posSort_strict h2.pos)
    (fun p hp q hq => (List.pairwise_append.1 hD'.inc).2.2 p (mem_posSort.1 hp) q (mem_posSort.1 hq))
    (fun y => by simp only [mem_posSort, List.mem_append])
    (pos_eq_of_mem_iff (sD.filter _) (sD'.filter _) fun y => by
      simp only [List.mem_filter, mem_posSort, decide_eq_true_eq]
      constructor
      · rintro ⟨hy, hne⟩; exact ⟨(hoff y hne).1 hy, hne⟩
      · rintro ⟨hy, hne⟩; exact ⟨(hoff y hne).2 hy, hne⟩) habs
  exact nodeStep_spec hP hS hc hu (posC_le_min τ hD.pos) (posC_le_min τ hD'.pos) (posC_le_min τ h1.pos)
    (posC_le_min τ h2.pos)

theorem remake_ok (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} {L : List Pt} (h : Cells n L) (e : Edit n x κ o L) :
    KTOK τ n (remake τ n κ o L).val ∧ cellsT (remake τ n κ o L).val = ed κ o L := by
  simp only [remake, val_bind, val_lenL]
  exact mkT_ok τ _ _ (h.edit e) le_rfl

/-- **A phase** keeps the tree right and edits its cells. -/
theorem phase_ok (τ : ℕ) {n x : ℕ} {κ : Key} {o : Option Pt} : ∀ t : KT, KTOK τ n t → Cells n (cellsT t) →
    Edit n x κ o (cellsT t) →
    KTOK τ n (phase τ n x κ o t).val ∧ cellsT (phase τ n x κ o t).val = ed κ o (cellsT t)
  | .leaf S p, _, hC, he => by
    simp only [phase, val_bind, consO_eq, List.append_nil]
    exact remake_ok τ hC he
  | .node S m c q l r, hT, hC, he => by
    obtain ⟨hS, hl, hr, hTl, hTr⟩ := hT
    simp only [phase, val_bind, val_ite, val_pure, flatT_val, List.append_nil]
    split_ifs with h1 h2
    · exact remake_ok τ hC he
    · have sl : (cellsT l).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_left _ _
      obtain ⟨i1, i2⟩ := phase_ok τ l hTl (hC.sub sl) (he.sub sl)
      have e1 : ed κ o (cellsT (.node S m c q l r)) = ed κ o (cellsT l) ++ cellsT r := ed_left o h2 hr _
      have hn := (node_spec τ hC he e1 hS (by rw [← i2]; exact i1.ker) hTr.ker).1
      refine ⟨⟨by rw [i2]; exact hn, fun p hp => ?_, hr, i1, hTr⟩, by rw [e1, cellsT, i2]⟩
      rw [i2, mem_ed (hC.sub sl).inc] at hp
      rcases hp with hp | hp
      · exact hl p hp.1
      · rw [he.new p hp]; exact h2
    · have sr : (cellsT r).Sublist (cellsT (.node S m c q l r)) := List.sublist_append_right _ _
      obtain ⟨i1, i2⟩ := phase_ok τ r hTr (hC.sub sr) (he.sub sr)
      have e1 : ed κ o (cellsT (.node S m c q l r)) = cellsT l ++ ed κ o (cellsT r) :=
        ed_right o (not_lt.1 h2) _ _ hl
      have hn := (node_spec τ hC he e1 hS hTl.ker (by rw [← i2]; exact i1.ker)).1
      refine ⟨⟨by rw [i2]; exact hn, hl, fun p hp => ?_, hTl, i1⟩, by rw [e1, cellsT, i2]⟩
      rw [i2, mem_ed (hC.sub sr).inc] at hp
      rcases hp with hp | hp
      · exact hr p hp.1
      · rw [he.new p hp]; exact not_lt.1 h2

end RangeLIS.TreeAlg
