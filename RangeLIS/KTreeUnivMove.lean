import RangeLIS.KTreeUnivWin

/-!
# Transport between universes, S6 (a step over a local universe), S5 (its cost)

Definitions in `RangeLIS/KTreeUnivDefs.lean`.
* `kMove_true`: the re-indexed stored tree is the true stored tree under the new universe, for
  any two strictly increasing universes containing the tree's keys.
* `KTrue_samePts`, `kMove_points`: true stored trees under two universes hold the same key-level
  points at every node; in particular `kMove` changes no key-level point (the real structure,
  which stores keys, does nothing).
* `kStep_univ` (S6): a step over any universe containing the keys of the two arrays stores the
  same key-level points as a step over any other such universe.
* `kLocal_*`, `kStep_cost_local` (S5): the local universe of a step has at most `G + 1` keys
  (`G` the present slots before the step) and `kStep_cost` there has its log in `G + 2`.
-/

namespace RangeLIS

section Move

variable {τ : ℕ} {D : List Pt} {ks ks' : List Key}

theorem ku_keyIdx_get (hks : ks.Pairwise (· < ·)) {b : ℕ} {y : Key} (hb1 : 1 ≤ b)
    (hy : ks[b - 1]? = some y) : keyIdx ks y = b := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  simp only [keyIdx]
  rw [List.Nodup.idxOf_getElem hks.nodup]
  omega

theorem topIdx_kTop (hks : ks.Pairwise (· < ·)) {b : ℕ} (hb1 : 1 ≤ b) (hb : b ≤ ks.length + 1) :
    topIdx ks (kTop ks b) = b := by
  rcases Nat.lt_or_ge b (ks.length + 1) with h | h
  · obtain ⟨y, hy⟩ := ku_get (ks := ks) hb1 (by omega)
    rw [ku_kTop hy]
    exact ku_keyIdx_get hks hb1 hy
  · rw [show b = ks.length + 1 by omega, ku_kTop_top]; rfl

theorem botIdx_kAt (hks : ks.Pairwise (· < ·)) {a : ℕ} (ha : a ≤ ks.length) :
    botIdx ks (kAt ks a) = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · rfl
  · obtain ⟨y, hy⟩ := ku_get (ks := ks) ha1 ha
    rw [ku_kAt ha1 hy]
    exact ku_keyIdx_get hks ha1 hy

theorem ku_keyIdx_mem {x : Key} (hx : x ∈ ks) :
    1 ≤ keyIdx ks x ∧ ks[keyIdx ks x - 1]? = some x := by
  refine ⟨by simp [keyIdx], ?_⟩
  simp only [keyIdx, Nat.add_sub_cancel]
  exact List.getElem?_idxOf hx

/-- The death and `λ` at a grid index, as keys, depend only on the index's key. -/
theorem ku_phiKey_eq (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks)
    (hks' : ks'.Pairwise (· < ·)) (hsub' : ∀ p ∈ D, key p ∈ ks') {i i' : ℕ} {x : Key}
    (hi1 : 1 ≤ i) (hx : ks[i - 1]? = some x) (hi1' : 1 ≤ i') (hx' : ks'[i' - 1]? = some x) :
    kTop ks (kPhi (gridC τ D ks) ks.length i) = kTop ks' (kPhi (gridC τ D ks') ks'.length i') ∧
      kAt ks (kLam (gridC τ D ks) i) = kAt ks' (kLam (gridC τ D ks') i') := by
  by_cases hxD : x ∈ keySet D
  · rw [kTop_kPhi τ D hks hsub hi1 hx hxD, kTop_kPhi τ D hks' hsub' hi1' hx' hxD,
      kAt_kLam τ D hks hsub hi1 hx hxD, kAt_kLam τ D hks' hsub' hi1' hx' hxD]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := kTop_kPhi_absent τ D hks hsub hi1 hx hxD
    obtain ⟨h1', h2'⟩ := kTop_kPhi_absent τ D hks' hsub' hi1' hx' hxD
    rw [h1, h2, h1', h2']
    exact ⟨rfl, rfl⟩

/-- The transported `φ` is the true kernel under the new universe. -/
theorem kMovePhi_eq (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks)
    (hks' : ks'.Pairwise (· < ·)) (hsub' : ∀ p ∈ D, key p ∈ ks') {φ : ℕ → ℕ}
    (hφ : ∀ i, 1 ≤ i → i ≤ ks.length → φ i = kPhi (gridC τ D ks) ks.length i)
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ ks'.length) :
    kMovePhi ks ks' φ i = kPhi (gridC τ D ks') ks'.length i := by
  have hx' : ks'[i - 1]? = some (ks'[i - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  unfold kMovePhi
  rw [dite_eq_left_of_eq_true (eq_true ⟨hi1, hiN⟩)]
  split_ifs with hxk
  · obtain ⟨hj1, hj⟩ := ku_keyIdx_mem hxk
    rw [hφ _ hj1 (ku_idx_le hj hj1), (ku_phiKey_eq hks hsub hks' hsub' hj1 hj hi1 hx').1]
    exact topIdx_kTop hks' (le_trans hi1 (kPhi_ge _ (by omega))) (kPhi_le_succ _ _ _)
  · have hxD : ks'[i - 1]'(by omega) ∉ keySet D := fun h => by
      obtain ⟨p, hp, he⟩ := ku_mem_keySet.1 h
      exact hxk (he ▸ hsub p hp)
    have habs := (ku_absent_iff (D := D) hi1 hx').1 (by
      rw [← Bool.not_eq_true, ku_kPres_iff hi1 hx']; exact hxD)
    exact (kernel_absent τ D hks' hsub' hi1 hiN habs).1.symm

/-- The transported `λ` is the true kernel under the new universe. -/
theorem kMoveLam_eq (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks)
    (hks' : ks'.Pairwise (· < ·)) (hsub' : ∀ p ∈ D, key p ∈ ks') {m : ℕ → ℕ}
    (hm : ∀ i, 1 ≤ i → i ≤ ks.length → m i = kLam (gridC τ D ks) i)
    {i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ ks'.length) :
    kMoveLam ks ks' m i = kLam (gridC τ D ks') i := by
  have hx' : ks'[i - 1]? = some (ks'[i - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  unfold kMoveLam
  rw [dite_eq_left_of_eq_true (eq_true ⟨hi1, hiN⟩)]
  split_ifs with hxk
  · obtain ⟨hj1, hj⟩ := ku_keyIdx_mem hxk
    rw [hm _ hj1 (ku_idx_le hj hj1), (ku_phiKey_eq hks hsub hks' hsub' hj1 hj hi1 hx').2]
    exact botIdx_kAt hks' ((kLam_le_self _ _).trans hiN)
  · have hxD : ks'[i - 1]'(by omega) ∉ keySet D := fun h => by
      obtain ⟨p, hp, he⟩ := ku_mem_keySet.1 h
      exact hxk (he ▸ hsub p hp)
    have habs := (ku_absent_iff (D := D) hi1 hx').1 (by
      rw [← Bool.not_eq_true, ku_kPres_iff hi1 hx']; exact hxD)
    exact (kernel_absent τ D hks' hsub' hi1 hiN habs).2.symm

/-- **The transport preserves truth.** A stored tree that is true under `ks` is, re-indexed,
true under `ks'`, for any two strictly increasing universes containing the tree's keys. -/
theorem kMove_true (τ : ℕ) {ks ks' : List Key} (hks : ks.Pairwise (· < ·))
    (hks' : ks'.Pairwise (· < ·)) :
    ∀ {t : PTree} {st : STree}, (∀ p ∈ t.pts, key p ∈ ks) → (∀ p ∈ t.pts, key p ∈ ks') →
      KTrue τ ks t st → KTrue τ ks' t (kMove ks ks' st) := by
  intro t
  induction t with
  | leaf l =>
    intro st hsub hsub' hst
    cases st with
    | node => exact hst.elim
    | leaf p m =>
      intro i hi1 hiN
      exact ⟨kMovePhi_eq hks hsub hks' hsub' (fun j hj1 hjN => (hst j hj1 hjN).1) hi1 hiN,
        kMoveLam_eq hks hsub hks' hsub' (fun j hj1 hjN => (hst j hj1 hjN).2) hi1 hiN⟩
  | node a b iha ihb =>
    intro st hsub hsub' hst
    cases st with
    | leaf => exact hst.elim
    | node p m sa sb =>
      obtain ⟨hroot, ha, hb⟩ := hst
      simp only [PTree.pts] at hsub hsub'
      refine ⟨fun i hi1 hiN => ⟨kMovePhi_eq hks hsub hks' hsub'
          (fun j hj1 hjN => (hroot j hj1 hjN).1) hi1 hiN,
        kMoveLam_eq hks hsub hks' hsub' (fun j hj1 hjN => (hroot j hj1 hjN).2) hi1 hiN⟩, ?_, ?_⟩
      · exact iha (fun q hq => hsub q (List.mem_append_left _ hq))
          (fun q hq => hsub' q (List.mem_append_left _ hq)) ha
      · exact ihb (fun q hq => hsub q (List.mem_append_right _ hq))
          (fun q hq => hsub' q (List.mem_append_right _ hq)) hb

/-! ### Key-level points of true stored trees -/

theorem stPoints_true {φ : ℕ → ℕ}
    (hφ : ∀ i, 1 ≤ i → i ≤ ks.length → φ i = kPhi (gridC τ D ks) ks.length i) :
    stPoints ks D φ = kPoints τ D ks := by
  unfold stPoints kPoints
  apply Finset.image_congr
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hi
  simp only [hφ i hi.1.1 hi.1.2]

theorem stUnm_true {m : ℕ → ℕ}
    (hm : ∀ i, 1 ≤ i → i ≤ ks.length → m i = kLam (gridC τ D ks) i) :
    stUnm ks D m = kUnm τ D ks := by
  unfold stUnm kUnm
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [hm i hi.1 hi.2]

/-- Two true stored trees, under two universes containing the tree's keys, hold the same
key-level points and unmatched columns at every node. -/
theorem KTrue_samePts (τ : ℕ) {ks ks' : List Key} (hks : ks.Pairwise (· < ·))
    (hks' : ks'.Pairwise (· < ·)) :
    ∀ {t : PTree} {st st' : STree}, (∀ p ∈ t.pts, key p ∈ ks) → (∀ p ∈ t.pts, key p ∈ ks') →
      KTrue τ ks t st → KTrue τ ks' t st' → SamePts ks ks' t st st' := by
  intro t
  induction t with
  | leaf l =>
    intro st st' hsub hsub' hst hst'
    cases st with
    | node => exact hst.elim
    | leaf p m =>
      cases st' with
      | node => exact hst'.elim
      | leaf p' m' =>
        have h3 := kPoints_univ τ l hks hsub hks' hsub'
        refine ⟨?_, ?_⟩
        · rw [stPoints_true (fun i h1 h2 => (hst i h1 h2).1),
            stPoints_true (fun i h1 h2 => (hst' i h1 h2).1)]
          exact h3.1
        · rw [stUnm_true (fun i h1 h2 => (hst i h1 h2).2),
            stUnm_true (fun i h1 h2 => (hst' i h1 h2).2)]
          exact h3.2
  | node a b iha ihb =>
    intro st st' hsub hsub' hst hst'
    cases st with
    | leaf => exact hst.elim
    | node p m sa sb =>
      cases st' with
      | leaf => exact hst'.elim
      | node p' m' sa' sb' =>
        obtain ⟨hroot, ha, hb⟩ := hst
        obtain ⟨hroot', ha', hb'⟩ := hst'
        simp only [PTree.pts] at hsub hsub'
        have h3 := kPoints_univ τ (a.pts ++ b.pts) hks hsub hks' hsub'
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [stPoints_true (fun i h1 h2 => (hroot i h1 h2).1),
            stPoints_true (fun i h1 h2 => (hroot' i h1 h2).1)]
          exact h3.1
        · rw [stUnm_true (fun i h1 h2 => (hroot i h1 h2).2),
            stUnm_true (fun i h1 h2 => (hroot' i h1 h2).2)]
          exact h3.2
        · exact iha (fun q hq => hsub q (List.mem_append_left _ hq))
            (fun q hq => hsub' q (List.mem_append_left _ hq)) ha ha'
        · exact ihb (fun q hq => hsub q (List.mem_append_right _ hq))
            (fun q hq => hsub' q (List.mem_append_right _ hq)) hb hb'

/-- **The transport changes no key-level point**: what the real structure stores (keys) is the
same before and after `kMove`. -/
theorem kMove_points (τ : ℕ) {ks ks' : List Key} (hks : ks.Pairwise (· < ·))
    (hks' : ks'.Pairwise (· < ·)) {t : PTree} {st : STree} (hsub : ∀ p ∈ t.pts, key p ∈ ks)
    (hsub' : ∀ p ∈ t.pts, key p ∈ ks') (hst : KTrue τ ks t st) :
    SamePts ks ks' t st (kMove ks ks' st) :=
  KTrue_samePts τ hks hks' hsub hsub' hst (kMove_true τ hks hks' hsub hsub' hst)

/-! ### S6 -/

theorem posTree_pts_sub (A : Arr) (n : ℕ) {p : Pt} (hp : p ∈ (posTree A 0 n).pts) :
    p ∈ pts A 0 (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [posTree] at hp; simp [PTree.pts] at hp
  · rwa [posTree_pts A 0 n hn, Nat.zero_add] at hp

/-- **S6.** A step over a universe `ks` and a step over a universe `ks'`, each containing the keys
of `A` and of `A[x] := y`, from true stored trees, store the same key-level points. -/
theorem kStep_univ (τ : ℕ) {ks ks' : List Key} (hks : ks.Pairwise (· < ·))
    (hks' : ks'.Pairwise (· < ·)) {A : Arr} {op : ℕ × Option ℤ} {st st' : STree}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks)
    (hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks)
    (hB : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks')
    (hB' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks')
    (hst : KTrue τ ks (posTree A 0 A.length) st) (hst' : KTrue τ ks' (posTree A 0 A.length) st') :
    SamePts ks ks' (posTree (A.set op.1 op.2) 0 A.length) (kStep τ ks A op st)
      (kStep τ ks' A op st') :=
  KTrue_samePts τ hks hks' (fun p hp => hA' p (posTree_pts_sub _ _ hp))
    (fun p hp => hB' p (posTree_pts_sub _ _ hp)) (kStep_true τ hks hA hA' hst)
    (kStep_true τ hks' hB hB' hst')

/-! ### The local universe, and S5 -/

theorem kLocal_sorted (A B : Arr) : (kLocal A B).Pairwise (· < ·) :=
  List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort _)

theorem kLocal_mem {A B : Arr} {k : Key} :
    k ∈ kLocal A B ↔
      ∃ p, (p ∈ pts A 0 (A.length - 1) ∨ p ∈ pts B 0 (B.length - 1)) ∧ key p = k := by
  unfold kLocal
  rw [Finset.mem_sort, List.mem_toFinset, List.mem_map]
  simp only [List.mem_append]

theorem kLocal_left {A B : Arr} {p : Pt} (hp : p ∈ pts A 0 (A.length - 1)) : key p ∈ kLocal A B :=
  kLocal_mem.2 ⟨p, Or.inl hp, rfl⟩

theorem kLocal_right {A B : Arr} {p : Pt} (hp : p ∈ pts B 0 (B.length - 1)) : key p ∈ kLocal A B :=
  kLocal_mem.2 ⟨p, Or.inr hp, rfl⟩

/-- At most `n` present slots. -/
theorem pts_length_le (A : Arr) : (pts A 0 (A.length - 1)).length ≤ A.length := by
  rcases Nat.eq_zero_or_pos A.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp [pts, get]
  · unfold pts
    refine (List.length_filterMap_le _ _).trans ?_
    simp only [List.length_range']; omega

/-- A point after one assignment is a point before it or the new point. -/
theorem ku_mem_set {A : Arr} {x : ℕ} {y : Option ℤ} {p : Pt}
    (hp : p ∈ pts (A.set x y) 0 (A.length - 1)) :
    p ∈ pts A 0 (A.length - 1) ∨ (p.1 = x ∧ y = some p.2) := by
  obtain ⟨h1, h2, h3⟩ := kt_mem_pts.1 hp
  by_cases hx : p.1 = x
  · by_cases hxn : x < A.length
    · rw [hx, kt_get_set_self _ _ hxn] at h3
      exact Or.inr ⟨hx, h3⟩
    · rw [List.set_eq_of_length_le (by omega)] at h3
      exact Or.inl (kt_mem_pts.2 ⟨h1, h2, h3⟩)
  · rw [kt_get_set_ne _ _ hx] at h3
    exact Or.inl (kt_mem_pts.2 ⟨h1, h2, h3⟩)

/-- The local universe of one assignment has at most `G + 1` keys, `G` the present slots. -/
theorem kLocal_length_le (A : Arr) (op : ℕ × Option ℤ) :
    (kLocal A (A.set op.1 op.2)).length ≤ (pts A 0 (A.length - 1)).length + 1 := by
  unfold kLocal
  rw [Finset.length_sort, List.length_set]
  have hsub :
      ((pts A 0 (A.length - 1) ++ pts (A.set op.1 op.2) 0 (A.length - 1)).map key).toFinset ⊆
      insert (key (op.1, op.2.getD 0)) ((pts A 0 (A.length - 1)).map key).toFinset := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_map, List.mem_append] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
    rcases hp with hp | hp
    · exact Or.inr ⟨p, hp, rfl⟩
    · rcases ku_mem_set hp with hp' | ⟨h1, h2⟩
      · exact Or.inr ⟨p, hp', rfl⟩
      · left; rw [h2, Option.getD_some, ← h1]
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := List.toFinset_card_le ((pts A 0 (A.length - 1)).map key)
  rw [List.length_map] at this
  omega

/-- The universe of the start (`kLocal a₀ a₀`) has at most `G` keys. -/
theorem kLocal_self_length_le (A : Arr) :
    (kLocal A A).length ≤ (pts A 0 (A.length - 1)).length := by
  unfold kLocal
  rw [Finset.length_sort]
  have : ((pts A 0 (A.length - 1) ++ pts A 0 (A.length - 1)).map key).toFinset =
      ((pts A 0 (A.length - 1)).map key).toFinset := by
    ext k; simp
  rw [this]
  have := List.toFinset_card_le ((pts A 0 (A.length - 1)).map key)
  rwa [List.length_map] at this

/-- **S5.** One assignment over its local universe (the keys of `A` and `A[x] := y`), from a true
stored tree: at most `2(⌈log₂ n⌉ + 1)·40(τ + 1)(⌊log₂(G + 2)⌋ + 1)` oracle calls, `G` the
present slots of `A`. -/
theorem kStep_cost_local (τ : ℕ) (A : Arr) (op : ℕ × Option ℤ) {st : STree}
    (hst : KTrue τ (kLocal A (A.set op.1 op.2)) (posTree A 0 A.length) st) :
    kStepCost τ (kLocal A (A.set op.1 op.2)) A op st ≤
      2 * ((Nat.clog 2 A.length + 1) *
        (40 * (τ + 1) * (Nat.log 2 ((pts A 0 (A.length - 1)).length + 2) + 1))) := by
  have hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ kLocal A (A.set op.1 op.2) :=
    fun p hp => kLocal_right (by rwa [List.length_set])
  refine (kStep_cost τ (kLocal_sorted _ _) (fun p hp => kLocal_left hp) hA' hst).trans ?_
  have hlog : Nat.log 2 ((kLocal A (A.set op.1 op.2)).length + 1) ≤
      Nat.log 2 ((pts A 0 (A.length - 1)).length + 2) :=
    Nat.log_mono_right (by have := kLocal_length_le A op; omega)
  gcongr

/-- S5 with the log in the number of positions: `⌊log₂(n + 2)⌋`. -/
theorem kStep_cost_local_n (τ : ℕ) (A : Arr) (op : ℕ × Option ℤ) {st : STree}
    (hst : KTrue τ (kLocal A (A.set op.1 op.2)) (posTree A 0 A.length) st) :
    kStepCost τ (kLocal A (A.set op.1 op.2)) A op st ≤
      2 * ((Nat.clog 2 A.length + 1) * (40 * (τ + 1) * (Nat.log 2 (A.length + 2) + 1))) := by
  refine (kStep_cost_local τ A op hst).trans ?_
  have := Nat.log_mono_right (b := 2) (show (pts A 0 (A.length - 1)).length + 2 ≤ A.length + 2 by
    have := pts_length_le A; omega)
  gcongr

end Move

end RangeLIS
