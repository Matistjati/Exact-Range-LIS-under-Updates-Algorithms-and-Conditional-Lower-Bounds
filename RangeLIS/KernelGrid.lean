import RangeLIS.KernelDefs
import RangeLIS.Monge
import RangeLIS.Fold

/-!
# The bridge from point lists to `KWin`, and the product F3

`gridC τ D ks` is `capWin τ D` read on the grid of a key universe `ks` (strictly increasing,
containing every key of `D`; keys of `ks` absent from `D` are allowed). This file shows it
satisfies `KWin`, states what a phase does to it (windows without the key agree; an absent key
adds nothing), and proves F3: a window of `c ++ u` (every position of `c` before every
position of `u`) is the capped maximum over grid split points.
Prose: `research/2026-11-10-delete-phase-product/PROOF.md` §1 (F1, F3).
-/

namespace RangeLIS

/-! ### The grid keys -/

theorem kAt_succ (ks : List Key) {j : ℕ} (hj : j < ks.length) :
    kAt ks (j + 1) = ((ks[j] : Key) : WithBot Key) := by
  simp [kAt, hj]
  rfl

theorem kAt_lt_kAt {ks : List Key} (hks : ks.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j ≤ ks.length) : kAt ks i < kAt ks j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [kAt_succ ks (by omega)]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [kAt]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [kAt_succ ks (by omega)]
    exact WithBot.coe_lt_coe.2 (List.pairwise_iff_getElem.1 hks i' j' _ _ (by omega))

theorem kAt_lt_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b : ℕ} (ha : a ≤ ks.length)
    (hb : b ≤ ks.length) : kAt ks a < kAt ks b ↔ a < b := by
  constructor
  · intro h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | h''
    · exact lt_asymm h (kAt_lt_kAt hks h'' ha)
    · rw [h''] at h; exact lt_irrefl _ h
  · intro h; exact kAt_lt_kAt hks h hb

theorem kAt_le_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b : ℕ} (ha : a ≤ ks.length)
    (hb : b ≤ ks.length) : kAt ks a ≤ kAt ks b ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, kAt_lt_iff hks hb ha]

/-- A key of the universe is at some grid index `1..N`. -/
theorem exists_kAt {ks : List Key} {x : Key} (hx : x ∈ ks) :
    ∃ i, 1 ≤ i ∧ i ≤ ks.length ∧ (x : WithBot Key) = kAt ks i := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  exact ⟨j + 1, by omega, by omega, (kAt_succ ks hj).symm⟩

/-- The grid window `(a, b]` holds a universe key iff its index is in `a+1..b`. -/
theorem inWin_kAt_iff {ks : List Key} (hks : ks.Pairwise (· < ·)) {a b i : ℕ}
    (ha : a ≤ ks.length) (hb : b ≤ ks.length) (hi : i ≤ ks.length) {p : Pt}
    (hp : (key p : WithBot Key) = kAt ks i) :
    inWin (kAt ks a) (kAt ks b) p = true ↔ a < i ∧ i ≤ b := by
  rw [inWin_iff, hp, kAt_lt_iff hks ha hi, kAt_le_iff hks hi hb]

/-! ### One extra key adds at most one -/

/-- A dominance chain has at most one point of a given key. -/
theorem dchain_key_eq_le_one {L : List Pt} (hL : DChain L) {z : WithBot Key}
    (hz : ∀ x ∈ L, (key x : WithBot Key) = z) : L.length ≤ 1 := by
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩
  · simp
  · simp
  · exfalso
    have h := coe_key_lt_of_dom ((List.pairwise_cons.1 hL).1 y (by simp))
    rw [hz x (by simp), hz y (by simp)] at h
    exact lt_irrefl _ h

/-- If the window `(a, b]` adds to `(a', b']` only points of one key, it adds at most one. -/
theorem winD_le_succ {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {a b a' b' : WithBot Key} (z : WithBot Key)
    (hz : ∀ p ∈ D, inWin a b p = true → inWin a' b' p = false → (key p : WithBot Key) = z) :
    winD D a b ≤ winD D a' b' + 1 := by
  obtain ⟨C, hC, hm, hlen⟩ := exists_dchain_winD hD a b
  have h1 : (C.filter (fun x => decide ((key x : WithBot Key) ≠ z))).length ≤ winD D a' b' := by
    refine dchain_le_winD hD (hC.sublist List.filter_sublist) fun x hx => ?_
    rw [List.mem_filter] at hx
    refine ⟨(hm x hx.1).1, ?_⟩
    by_contra h
    exact (of_decide_eq_true hx.2) (hz x (hm x hx.1).1 (hm x hx.1).2 (by simpa using h))
  have h2 : (C.filter (fun x => !decide ((key x : WithBot Key) ≠ z))).length ≤ 1 :=
    dchain_key_eq_le_one (hC.sublist List.filter_sublist) fun x hx => by
      simpa using (List.mem_filter.1 hx).2
  have h3 := List.length_eq_length_filter_add (l := C) (fun x => decide ((key x : WithBot Key) ≠ z))
  omega

theorem winD_self (D : List Pt) (a : WithBot Key) : winD D a a = 0 := by
  have : D.filter (inWin a a) = [] := List.filter_eq_nil_iff.2 fun p _ => by
    simp only [inWin, decide_eq_true_eq, not_and, not_le]
    exact fun h => h
  simp [winD, this, lis]


/-! ### Glue and split on a window `(a, b]` (Fold.lean's `glue_le`, `split_le` with `a` for `⊥`) -/

theorem foldr_max_bot_mem_or {α : Type*} [LinearOrder α] [OrderBot α] (L : List α) :
    L.foldr max ⊥ = ⊥ ∨ L.foldr max ⊥ ∈ L := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    rcases max_choice x (L.foldr max ⊥) with h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')

/-- Two chains glued at a key: keys in `(a, m]` in `P`, keys in `(m, b]` in `D`. -/
theorem glue_win_le (P D : List Pt) (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1))
    (a m b : WithBot Key) (ham : a ≤ m) (hmb : m ≤ b) :
    winD P a m + winD D m b ≤ winD (P ++ D) a b := by
  obtain ⟨CP, hsP, hvP, hwP, hlP⟩ := exists_sublist_winD P a m
  obtain ⟨CD, hsD, hvD, hwD, hlD⟩ := exists_sublist_winD D m b
  have hcross := (List.pairwise_append.1 hPD).2.2
  have h := sublist_le_winD (D := P ++ D) (C := CP ++ CD) (a := a) (b := b) (hsP.append hsD)
    (by
      rw [List.map_append, List.pairwise_append]
      refine ⟨hvP, hvD, ?_⟩
      intro v hv w hw
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
      have hk : key x < key y := WithBot.coe_lt_coe.1
        (lt_of_le_of_lt ((inWin_iff _ _ _).1 (hwP x hx)).2 ((inWin_iff _ _ _).1 (hwD y hy)).1)
      exact val_lt_of_key_lt (hcross x (hsP.subset hx) y (hsD.subset hy)) hk)
    (by
      intro x hx
      rw [inWin_iff]
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨((inWin_iff _ _ _).1 (hwP x hx)).1, ((inWin_iff _ _ _).1 (hwP x hx)).2.trans hmb⟩
      · exact ⟨lt_of_le_of_lt ham ((inWin_iff _ _ _).1 (hwD x hx)).1,
          ((inWin_iff _ _ _).1 (hwD x hx)).2⟩)
  simp only [List.length_append] at h
  omega

/-- Every chain of `P ++ D` in `(a, b]` splits at `a` or at the largest key of its `P` part. -/
theorem split_win_le (P D : List Pt) (a b : WithBot Key) (hab : a ≤ b) :
    ∃ m : WithBot Key, a ≤ m ∧ m ≤ b ∧ (m = a ∨ ∃ x ∈ P, m = (key x : WithBot Key)) ∧
      winD (P ++ D) a b ≤ winD P a m + winD D m b := by
  obtain ⟨C, hs, hv, hw, hl⟩ := exists_sublist_winD (P ++ D) a b
  obtain ⟨CP, CD, rfl, hsP, hsD⟩ := List.sublist_append_iff.1 hs
  have hmem := foldr_max_bot_mem_or (CP.map (fun x => (key x : WithBot Key)))
  set F := (CP.map (fun x => (key x : WithBot Key))).foldr max ⊥ with hF
  have hle : ∀ x ∈ CP, (key x : WithBot Key) ≤ F := fun x hx =>
    (foldr_max_bot_le_iff _ F).1 le_rfl _ (List.mem_map_of_mem hx)
  rw [List.map_append, List.pairwise_append] at hv
  have hlt : ∀ y ∈ CD, F < (key y : WithBot Key) := fun y hy => by
    refine (foldr_max_bot_lt_iff _ _).2 ⟨WithBot.bot_lt_coe _, fun v hv' => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
    exact WithBot.coe_lt_coe.2 ((key_lt_iff x y).2 (Or.inl (hv.2.2 x.2
      (List.mem_map_of_mem hx) y.2 (List.mem_map_of_mem hy))))
  have hFb : F ≤ b := (foldr_max_bot_le_iff _ b).2 fun v hv' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv'
    exact ((inWin_iff _ _ _).1 (hw x (List.mem_append_left _ hx))).2
  have hwD : ∀ y ∈ CD, a < (key y : WithBot Key) ∧ (key y : WithBot Key) ≤ b := fun y hy =>
    (inWin_iff _ _ _).1 (hw y (List.mem_append_right _ hy))
  refine ⟨max a F, le_max_left _ _, max_le hab hFb, ?_, ?_⟩
  · rcases hmem with h' | h'
    · left; rw [h']; exact max_eq_left bot_le
    · rcases max_choice a F with h | h
      · exact Or.inl h
      · right
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h'
        exact ⟨x, hsP.subset hx, by rw [h, ← hxe]⟩
  have h1 := sublist_le_winD (a := a) (b := max a F) hsP hv.1 fun x hx => by
    rw [inWin_iff]
    exact ⟨((inWin_iff _ _ _).1 (hw x (List.mem_append_left _ hx))).1,
      (hle x hx).trans (le_max_right _ _)⟩
  have h2 := sublist_le_winD (a := max a F) (b := b) hsD hv.2.1 fun y hy => by
    rw [inWin_iff]
    exact ⟨max_lt (hwD y hy).1 (hlt y hy), (hwD y hy).2⟩
  simp only [List.length_append] at hl
  omega

theorem gridC_eq (τ : ℕ) (D : List Pt) (ks : List Key) (a b : ℕ) :
    gridC τ D ks a b = min (winD D (kAt ks a) (kAt ks b)) τ := rfl

/-- `capWin` on the grid satisfies `KWin`. -/
theorem gridC_kwin (τ : ℕ) {D : List Pt} (hD : D.Pairwise (fun x y => x.1 < y.1))
    {ks : List Key} (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ D, key p ∈ ks) :
    KWin ks.length (gridC τ D ks) := by
  have hkey : ∀ p ∈ D, ∃ i, 1 ≤ i ∧ i ≤ ks.length ∧ (key p : WithBot Key) = kAt ks i :=
    fun p hp => exists_kAt (hsub p hp)
  refine ⟨fun a _ => ?_, fun a b hab hb => ?_, fun a b hab hb => ?_,
    fun a a' b b' h1 h2 h3 h4 => ?_⟩
  · simp [gridC, capWin, winD_self]
  · have hmono := winD_mono D (le_refl (kAt ks a))
      ((kAt_le_iff hks (by omega) (by omega)).2 (by omega : b ≤ b + 1))
    have hstep := winD_le_succ (a := kAt ks a) (b := kAt ks (b + 1)) (a' := kAt ks a)
      (b' := kAt ks b) hD (kAt ks (b + 1)) fun p hp h1 h2 => by
        obtain ⟨i, _, hiN, hi⟩ := hkey p hp
        rw [inWin_kAt_iff hks (by omega) (by omega) hiN hi] at h1
        have h2' : ¬ (a < i ∧ i ≤ b) := by
          rw [← inWin_kAt_iff hks (by omega) (by omega) hiN hi]; simp [h2]
        rw [hi, show i = b + 1 by omega]
    simp only [gridC, capWin]; omega
  · have hmono := winD_mono D ((kAt_le_iff hks (by omega) (by omega)).2 (by omega : a ≤ a + 1))
      (le_refl (kAt ks b))
    have hstep := winD_le_succ (a := kAt ks a) (b := kAt ks b) (a' := kAt ks (a + 1))
      (b' := kAt ks b) hD (kAt ks (a + 1)) fun p hp h1 h2 => by
        obtain ⟨i, _, hiN, hi⟩ := hkey p hp
        rw [inWin_kAt_iff hks (by omega) (by omega) hiN hi] at h1
        have h2' : ¬ (a + 1 < i ∧ i ≤ b) := by
          rw [← inWin_kAt_iff hks (by omega) (by omega) hiN hi]; simp [h2]
        rw [hi, show i = a + 1 by omega]
    simp only [gridC, capWin]; omega
  · exact capWin_monge τ D hD _ _ _ _ ((kAt_le_iff hks (by omega) (by omega)).2 h1)
      ((kAt_le_iff hks (by omega) (by omega)).2 h2) ((kAt_le_iff hks (by omega) (by omega)).2 h3)

/-- Every entry is at most the cap. -/
theorem gridC_le (τ : ℕ) (D : List Pt) (ks : List Key) (a b : ℕ) : gridC τ D ks a b ≤ τ := by
  exact min_le_right _ _

/-- A phase at grid index `k`: windows not containing `k` are the same with and without the
point(s) of key `kAt ks k`. -/
theorem gridC_agree (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ ks.length) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ks.length)
    (hout : b < k ∨ k ≤ a) :
    gridC τ D ks a b = gridC τ (D.filter (fun p => (key p : WithBot Key) ≠ kAt ks k)) ks a b := by
  have h : (D.filter (fun p => (key p : WithBot Key) ≠ kAt ks k)).filter
      (inWin (kAt ks a) (kAt ks b)) = D.filter (inWin (kAt ks a) (kAt ks b)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases hw : inWin (kAt ks a) (kAt ks b) p = true
    · have hne : (key p : WithBot Key) ≠ kAt ks k := by
        intro he
        rw [inWin_kAt_iff hks (by omega) hb hkN he] at hw
        omega
      simp [hw, hne]
    · simp only [Bool.not_eq_true] at hw
      simp [hw]
  simp only [gridC, capWin, winD, h]

/-- A key of the universe that is absent from `D` adds nothing to a window. (`hsub` added
before review on 2026-11-10: without it a key of `D` strictly between two universe keys is
counted; witness in `RangeLIS/Sanity.lean`.) -/
theorem gridC_absent (τ : ℕ) (D : List Pt) {ks : List Key} (hks : ks.Pairwise (· < ·))
    (hsub : ∀ p ∈ D, key p ∈ ks) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ ks.length)
    (hD : ∀ p ∈ D, (key p : WithBot Key) ≠ kAt ks k) {a : ℕ} (ha : a < k) :
    gridC τ D ks a k = gridC τ D ks a (k - 1) := by
  have h : D.filter (inWin (kAt ks a) (kAt ks k)) =
      D.filter (inWin (kAt ks a) (kAt ks (k - 1))) := by
    apply List.filter_congr
    intro p hp
    obtain ⟨i, _, hiN, hi⟩ := exists_kAt (hsub p hp)
    have hik : i ≠ k := fun e => hD p hp (by rw [hi, e])
    rw [Bool.eq_iff_iff, inWin_kAt_iff hks (by omega) hkN hiN hi,
      inWin_kAt_iff hks (by omega) (by omega) hiN hi]
    omega
  simp only [gridC, capWin, winD, h]

/-- **F3.** For `c` before `u` in position: `C_{c++u}(a,b] = min(τ, max_{a ≤ m ≤ b}
[C_c(a,m] + C_u(m,b]])`, with `m` over grid indices. -/
theorem gridC_product (τ : ℕ) {c u : List Pt} (hcu : (c ++ u).Pairwise (fun x y => x.1 < y.1))
    {ks : List Key} (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ c ++ u, key p ∈ ks)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ks.length) :
    gridC τ (c ++ u) ks a b =
      min ((Finset.Icc a b).sup (fun m => gridC τ c ks a m + gridC τ u ks m b)) τ := by
  apply le_antisymm
  · obtain ⟨m, ham, hmb, hm, hW⟩ := split_win_le c u (kAt ks a) (kAt ks b)
      ((kAt_le_iff hks (by omega) hb).2 hab)
    obtain ⟨i, hiN, hia, hib, rfl⟩ : ∃ i, i ≤ ks.length ∧ a ≤ i ∧ i ≤ b ∧ m = kAt ks i := by
      rcases hm with rfl | ⟨x, hx, rfl⟩
      · exact ⟨a, by omega, le_rfl, hab, rfl⟩
      · obtain ⟨i, _, hiN, hi⟩ := exists_kAt (hsub x (List.mem_append_left _ hx))
        rw [hi] at ham hmb
        exact ⟨i, hiN, (kAt_le_iff hks (by omega) hiN).1 ham, (kAt_le_iff hks hiN hb).1 hmb, hi⟩
    have hsup := Finset.le_sup (f := fun m => gridC τ c ks a m + gridC τ u ks m b)
      (Finset.mem_Icc.2 ⟨hia, hib⟩)
    rw [gridC_eq, gridC_eq] at hsup
    rw [gridC_eq]
    omega
  · rcases le_total τ (winD (c ++ u) (kAt ks a) (kAt ks b)) with hτ | hτ
    · rw [gridC_eq]; omega
    · have : (Finset.Icc a b).sup (fun m => gridC τ c ks a m + gridC τ u ks m b) ≤
          winD (c ++ u) (kAt ks a) (kAt ks b) := by
        refine Finset.sup_le fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have := glue_win_le c u hcu (kAt ks a) (kAt ks m) (kAt ks b)
          ((kAt_le_iff hks (by omega) (by omega)).2 hm.1) ((kAt_le_iff hks (by omega) hb).2 hm.2)
        rw [gridC_eq, gridC_eq]
        omega
      rw [gridC_eq]; omega

/-- F3 split at a cut `K` with `a ≤ K ≤ b`: the two halves are the left sides of Theorem Z′
and Theorem Z. -/
theorem gridC_split (τ : ℕ) {c u : List Pt} (hcu : (c ++ u).Pairwise (fun x y => x.1 < y.1))
    {ks : List Key} (hks : ks.Pairwise (· < ·)) (hsub : ∀ p ∈ c ++ u, key p ∈ ks)
    {a K b : ℕ} (haK : a ≤ K) (hKb : K ≤ b) (hb : b ≤ ks.length) :
    gridC τ (c ++ u) ks a b =
      min (max ((Finset.Icc a K).sup (fun m => gridC τ c ks a m + gridC τ u ks m b))
               ((Finset.Icc K b).sup (fun m => gridC τ c ks a m + gridC τ u ks m b))) τ := by
  have hI : Finset.Icc a b = Finset.Icc a K ∪ Finset.Icc K b := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [gridC_product τ hcu hks hsub (haK.trans hKb) hb, hI, Finset.sup_union]

end RangeLIS
