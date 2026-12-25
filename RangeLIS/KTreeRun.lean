import RangeLIS.KTreeDefs
import RangeLIS.NodeTree

/-!
# R4: the capped kernel tree stays true over a run of assignments

Definitions in `RangeLIS/KTreeDefs.lean`. Each assignment is a delete phase and an insert phase
(`kStep`), each a `treeUpdate`; `tree_update_correct` and `tree_cost_le` (`NodeTree.lean`) give
one phase. The key universe `ks` is fixed for the run and contains the keys of every array the
run passes through.
-/

namespace RangeLIS

/-! ### Helpers: slots, single positions, the shape of `posTree` -/

theorem kt_mem_pts {a : Arr} {l r : ℕ} {p : Pt} :
    p ∈ pts a l r ↔ l ≤ p.1 ∧ p.1 ≤ r ∧ get a p.1 = some p.2 := by
  obtain ⟨i, v⟩ := p
  simp only [pts, List.mem_filterMap, List.mem_range', Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨k, hk, rfl⟩, u, hu, rfl, rfl⟩
    refine ⟨by simp, by simp; omega, by simpa using hu⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨i, ⟨i - l, by omega, by simp; omega⟩, v, h3, rfl, rfl⟩

theorem kt_pts_congr {a b : Arr} (h : ∀ i, get a i = get b i) (l r : ℕ) : pts a l r = pts b l r := by
  simp only [pts, h]

theorem kt_pts_self (a : Arr) (i : ℕ) :
    pts a i i = match get a i with | some v => [(i, v)] | none => [] := by
  have e : i + 1 - i = 1 := by omega
  simp only [pts, e, List.range'_one, List.filterMap_cons, List.filterMap_nil]
  rcases get a i with _ | v <;> rfl

theorem kt_get_set_ne (a : Arr) {x i : ℕ} (o : Option ℤ) (h : i ≠ x) :
    get (a.set x o) i = get a i := by
  simp [get, List.getElem?_set_ne (Ne.symm h)]

theorem kt_get_set_self (a : Arr) {x : ℕ} (o : Option ℤ) (h : x < a.length) :
    get (a.set x o) x = o := by
  simp [get, h]

theorem kt_posTree_congr {A B : Arr} (h : ∀ i, get A i = get B i) :
    ∀ len lo, posTree A lo len = posTree B lo len := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    conv_lhs => rw [posTree]
    conv_rhs => rw [posTree]
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceDIte]; rw [kt_pts_congr h]
    · simp only [h1, ↓reduceDIte]; rw [ih (len / 2) (by omega), ih (len - len / 2) (by omega)]

/-- Two arrays whose single positions agree off the key `kk` give a phase. -/
theorem kt_posTree_phase {A B : Arr} {kk : WithBot Key}
    (h : ∀ i, (pts A i i).filter (fun p => (key p : WithBot Key) ≠ kk) =
      (pts B i i).filter (fun p => (key p : WithBot Key) ≠ kk)) :
    ∀ len lo, PTree.Phase kk (posTree A lo len) (posTree B lo len) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo
    conv_lhs => rw [posTree]
    conv_rhs => rw [posTree]
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : len = 0
      · simp only [h2, ↓reduceIte, PTree.Phase]
      · simp only [h2, ↓reduceIte, PTree.Phase]; exact h lo
    · simp only [h1, ↓reduceDIte]
      exact ⟨ih (len / 2) (by omega) lo, ih (len - len / 2) (by omega) _⟩

/-- The position tree holds exactly the points of its range. -/
theorem posTree_pts (A : Arr) (lo len : ℕ) (h : 0 < len) :
    (posTree A lo len).pts = pts A lo (lo + len - 1) := by
  induction len using Nat.strong_induction_on generalizing lo with
  | _ len ih =>
    rw [posTree]
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceDIte]
      have e : len = 1 := by omega
      subst e
      simp [PTree.pts]
    · simp only [h1, ↓reduceDIte]
      simp only [PTree.pts]
      rw [ih (len / 2) (by omega) lo (by omega), ih (len - len / 2) (by omega) _ (by omega)]
      have e1 : lo + len / 2 = (lo + len / 2 - 1) + 1 := by omega
      have e2 : lo + len / 2 + (len - len / 2) - 1 = lo + len - 1 := by omega
      rw [e2]
      conv_lhs => rw [e1]
      exact pts_append A lo _ _ (by omega) (by omega)

/-- The position tree has depth `⌈log₂ len⌉`. -/
theorem posTree_depth (A : Arr) (lo len : ℕ) : (posTree A lo len).depth ≤ Nat.clog 2 len := by
  induction len using Nat.strong_induction_on generalizing lo with
  | _ len ih =>
    rw [posTree]
    by_cases h1 : len ≤ 1
    · simp only [h1, ↓reduceDIte]; simp [PTree.depth]
    · simp only [h1, ↓reduceDIte]
      simp only [PTree.depth]
      have hc : Nat.clog 2 len = Nat.clog 2 ((len + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      have e : (len + 2 - 1) / 2 = len - len / 2 := by omega
      rw [e] at hc
      have ha := ih (len / 2) (by omega) lo
      have hb := ih (len - len / 2) (by omega) (lo + len / 2)
      have hm := Nat.clog_mono_right 2 (show len / 2 ≤ len - len / 2 by omega)
      omega

/-- `kBuild` stores the true kernels. -/
theorem kBuild_true (τ : ℕ) (ks : List Key) (t : PTree) : KTrue τ ks t (kBuild τ ks t) := by
  induction t with
  | leaf l => intro i _ _; exact ⟨rfl, rfl⟩
  | node a b iha ihb => exact ⟨fun i _ _ => ⟨rfl, rfl⟩, iha, ihb⟩

/-! ### One phase, and one assignment -/

theorem kt_kAt_keyIdx {ks : List Key} {kk : Key} (h : kk ∈ ks) :
    kAt ks (keyIdx ks kk) = (kk : WithBot Key) := by
  simp [kAt, keyIdx, List.getElem?_idxOf h]
  rfl

/-- An array with nothing at `x` has no point of key `(v, −x)`. -/
theorem kt_noKey {C : Arr} {x : ℕ} {v : ℤ} (h : get C x = none) (l r : ℕ) :
    ∀ p ∈ pts C l r, (key p : WithBot Key) ≠ (key (x, v) : WithBot Key) := by
  intro p hp he
  have e := key_inj (WithBot.coe_inj.1 he)
  have := (kt_mem_pts.1 hp).2.2
  rw [e] at this
  simp [h] at this

theorem kt_mem_set_none {A : Arr} {x l r : ℕ} {p : Pt} (hx : x < A.length)
    (hp : p ∈ pts (A.set x none) l r) : p ∈ pts A l r := by
  obtain ⟨h1, h2, h3⟩ := kt_mem_pts.1 hp
  refine kt_mem_pts.2 ⟨h1, h2, ?_⟩
  by_cases hi : p.1 = x
  · rw [hi, kt_get_set_self _ _ hx] at h3; exact absurd h3 (by simp)
  · rwa [kt_get_set_ne _ _ hi] at h3

/-- **One phase** at position `x` with value `v`: `A` and `B` agree off `x`, at `x` each holds
`v` or nothing, and one of them holds nothing. -/
theorem kt_phase (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A B : Arr} {n x : ℕ}
    {v : ℤ} (hn : 0 < n)
    (hAk : ∀ p ∈ pts A 0 (n - 1), key p ∈ ks) (hBk : ∀ p ∈ pts B 0 (n - 1), key p ∈ ks)
    (hv : key (x, v) ∈ ks) (hoff : ∀ i, i ≠ x → get A i = get B i)
    (hAx : get A x = none ∨ get A x = some v) (hBx : get B x = none ∨ get B x = some v)
    (habs : get A x = none ∨ get B x = none)
    {st : STree} (hst : KTrue τ ks (posTree A 0 n) st) :
    KTrue τ ks (posTree B 0 n)
        (treeUpdate τ ks (keyIdx ks (key (x, v))) (posTree A 0 n) (posTree B 0 n) st) ∧
      treeCost τ ks (keyIdx ks (key (x, v))) (posTree A 0 n) (posTree B 0 n) st ≤
        (Nat.clog 2 n + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1)) := by
  have hkAt := kt_kAt_keyIdx hv
  have hk1 : 1 ≤ keyIdx ks (key (x, v)) := by simp [keyIdx]
  have hkN : keyIdx ks (key (x, v)) ≤ ks.length := by
    have := List.idxOf_lt_length_of_mem hv
    simp only [keyIdx]; omega
  have hpA : (posTree A 0 n).pts = pts A 0 (n - 1) := by rw [posTree_pts A 0 n hn, Nat.zero_add]
  have hpB : (posTree B 0 n).pts = pts B 0 (n - 1) := by rw [posTree_pts B 0 n hn, Nat.zero_add]
  have hph : PTree.Phase (kAt ks (keyIdx ks (key (x, v)))) (posTree A 0 n) (posTree B 0 n) := by
    rw [hkAt]
    apply kt_posTree_phase
    intro i
    rw [kt_pts_self, kt_pts_self]
    by_cases hi : i = x
    · subst hi
      rcases hAx with h | h <;> rcases hBx with h' | h' <;> simp [h, h']
    · rw [hoff i hi]
  have habs' : (∀ p ∈ (posTree A 0 n).pts,
        (key p : WithBot Key) ≠ kAt ks (keyIdx ks (key (x, v)))) ∨
      (∀ p ∈ (posTree B 0 n).pts, (key p : WithBot Key) ≠ kAt ks (keyIdx ks (key (x, v)))) := by
    rw [hkAt, hpA, hpB]
    exact habs.imp (fun h => kt_noKey h _ _) (fun h => kt_noKey h _ _)
  have hold := hpA ▸ pts_pairwise A 0 (n - 1)
  have hnew := hpB ▸ pts_pairwise B 0 (n - 1)
  have hsub : ∀ p ∈ (posTree A 0 n).pts, key p ∈ ks := hpA ▸ hAk
  have hsub' : ∀ p ∈ (posTree B 0 n).pts, key p ∈ ks := hpB ▸ hBk
  refine ⟨tree_update_correct τ hks hold hnew hsub hsub' hk1 hkN hph habs' hst, ?_⟩
  refine (tree_cost_le τ hks hold hnew hsub hsub' hk1 hkN hph habs' hst).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (posTree_depth A 0 n) 1)

/-- One assignment: correctness and cost together. -/
theorem kt_step (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    {op : ℕ × Option ℤ} {st : STree}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks)
    (hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks)
    (hst : KTrue τ ks (posTree A 0 A.length) st) :
    KTrue τ ks (posTree (A.set op.1 op.2) 0 A.length) (kStep τ ks A op st) ∧
      kStepCost τ ks A op st ≤
        2 * ((Nat.clog 2 A.length + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1))) := by
  obtain ⟨x, y⟩ := op
  simp only at hA'
  simp only [kStep, kStepCost]
  by_cases hx : x < A.length
  swap
  · simp only [hx, ite_false]
    rw [List.set_eq_of_length_le (by omega)]
    exact ⟨hst, Nat.zero_le _⟩
  simp only [hx, ite_true]
  have hn : 0 < A.length := by omega
  have hsub1 : ∀ p ∈ pts (A.set x none) 0 (A.length - 1), key p ∈ ks :=
    fun p hp => hA p (kt_mem_set_none hx hp)
  have hoff : ∀ (o o' : Option ℤ) i, i ≠ x → get (A.set x o) i = get (A.set x o') i :=
    fun o o' i hi => by rw [kt_get_set_ne _ _ hi, kt_get_set_ne _ _ hi]
  have hoff0 : ∀ i, i ≠ x → get A i = get (A.set x none) i :=
    fun i hi => (kt_get_set_ne _ _ hi).symm
  have hx1 : get (A.set x none) x = none := kt_get_set_self _ _ hx
  cases hgx : get A x with
  | none =>
    have e : posTree (A.set x none) 0 A.length = posTree A 0 A.length :=
      kt_posTree_congr (fun i => by
        by_cases hi : i = x
        · rw [hi, hx1, hgx]
        · exact kt_get_set_ne _ _ hi) _ _
    cases y with
    | none => simp only; rw [e]; exact ⟨hst, by omega⟩
    | some w =>
      have hx2 : get (A.set x (some w)) x = some w := kt_get_set_self _ _ hx
      have hw : key (x, w) ∈ ks := hA' (x, w) (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, hx2⟩)
      have h2 := kt_phase τ hks hn hsub1 hA' hw (hoff _ _) (Or.inl hx1) (Or.inr hx2) (Or.inl hx1)
        (st := st) (by rw [e]; exact hst)
      simp only
      exact ⟨h2.1, by omega⟩
  | some v =>
    have hv : key (x, v) ∈ ks := hA (x, v) (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, hgx⟩)
    have h1 := kt_phase τ hks hn hA hsub1 hv hoff0 (Or.inr hgx) (Or.inl hx1) (Or.inr hx1) hst
    cases y with
    | none => simp only; exact ⟨h1.1, by omega⟩
    | some w =>
      have hx2 : get (A.set x (some w)) x = some w := kt_get_set_self _ _ hx
      have hw : key (x, w) ∈ ks := hA' (x, w) (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, hx2⟩)
      have h2 := kt_phase τ hks hn hsub1 hA' hw (hoff _ _) (Or.inl hx1) (Or.inr hx2) (Or.inl hx1)
        h1.1
      simp only
      exact ⟨h2.1, by omega⟩

/-- **One assignment.** If the stored tree is true for `A` and the universe contains the keys
of `A` and of `A[x] := y`, then after `kStep` it is true for `A[x] := y`. -/
theorem kStep_true (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    {op : ℕ × Option ℤ} {st : STree}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks)
    (hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks)
    (hst : KTrue τ ks (posTree A 0 A.length) st) :
    KTrue τ ks (posTree (A.set op.1 op.2) 0 A.length) (kStep τ ks A op st) := by
  exact (kt_step τ hks hA hA' hst).1

/-- **Cost of one assignment**: at most two phases on a tree of depth `⌈log₂ n⌉`. -/
theorem kStep_cost (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr}
    {op : ℕ × Option ℤ} {st : STree}
    (hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks)
    (hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks)
    (hst : KTrue τ ks (posTree A 0 A.length) st) :
    kStepCost τ ks A op st ≤
      2 * ((Nat.clog 2 A.length + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1))) := by
  exact (kt_step τ hks hA hA' hst).2

/-- **A run.** Starting from a true tree, the stored tree after any run of assignments is true
for the resulting array, if the universe contains the keys of every intermediate array. -/
theorem kRun_true (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (A : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply A (ops.take j)) 0 (A.length - 1), key p ∈ ks)
    {st : STree} (hst : KTrue τ ks (posTree A 0 A.length) st) :
    KTrue τ ks (posTree (opsApply A ops) 0 A.length) (kRun τ ks A ops st) := by
  induction ops generalizing A st with
  | nil => exact hst
  | cons op ops ih =>
    have hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks := hall 0 (Nat.zero_le _)
    have hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks :=
      hall 1 (by simp)
    have hlen : (A.set op.1 op.2).length = A.length := List.length_set ..
    have hall' : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply (A.set op.1 op.2) (ops.take j)) 0
        ((A.set op.1 op.2).length - 1), key p ∈ ks := by
      intro j hj p hp
      rw [hlen] at hp
      have := hall (j + 1) (by simp; omega) p
      rw [List.take_succ_cons] at this
      exact this hp
    have := ih (A.set op.1 op.2) hall' (st := kStep τ ks A op st) (by
      rw [hlen]; exact kStep_true τ hks hA hA' hst)
    rw [hlen] at this
    exact this

end RangeLIS
