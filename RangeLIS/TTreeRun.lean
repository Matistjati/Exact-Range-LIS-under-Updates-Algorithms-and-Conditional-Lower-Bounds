import RangeLIS.TTreeB

/-!
# Theorem TT over a run: R4's structure on `B` maintains the transposed kernels

Definitions in `RangeLIS/TTreeDefs.lean` (`ttOps`, `ttRun`, `kRunCost`, `ttStepCost`, `ttQuery`).

* `ttArr_ops`: the R4 assignments `ttOps` turn `B = ttArr ks A` into `ttArr ks (A[x] := y)`
  (one assignment of `A` is at most two of `B`: a delete phase at the old key's slot, an insert
  phase at the new key's slot).
* `tt_step`: one assignment keeps every node of R4's tree over `B` true (R4's `kStep_true` on
  `B`) and costs at most `4 (⌈log₂ |ks|⌉ + 1) · 40 (τ + 1) (⌊log₂ (|ksB| + 1)⌋ + 1)` oracle calls
  (R4's `kStep_cost`, twice). **Goal 6.**
* `ttRun_true`: after any run, every node is true (**goal 2**: R4's node-update theorems apply,
  verbatim, through `kRun_true`).
* `tt_query_run`: after any run, `ttQuery` (one count on the root's stored deaths) is
  `min(LIS(A[l..r]), τ)` for every `l` and `r < n` (0 for `l > r`).
-/

namespace RangeLIS

/-! ### Slot-consistent arrays -/

/-- `B` is slot-consistent: its length is `|ks|` and a slot holds only the position of its key. -/
def SlotOK (ks : List Key) (B : Arr) : Prop :=
  B.length = ks.length ∧
    ∀ j p, get B j = some p → ∃ h : j < ks.length, (ofLex ks[j]).2 ≤ 0 ∧ p = -(ofLex ks[j]).2

theorem slotOK_ttArr (ks : List Key) (A : Arr) : SlotOK ks (ttArr ks A) := by
  refine ⟨ttArr_length ks A, fun j p h => ?_⟩
  rw [get_ttArr] at h
  obtain ⟨hj, hp, -, hk⟩ := ttSlot_eq_some h
  refine ⟨hj, ?_, ?_⟩ <;> rw [hk] <;> simp only [key, ofLex_toLex] <;> omega

theorem slotOK_keys {ks ksB : List Key} (hcov : TTCover ks ksB) {B : Arr} (hB : SlotOK ks B) :
    ∀ x ∈ pts B 0 (B.length - 1), key x ∈ ksB := by
  intro x hx
  obtain ⟨hj, h0, hp⟩ := hB.2 x.1 x.2 (kt_mem_pts.1 hx).2.2
  have := hcov x.1 hj h0
  rw [← hp] at this
  exact this

theorem slotOK_set_none {ks : List Key} {B : Arr} (hB : SlotOK ks B) (i : ℕ) :
    SlotOK ks (B.set i none) := by
  refine ⟨by rw [List.length_set]; exact hB.1, fun j p h => ?_⟩
  by_cases hij : j = i
  · subst hij
    by_cases hl : j < B.length
    · rw [kt_get_set_self _ _ hl] at h; simp at h
    · rw [List.set_eq_of_length_le (by omega)] at h; exact hB.2 j p h
  · rw [kt_get_set_ne _ _ hij] at h; exact hB.2 j p h

theorem slotOK_set_some {ks : List Key} {B : Arr} (hB : SlotOK ks B) {x : ℕ} {w : ℤ}
    (hk : key (x, w) ∈ ks) : SlotOK ks (B.set (ks.idxOf (key (x, w))) (some (x : ℤ))) := by
  refine ⟨by rw [List.length_set]; exact hB.1, fun j p h => ?_⟩
  by_cases hij : j = ks.idxOf (key (x, w))
  · subst hij
    have hi := List.idxOf_lt_length_of_mem hk
    rw [kt_get_set_self _ _ (by rw [hB.1]; exact hi)] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨hi, ?_, ?_⟩ <;> rw [List.getElem_idxOf] <;> simp only [key, ofLex_toLex] <;> omega
  · rw [kt_get_set_ne _ _ hij] at h; exact hB.2 j p h

/-! ### One assignment of `A` is at most two of `B` -/

theorem arr_ext {a b : Arr} (hl : a.length = b.length) (h : ∀ j, get a j = get b j) : a = b := by
  refine List.ext_getElem hl fun j h1 h2 => ?_
  have := h j
  simpa [get, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- `ttSlot` at a slot `j` whose key's position is not `x` does not see `A[x]`. -/
theorem ttSlot_set_ne (ks : List Key) (A : Arr) {x j : ℕ} (o : Option ℤ)
    (h : ∀ hj : j < ks.length, (ofLex ks[j]).2 ≤ 0 → (-(ofLex ks[j]).2).toNat ≠ x) :
    ttSlot ks (A.set x o) j = ttSlot ks A j := by
  unfold ttSlot
  rcases Nat.lt_or_ge j ks.length with hj | hj
  · rw [List.getElem?_eq_getElem hj]
    simp only
    by_cases h0 : (ofLex ks[j]).2 ≤ 0
    · rw [kt_get_set_ne _ _ (h hj h0)]
    · simp [h0]
  · rw [List.getElem?_eq_none hj]

/-- `ttSlot` at a slot whose key has position `x`: present iff `A[x]` is that key's value. -/
theorem ttSlot_pos_x (ks : List Key) (A : Arr) {x j : ℕ} (hj : j < ks.length)
    (h0 : (ofLex ks[j]).2 ≤ 0) (hx : (-(ofLex ks[j]).2).toNat = x) :
    ttSlot ks A j = if get A x = some (ofLex ks[j]).1 then some (x : ℤ) else none := by
  unfold ttSlot
  rw [List.getElem?_eq_getElem hj]
  simp only [hx, h0, true_and]
  have : -(ofLex ks[j]).2 = (x : ℤ) := by omega
  rw [this]

theorem key_eq_of_pos {ks : List Key} {j x : ℕ} {v : ℤ} (hj : j < ks.length)
    (h0 : (ofLex ks[j]).2 ≤ 0) (hx : (-(ofLex ks[j]).2).toNat = x) (hv : (ofLex ks[j]).1 = v) :
    ks[j] = key (x, v) := by
  rw [← toLex_ofLex ks[j]]
  unfold key
  congr 1
  ext
  · exact hv
  · simp only; omega

theorem ttArr_set_none {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr} {x : ℕ} {v : ℤ}
    (hx : x < A.length) (hv : get A x = some v) (hk : key (x, v) ∈ ks) :
    (ttArr ks A).set (ks.idxOf (key (x, v))) none = ttArr ks (A.set x none) := by
  have hi := List.idxOf_lt_length_of_mem hk
  refine arr_ext (by simp [ttArr_length]) fun j => ?_
  rw [get_ttArr]
  by_cases hj : j < ks.length
  swap
  · rw [kt_get_set_ne _ _ (by omega), get_ttArr]
    unfold ttSlot; rw [List.getElem?_eq_none (by omega)]
  by_cases hpos : (ofLex ks[j]).2 ≤ 0 ∧ (-(ofLex ks[j]).2).toNat = x
  · rw [ttSlot_pos_x ks _ hj hpos.1 hpos.2, kt_get_set_self _ _ hx]
    simp only [reduceCtorEq, ite_false]
    by_cases hij : j = ks.idxOf (key (x, v))
    · subst hij
      rw [kt_get_set_self _ _ (by rw [ttArr_length]; exact hi)]
    · rw [kt_get_set_ne _ _ hij, get_ttArr, ttSlot_pos_x ks _ hj hpos.1 hpos.2, hv]
      rw [if_neg]
      intro he
      simp only [Option.some.injEq] at he
      apply hij
      rw [← key_eq_of_pos hj hpos.1 hpos.2 he.symm, idxOf_getElem_sorted hks hj]
  · have hne : j ≠ ks.idxOf (key (x, v)) := by
      intro e
      apply hpos
      subst e
      rw [List.getElem_idxOf]
      simp [key]
    rw [kt_get_set_ne _ _ hne, get_ttArr,
      ttSlot_set_ne ks A none (fun _ h0 h1 => hpos ⟨h0, h1⟩)]

theorem ttArr_set_some {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr} {x : ℕ} {w : ℤ}
    (hx : x < A.length) (hn : get A x = none) (hk : key (x, w) ∈ ks) :
    (ttArr ks A).set (ks.idxOf (key (x, w))) (some (x : ℤ)) = ttArr ks (A.set x (some w)) := by
  have hi := List.idxOf_lt_length_of_mem hk
  refine arr_ext (by simp [ttArr_length]) fun j => ?_
  rw [get_ttArr]
  by_cases hj : j < ks.length
  swap
  · rw [kt_get_set_ne _ _ (by omega), get_ttArr]
    unfold ttSlot; rw [List.getElem?_eq_none (by omega)]
  by_cases hpos : (ofLex ks[j]).2 ≤ 0 ∧ (-(ofLex ks[j]).2).toNat = x
  · rw [ttSlot_pos_x ks _ hj hpos.1 hpos.2, kt_get_set_self _ _ hx]
    by_cases hij : j = ks.idxOf (key (x, w))
    · subst hij
      rw [kt_get_set_self _ _ (by rw [ttArr_length]; exact hi), if_pos]
      simp [List.getElem_idxOf, key]
    · rw [kt_get_set_ne _ _ hij, get_ttArr, ttSlot_pos_x ks _ hj hpos.1 hpos.2, hn]
      simp only [reduceCtorEq, ite_false]
      rw [if_neg]
      intro he
      simp only [Option.some.injEq] at he
      apply hij
      rw [← key_eq_of_pos hj hpos.1 hpos.2 he.symm, idxOf_getElem_sorted hks hj]
  · have hne : j ≠ ks.idxOf (key (x, w)) := by
      intro e
      apply hpos
      subst e
      rw [List.getElem_idxOf]
      simp [key]
    rw [kt_get_set_ne _ _ hne, get_ttArr,
      ttSlot_set_ne ks A (some w) (fun _ h0 h1 => hpos ⟨h0, h1⟩)]

/-- The R4 assignments of one assignment of `A` turn `ttArr ks A` into `ttArr ks (A[x] := y)`. -/
theorem ttArr_ops {ks : List Key} (hks : ks.Pairwise (· < ·)) {A : Arr} {op : ℕ × Option ℤ}
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks)
    (hA' : ∀ q ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key q ∈ ks) :
    opsApply (ttArr ks A) (ttOps ks A op) = ttArr ks (A.set op.1 op.2) := by
  obtain ⟨x, y⟩ := op
  simp only at hA'
  unfold ttOps
  by_cases hx : x < A.length
  swap
  · simp only [hx, ite_false]; rw [List.set_eq_of_length_le (by omega)]; rfl
  simp only [hx, ite_true]
  have hlen : (A.set x none).length = A.length := List.length_set ..
  have hmemw : ∀ w, y = some w → key (x, w) ∈ ks := fun w hw => hA' (x, w) (kt_mem_pts.2
    ⟨Nat.zero_le _, by omega, by rw [kt_get_set_self _ _ hx, hw]⟩)
  cases hgx : get A x with
  | some v =>
    have hv : key (x, v) ∈ ks := hA (x, v) (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, hgx⟩)
    have h1 := ttArr_set_none hks hx hgx hv
    cases y with
    | none => simp only [List.nil_append, List.singleton_append, opsApply, List.foldl_cons,
        List.foldl_nil]; exact h1
    | some w =>
      have h2 := ttArr_set_some hks (A := A.set x none) (by omega) (kt_get_set_self _ _ hx)
        (hmemw w rfl)
      rw [List.set_set] at h2
      simp only [List.cons_append, List.nil_append, opsApply, List.foldl_cons, List.foldl_nil]
      rw [h1, h2]
  | none =>
    cases y with
    | none =>
      simp only [List.append_nil, opsApply, List.foldl_nil]
      exact arr_ext (by simp [ttArr_length]) fun j => by
        rw [get_ttArr, get_ttArr]
        by_cases hpos : ∀ hj : j < ks.length, (ofLex ks[j]).2 ≤ 0 → (-(ofLex ks[j]).2).toNat ≠ x
        · rw [ttSlot_set_ne ks A none hpos]
        · push Not at hpos
          obtain ⟨hj, h0, hxj⟩ := hpos
          rw [ttSlot_pos_x ks _ hj h0 hxj, ttSlot_pos_x ks _ hj h0 hxj, kt_get_set_self _ _ hx, hgx]
    | some w =>
      simp only [List.nil_append, opsApply, List.foldl_cons, List.foldl_nil]
      exact ttArr_set_some hks hx hgx (hmemw w rfl)

/-- What an R4 assignment of `ttOps` writes: nothing, or `x` at the slot of a key `(x, w)`. -/
def OpOK (ks : List Key) (o : ℕ × Option ℤ) : Prop :=
  o.2 = none ∨ ∃ x w, key (x, w) ∈ ks ∧ o = (ks.idxOf (key (x, w)), some (x : ℤ))

theorem ttOps_ok {ks : List Key} {A : Arr} {op : ℕ × Option ℤ}
    (hA' : ∀ q ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key q ∈ ks) :
    ∀ o ∈ ttOps ks A op, OpOK ks o := by
  obtain ⟨x, y⟩ := op
  intro o ho
  unfold ttOps at ho
  simp only at ho hA'
  split_ifs at ho with hx
  · rw [List.mem_append] at ho
    rcases ho with ho | ho
    · split at ho
      · simp only [List.mem_singleton] at ho; exact Or.inl (by rw [ho])
      · simp at ho
    · split at ho
      · rename_i _ w
        simp only [List.mem_singleton] at ho
        refine Or.inr ⟨x, w, hA' (x, w) (kt_mem_pts.2 ⟨Nat.zero_le _, by omega, ?_⟩), ho⟩
        rw [kt_get_set_self _ _ hx]
      · simp at ho
  · simp at ho

theorem ttOps_length (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) :
    (ttOps ks A op).length ≤ 2 := by
  obtain ⟨x, y⟩ := op
  unfold ttOps
  split_ifs
  · cases get A x <;> cases y <;> simp
  · simp

theorem slotOK_opsApply {ks : List Key} : ∀ (ops : List (ℕ × Option ℤ)) {B : Arr},
    SlotOK ks B → (∀ o ∈ ops, OpOK ks o) → SlotOK ks (opsApply B ops)
  | [], _, hB, _ => hB
  | o :: ops, B, hB, hok => by
    have h1 : SlotOK ks (B.set o.1 o.2) := by
      rcases hok o (by simp) with h | ⟨x, w, hk, rfl⟩
      · obtain ⟨i, oo⟩ := o; simp only at h ⊢; subst h; exact slotOK_set_none hB i
      · exact slotOK_set_some hB hk
    exact slotOK_opsApply ops h1 fun o' ho' => hok o' (by simp [ho'])

/-- The universe condition of R4's run on `B`, from slot-consistency. -/
theorem tt_hall {ks ksB : List Key} (hcov : TTCover ks ksB) {B : Arr} (hB : SlotOK ks B)
    {ops : List (ℕ × Option ℤ)} (hok : ∀ o ∈ ops, OpOK ks o) :
    ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply B (ops.take j)) 0 (B.length - 1), key p ∈ ksB := by
  intro j _ p hp
  have hB' := slotOK_opsApply (ops.take j) hB fun o ho => hok o (List.mem_of_mem_take ho)
  rw [show B.length = (opsApply B (ops.take j)).length by rw [length_opsApply]] at hp
  exact slotOK_keys hcov hB' p hp

/-- R4's run costs at most `2 (⌈log₂ n⌉ + 1) · 40 (τ + 1) (⌊log₂(N+1)⌋ + 1)` per assignment. -/
theorem kRunCost_le (τ : ℕ) {ks : List Key} (hks : ks.Pairwise (· < ·)) (A : Arr)
    (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply A (ops.take j)) 0 (A.length - 1), key p ∈ ks)
    {st : STree} (hst : KTrue τ ks (posTree A 0 A.length) st) :
    kRunCost τ ks A ops st ≤
      ops.length *
        (2 * ((Nat.clog 2 A.length + 1) * (40 * (τ + 1) * (Nat.log 2 (ks.length + 1) + 1)))) := by
  induction ops generalizing A st with
  | nil => simp [kRunCost]
  | cons op ops ih =>
    have hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks := hall 0 (Nat.zero_le _)
    have hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks := hall 1 (by simp)
    have hlen : (A.set op.1 op.2).length = A.length := List.length_set ..
    have hall' : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply (A.set op.1 op.2) (ops.take j)) 0
        ((A.set op.1 op.2).length - 1), key p ∈ ks := by
      intro j hj p hp
      rw [hlen] at hp
      have := hall (j + 1) (by simp; omega) p
      rw [List.take_succ_cons] at this
      exact this hp
    have h1 := kStep_cost τ hks hA hA' hst
    have h2 := ih (A.set op.1 op.2) hall' (st := kStep τ ks A op st) (by
      rw [hlen]; exact kStep_true τ hks hA hA' hst)
    rw [hlen] at h2
    simp only [kRunCost, List.length_cons]
    nlinarith

/-- **One assignment** (goals 2 and 6): every node of R4's tree over `B` stays true, and the
assignment costs at most `4 (⌈log₂ |ks|⌉ + 1) · 40 (τ + 1) (⌊log₂(|ksB|+1)⌋ + 1)` oracle calls. -/
theorem tt_step (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) {A : Arr} {op : ℕ × Option ℤ}
    {st : STree}
    (hA : ∀ q ∈ pts A 0 (A.length - 1), key q ∈ ks)
    (hA' : ∀ q ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key q ∈ ks)
    (hst : KTrue τ ksB (posTree (ttArr ks A) 0 ks.length) st) :
    KTrue τ ksB (posTree (ttArr ks (A.set op.1 op.2)) 0 ks.length)
        (kRun τ ksB (ttArr ks A) (ttOps ks A op) st) ∧
      ttStepCost τ ks ksB A op st ≤
        4 * ((Nat.clog 2 ks.length + 1) * (40 * (τ + 1) * (Nat.log 2 (ksB.length + 1) + 1))) := by
  have hall := tt_hall hcov (slotOK_ttArr ks A) (ttOps_ok hA')
  rw [ttArr_length] at hall
  have hst' : KTrue τ ksB (posTree (ttArr ks A) 0 (ttArr ks A).length) st := by
    rw [ttArr_length]; exact hst
  have hall2 : ∀ j ≤ (ttOps ks A op).length, ∀ p ∈ pts (opsApply (ttArr ks A)
      ((ttOps ks A op).take j)) 0 ((ttArr ks A).length - 1), key p ∈ ksB := by
    rw [ttArr_length]; exact hall
  refine ⟨?_, ?_⟩
  · have := kRun_true τ hksB (ttArr ks A) (ttOps ks A op) hall2 hst'
    rw [ttArr_ops hks hA hA', ttArr_length] at this
    exact this
  · have h := kRunCost_le τ hksB (ttArr ks A) (ttOps ks A op) hall2 hst'
    have hl := ttOps_length ks A op
    rw [ttArr_length] at h
    unfold ttStepCost
    calc kRunCost τ ksB (ttArr ks A) (ttOps ks A op) st ≤ _ := h
      _ ≤ 2 * (2 * ((Nat.clog 2 ks.length + 1) *
            (40 * (τ + 1) * (Nat.log 2 (ksB.length + 1) + 1)))) := Nat.mul_le_mul_right _ hl
      _ = _ := by ring

/-- **Goal 2, the run** (`ttRun_true`): starting from a true tree, after any run of assignments
every node of R4's tree over `B` stores its true kernel, if the universe `ks` contains the keys of
every intermediate array. -/
theorem ttRun_true (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (A : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply A (ops.take j)) 0 (A.length - 1), key p ∈ ks)
    {st : STree} (hst : KTrue τ ksB (posTree (ttArr ks A) 0 ks.length) st) :
    KTrue τ ksB (posTree (ttArr ks (opsApply A ops)) 0 ks.length) (ttRun τ ks ksB A ops st) := by
  induction ops generalizing A st with
  | nil => exact hst
  | cons op ops ih =>
    have hA : ∀ p ∈ pts A 0 (A.length - 1), key p ∈ ks := hall 0 (Nat.zero_le _)
    have hA' : ∀ p ∈ pts (A.set op.1 op.2) 0 (A.length - 1), key p ∈ ks := hall 1 (by simp)
    have hlen : (A.set op.1 op.2).length = A.length := List.length_set ..
    have hall' : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply (A.set op.1 op.2) (ops.take j)) 0
        ((A.set op.1 op.2).length - 1), key p ∈ ks := by
      intro j hj p hp
      rw [hlen] at hp
      have := hall (j + 1) (by simp; omega) p
      rw [List.take_succ_cons] at this
      exact this hp
    exact ih (A.set op.1 op.2) hall' (tt_step τ hks hksB hcov hA hA' hst).1

/-! ### The query after a run -/

theorem ktrue_root_phi {τ : ℕ} {ks : List Key} {t : PTree} {st : STree} (h : KTrue τ ks t st)
    {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ ks.length) : st.phi i = kPhi (gridC τ t.pts ks) ks.length i := by
  cases t with
  | leaf l => cases st with
    | leaf p m => exact (h i h1 h2).1
    | node => exact absurd h (by simp [KTrue])
  | node a b => cases st with
    | leaf => exact absurd h (by simp [KTrue])
    | node p m sa sb => exact (h.1 i h1 h2).1

theorem posTree_pts_all (B : Arr) : (posTree B 0 B.length).pts = pts B 0 (B.length - 1) := by
  rcases Nat.eq_zero_or_pos B.length with h | h
  · rw [h, posTree]
    simp only [zero_le, ↓reduceDIte, ↓reduceIte, PTree.pts]
    rw [List.length_eq_zero_iff.1 h]
    rfl
  · rw [posTree_pts B 0 B.length h, Nat.zero_add]

/-- **Theorem TT, the query after any run** (`tt_query_run`): one count on the root's stored
deaths, at the grid indices of the position thresholds, is `min(LIS(A[l..r]), τ)` for every `l`
and every `r < n` (both 0 for `l > r`). -/
theorem tt_query_run (τ : ℕ) {ks ksB : List Key} (hks : ks.Pairwise (· < ·))
    (hksB : ksB.Pairwise (· < ·)) (hcov : TTCover ks ksB) (A : Arr) (ops : List (ℕ × Option ℤ))
    (hall : ∀ j ≤ ops.length, ∀ p ∈ pts (opsApply A (ops.take j)) 0 (A.length - 1), key p ∈ ks)
    {st : STree} (hst : KTrue τ ksB (posTree (ttArr ks A) 0 ks.length) st) (l r : ℕ)
    (hr : r < A.length) :
    ttQuery (ttRun τ ks ksB A ops st) ksB l r = min (rangeLis (opsApply A ops) l r) τ := by
  have hT := ttRun_true τ hks hksB hcov A ops hall hst
  set A' := opsApply A ops
  have hlen : A'.length = A.length := length_opsApply A ops
  have hA' : ∀ q ∈ pts A' 0 (A'.length - 1), key q ∈ ks := by
    rw [hlen]; have := hall ops.length le_rfl; rwa [List.take_length] at this
  have hB := slotOK_ttArr ks A'
  have hT' : KTrue τ ksB (posTree (ttArr ks A') 0 (ttArr ks A').length)
      (ttRun τ ks ksB A ops st) := by rw [ttArr_length]; exact hT
  set C := gridC τ (pts (ttArr ks A') 0 ((ttArr ks A').length - 1)) ksB
  have hC : KWin ksB.length C := gridC_kwin τ (pts_pairwise _ _ _) hksB (slotOK_keys hcov hB)
  have hab : pIdx ksB l ≤ pIdx ksB (r + 1) ∨ r < l := by
    rcases Nat.lt_or_ge r l with h | h
    · exact Or.inr h
    · exact Or.inl (pIdx_mono ksB (by omega))
  have hcnt : ttQuery (ttRun τ ks ksB A ops st) ksB l r = cntC (kPhi C ksB.length) (pIdx ksB l)
      (pIdx ksB (r + 1)) := by
    unfold ttQuery cntC
    congr 1
    refine Finset.filter_congr fun s hs => ?_
    rw [Finset.mem_Ioc] at hs
    rw [ktrue_root_phi hT' (by omega) (hs.2.trans (pIdx_le ksB _)), posTree_pts_all]
  rw [hcnt]
  rcases Nat.lt_or_ge r l with hlr | hlr
  · rw [rangeLis_empty _ hlr]
    unfold cntC
    rw [Finset.Ioc_eq_empty (by have := pIdx_mono ksB (show r + 1 ≤ l by omega); omega)]
    simp
  rw [cntC_kPhi hC (pIdx_mono ksB (by omega)) (pIdx_le ksB _)]
  have := tt_root_kernel τ hks hksB hcov A' hA' hlr (by omega)
  rw [← ttArr_length ks A'] at this
  exact this

end RangeLIS
