import RangeLIS.TreeAlgNodeVal

/-!
# One node of a phase

`nodeStep_spec`: from stores of the kernels of a node before the phase (`Cold`) and of its two children after it (`Cc`,
`Cu`), `nodeStep` (`TreeAlgDefs.lean`) makes a store of the kernel of the node after the phase (`Cnew`), in at most
`cNode (q + 1) lgn n ^ 3` steps, if all windows of the four matrices are at most `q`.

The parts are in `TreeAlgNodeSide.lean` (LOCATE, the index of one side), `TreeAlgNodeCols.lean` (the reported
columns), `TreeAlgNodeWin.lean` (the windows after the phase), `TreeAlgNodeRows.lean` (the searched rows, the unmatched
columns) and `TreeAlgNodeVal.lean` (correctness). Here: the steps (`nodeStep_cost`), as a multiple of the constants of
the store.
-/

namespace RangeLIS.TreeAlg

open Steps SqrtAlg DynLIS

namespace Node

variable {τ n k q : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ} {old c u : KS}

/-- The steps of the two sides. -/
theorem sides_cost (h : NodePhase τ n k Cold Cnew Cc Cu) (hc : KerOf n Cc c) (hu : KerOf n Cu u)
    (qc : ∀ a b, a ≤ b → b ≤ n → Cc a b ≤ q) (qu : ∀ a b, a ≤ b → b ≤ n → Cu a b ≤ q) :
    (mkSide n (k - 1) (win n u) (colsLow n (k - 1) c).val).cost ≤ (2 * cWin + 24) * (q + 1) * lgn n ^ 3 ∧
      (mkSide n (n - (k - 1)) (fun a b => win n c (n - b) (n - a)) (colsUp n (k - 1) u).val).cost ≤
        (2 * cWin + 24) * (q + 1) * lgn n ^ 3 := by
  have hk := h.hkN
  have c1 := colsLow_isCols (K := k - 1) h.hc hc (by omega)
  have c2 := colsUp_isCols (K := k - 1) h.hu hu (by omega)
  exact ⟨mkSide_cost (fun _ _ => win_val h.hu hu) (fun a _ hb => (win_spec h.hu hu hb a).2) c1
      (isCols_length_le h.hc c1 (by omega) qc),
    mkSide_cost (win_rev h.hc hc).1 (win_rev h.hc hc).2 c2
      (isCols_length_le (krev_kwin h.hu) c2 (by omega) fun a b _ _ => qu _ _ (by omega) (by omega))⟩

/-- The steps of the row searches and of the test of the columns. -/
theorem searches_cost (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) (qo : ∀ a b, a ≤ b → b ≤ n → Cold a b ≤ q) :
    (newRows n k (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u)
      ((rowsS (kPhi Cold n) k).map (fun s => (s, optD (kPhi Cold n) s)))
        old.pts).cost ≤
      (q + 1) * (lgn n * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + cMove * lgn n ^ 2 + 2) + 1 ∧
    (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).cost ≤
      (2 * q + 2) * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + 1 := by
  have hk1 := h.hk1
  have hk := h.hkN
  have hw : ∀ a b, b ≤ n → (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u
    a b).cost ≤ (2 * cWin + 14) * lgn n ^ 2 :=
    fun a _ hb => newWin_cost h ho hc hu a hb
  have hl : (rowsS (kPhi Cold n) k).length ≤ q + 1 := by
    rw [rowsS, List.length_cons, xrows_length h.hold (by omega)]
    exact Nat.succ_le_succ (qo _ _ (by omega) (by omega))
  exact ⟨(newRows_cost h.hnew (fun _ _ => newWin_val h ho hc hu) hw hk _ _ _ (rowsS_nodup _ hk1) (rowsS_new h) ho.pts
      fun s _ _ => kPhi_le_succ _ _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1),
    (newUnm_cost hw _ (cand_le hk)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (cand_length h.hold ho hk1 hk qo).2) 1)⟩

/-- The unmatched columns after the phase: at most `q`, and sorted in `4 q lgn n + 1` steps. -/
theorem sort_cost (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) (qn : ∀ a b, a ≤ b → b ≤ n → Cnew a b ≤ q) {l : List ℕ}
    (hl : l = (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val) :
    l.length ≤ q ∧ (msort (fun x y => decide (x ≤ y)) l.length l).2 ≤ 4 * (q * lgn n) + 1 := by
  have hker := nodeStep_ker h ho hc hu
  have e := unm_length h.hnew hker
  rw [nodeStep_val h ho hc hu, ← hl] at e
  simp only [msort_length] at e
  have h1 : l.length ≤ q := e ▸ qn 0 n (by omega) le_rfl
  have h2 : l.length ≤ n := by
    rw [e, ← zcols_length h.hnew (Nat.zero_le n)]; exact zcols_length_le _ _ _
  refine ⟨h1, (msort_cost _ _ (Nat.log 2 l.length + 1) l (Nat.lt_pow_succ_log_self (by norm_num) _).le).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (log_lt_lgn (by omega)))) 1

/-- Lower powers of `lgn n` against the third, `q + 1` times each. -/
theorem lgn_cube_mul (n q : ℕ) : 8 * (q + 1) ≤ (q + 1) * lgn n ^ 3 ∧ 4 * ((q + 1) * lgn n) ≤ (q + 1) * lgn n ^ 3 ∧
    2 * ((q + 1) * lgn n ^ 2) ≤ (q + 1) * lgn n ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := lgn_cube n
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  · rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h2
  · rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h3

/-- The sum of the bounds of the parts. -/
theorem node_arith {n q x y s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : ℕ}
    (a1 : s1 ≤ (cCross + 2) * (q + 1) * lgn n ^ 2) (a2 : s2 ≤ (cCross + 2) * (q + 1) * lgn n ^ 2)
    (a3 : s3 ≤ (2 * cWin + 24) * (q + 1) * lgn n ^ 3) (a4 : s4 ≤ (2 * cWin + 24) * (q + 1) * lgn n ^ 3)
    (a5 : s5 ≤ 2 * lgn n) (a6 : s6 ≤ cCross * (q + 1) * lgn n ^ 2)
    (a7 : s7 ≤ (q + 1) * (lgn n * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + cMove * lgn n ^ 2 + 2) + 1)
    (a8 : s8 ≤ (2 * q + 2) * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + 1) (a9 : s9 ≤ q)
    (a10 : s10 ≤ 4 * (q * lgn n) + 1) (hx : x ≤ q) (hy : x + 1 + y ≤ 2 * q + 1) :
    s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + 4 * x + y + 7 ≤
      (12 * cWin + 2 * cCross + cMove + 110) * (q + 1) * lgn n ^ 3 := by
  obtain ⟨p0, p1, p2⟩ := lgn_cube_mul n q
  have w2 := Nat.mul_le_mul_left cWin p2
  have c2 := Nat.mul_le_mul_left cCross p2
  have m2 := Nat.mul_le_mul_left cMove p2
  have l1 : lgn n ≤ (q + 1) * lgn n := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
  have l2 : q * lgn n ≤ (q + 1) * lgn n := Nat.mul_le_mul_right _ (Nat.le_succ q)
  rw [show (cCross + 2) * (q + 1) * lgn n ^ 2 = cCross * ((q + 1) * lgn n ^ 2) + 2 * ((q + 1) * lgn n ^ 2) by ring]
    at a1 a2
  rw [show (2 * cWin + 24) * (q + 1) * lgn n ^ 3 =
    2 * (cWin * ((q + 1) * lgn n ^ 3)) + 24 * ((q + 1) * lgn n ^ 3) by ring] at a3 a4
  rw [Nat.mul_assoc] at a6
  rw [show (q + 1) * (lgn n * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + cMove * lgn n ^ 2 + 2) + 1 =
    4 * (cWin * ((q + 1) * lgn n ^ 3)) + 28 * ((q + 1) * lgn n ^ 3) + (q + 1) * lgn n + cMove * ((q + 1) * lgn n ^ 2) +
      2 * (q + 1) + 1 by ring] at a7
  rw [show (2 * q + 2) * (2 * ((2 * cWin + 14) * lgn n ^ 2) + 1) + 1 =
    8 * (cWin * ((q + 1) * lgn n ^ 2)) + 56 * ((q + 1) * lgn n ^ 2) + 2 * (q + 1) + 1 by ring] at a8
  rw [show (12 * cWin + 2 * cCross + cMove + 110) * (q + 1) * lgn n ^ 3 =
    12 * (cWin * ((q + 1) * lgn n ^ 3)) + 2 * (cCross * ((q + 1) * lgn n ^ 3)) + cMove * ((q + 1) * lgn n ^ 3) +
      110 * ((q + 1) * lgn n ^ 3) by ring]
  rw [Nat.mul_left_comm] at w2 c2 m2
  generalize cWin * ((q + 1) * lgn n ^ 3) = W3 at *
  generalize cWin * ((q + 1) * lgn n ^ 2) = W2 at *
  generalize cCross * ((q + 1) * lgn n ^ 3) = X3 at *
  generalize cCross * ((q + 1) * lgn n ^ 2) = X2 at *
  generalize cMove * ((q + 1) * lgn n ^ 3) = M3 at *
  generalize cMove * ((q + 1) * lgn n ^ 2) = M2 at *
  generalize (q + 1) * lgn n ^ 3 = P3 at *
  generalize (q + 1) * lgn n ^ 2 = P2 at *
  generalize (q + 1) * lgn n = P1 at *
  generalize q * lgn n = P0 at *
  omega

/-- **The steps of one node.** -/
theorem nodeStep_cost (h : NodePhase τ n k Cold Cnew Cc Cu) (ho : KerOf n Cold old) (hc : KerOf n Cc c)
    (hu : KerOf n Cu u) (qo : ∀ a b, a ≤ b → b ≤ n → Cold a b ≤ q) (qn : ∀ a b, a ≤ b → b ≤ n → Cnew a b ≤ q)
    (qc : ∀ a b, a ≤ b → b ≤ n → Cc a b ≤ q) (qu : ∀ a b, a ≤ b → b ≤ n → Cu a b ≤ q) :
    (nodeStep τ n k old c u).cost ≤ (12 * cWin + 2 * cCross + cMove + 110) * (q + 1) * lgn n ^ 3 := by
  have hk1 := h.hk1
  have hk := h.hkN
  have hx : (xrows (kPhi Cold n) (k - 1)).length ≤ q := by
    rw [xrows_length h.hold (by omega)]; exact qo _ _ (by omega) (by omega)
  have a1 := colsLow_cost (K := k - 1) h.hc hc (by omega) qc
  have a2 := colsUp_cost (K := k - 1) h.hu hu (by omega) qu
  obtain ⟨a3, a4⟩ := sides_cost h hc hu qc qu
  obtain ⟨g1, a5⟩ := getX_spec ho.pts hk1 hk
  obtain ⟨x1, a6⟩ := cross_store ho (show k - 1 ≤ n by omega)
  obtain ⟨a7, a8⟩ := searches_cost h ho hc hu qo
  obtain ⟨a9, a10⟩ := sort_cost h ho hc hu qn rfl
  have a11 := (cand_length h.hold ho hk1 hk qo).1
  have a6' : (crossX (n + 2) (k - 1) old.pts 1 n []).cost ≤ cCross * (q + 1) * lgn n ^ 2 :=
    a6.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have e2 := optD_getD (Cold := Cold) hk
  have eU : (xrows (kPhi Cold n) (k - 1)).length + 1 + old.unm.length ≤ 2 * q + 1 := by
    rw [List.length_append, List.length_map, rowsS, List.length_cons] at a11; exact a11
  simp only [nodeStep, cost_bind, cost_tick, cost_pure, val_mapL, cost_mapL, val_appendL, cost_appendL, val_filterL,
    cost_filterL, val_lenL, cost_lenL, cost_ofPair, sideI_val h hc hu, sideJ_val h hc hu, x1, g1]
  rw [← optD, rowsS_list, e2, List.map_map]
  simp only [List.length_map, List.length_append, List.length_cons]
  change 1 + (_ + (_ + (_ + (_ + (_ + (_ + (_ +
    ((newRows n k (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) _ old.pts).cost + (_ + (_ +
    (_ + ((newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).cost +
    ((newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val.length + 1 +
    ((msort (fun x y => decide (x ≤ y))
      (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u) (cand n k (kPhi Cold n) old.unm)).val.length
      (newUnm (newWin τ n k (idxI n k Cc Cu) (idxJ n k Cc Cu) old c u)
        (cand n k (kPhi Cold n) old.unm)).val).2 + 0)))))))))))))) ≤ _
  refine le_trans ?_ (node_arith (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6') (a7 := a7)
    (a8 := a8) (a9 := a9) (a10 := a10) (x := (xrows (kPhi Cold n) (k - 1)).length) (y := old.unm.length) hx eU)
  omega

end Node

/-- **One node of a phase.** `q` bounds the windows of the four matrices; `q = τ` and `q = n` are both possible. -/
theorem nodeStep_spec {τ n k q : ℕ} {Cold Cnew Cc Cu : ℕ → ℕ → ℕ} {old c u : KS} (h : NodePhase τ n k Cold Cnew Cc Cu)
    (ho : KerOf n Cold old) (hc : KerOf n Cc c) (hu : KerOf n Cu u)
    (qo : ∀ a b, a ≤ b → b ≤ n → Cold a b ≤ q) (qn : ∀ a b, a ≤ b → b ≤ n → Cnew a b ≤ q)
    (qc : ∀ a b, a ≤ b → b ≤ n → Cc a b ≤ q) (qu : ∀ a b, a ≤ b → b ≤ n → Cu a b ≤ q) :
    KerOf n Cnew (nodeStep τ n k old c u).val ∧
      (nodeStep τ n k old c u).cost ≤ cNode * (q + 1) * lgn n ^ 3 :=
  ⟨Node.nodeStep_ker h ho hc hu, (Node.nodeStep_cost h ho hc hu qo qn qc qu).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩

end RangeLIS.TreeAlg
