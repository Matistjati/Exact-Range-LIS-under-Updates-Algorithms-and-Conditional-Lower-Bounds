import RangeLIS.NlognIndelMade
import RangeLIS.NlognANum

/-!
# Insertions and deletions with rebuilds: arithmetic

Proofs. `m` is the length at the last rebuild and `n` a length between two rebuilds, so each is at most about twice the other.
Then `balLen n ≤ 3 balLen m` (`balLen_two`) and the logarithms differ by at most one (`log_two`). In these terms: the nodes created
by one operation (`stepT_num`) and by preprocessing (`buildT_num`), and the parts that are not shared (`OKI.own`).
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg Tally

theorem log_two {n m : ℕ} (h : n ≤ 2 * m + 2) : Nat.log 2 (n + 2) + 1 ≤ Nat.log 2 (m + 2) + 1 + 1 := by
  have := Nat.log_mono_right (b := 2) (show n + 2 ≤ 2 * (m + 2) by omega)
  rw [log_two_mul] at this; omega

theorem balLen_two {n m : ℕ} (h : n ≤ 2 * m + 2) : balLen n ≤ 3 * balLen m := by
  have h1 := log_two h
  have h2 := lt_sq_balLen m
  have h3 := log_le_balLen m
  have h4 := two_le_L m
  have hB := balLen_pos m
  unfold balLen at *
  generalize Nat.sqrt (m * (Nat.log 2 (m + 2) + 1)) + 1 = B at *
  generalize Nat.log 2 (m + 2) + 1 = L at *
  generalize Nat.log 2 (n + 2) + 1 = L' at *
  refine Nat.succ_le_of_lt (Nat.sqrt_lt.2 ?_)
  have h5 : 2 * (n * L') ≤ 6 * (m * L) + 6 * L := by
    calc 2 * (n * L') = n * (2 * L') := by ring
      _ ≤ (2 * m + 2) * (3 * L) := Nat.mul_le_mul h (by omega)
      _ = _ := by ring
  nlinarith

theorem K_num {n k : ℕ} (h : IsK n k) : (2 * k + 3) * (Nat.log 2 (n + 2) + 1) ≤ 13 * balLen n := by
  have h2 := k_num h
  have h5 := log_le_balLen n
  have hB := balLen_pos n
  calc _ = 2 * (k * (Nat.log 2 (n + 2) + 1)) + 3 * (Nat.log 2 (n + 2) + 1) := by ring
    _ ≤ _ := by omega

/-- **The nodes created by one operation**, for a list of about `m` elements. -/
theorem stepT_num {l : List ℤ} {S : IState} (h : OKI l S) (o : Op) {m : ℕ} (h1 : l.length ≤ 2 * m + 1)
    (h2 : (o.apply l).length ≤ 2 * m + 2) :
    (stepT S o).made ≤ 264000 * (balLen m * (Nat.log 2 (m + 2) + 1)) := by
  have hB := balLen_pos m
  have b1 := balLen_two (h1.trans (Nat.le_succ _))
  have b2 := balLen_two h2
  have q1 := q_num h.good.isK
  have q2 := q_num (stepI_spec h o).1.good.isK
  have hs := stepT_made h o (b := 54 * balLen m) (by omega) (by omega)
  have hL := two_le_L m
  have hK := K_num h.good.isK
  have hBm := balLen_le m
  have hlog : Nat.log 2 (l.length + 1 + 2 * (54 * balLen m) + 1) ≤ Nat.log 2 (m + 2) + 7 := by
    have := Nat.log_mono_right (b := 2) (show l.length + 1 + 2 * (54 * balLen m) + 1 ≤
      (m + 2) * 2 * 2 * 2 * 2 * 2 * 2 * 2 by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega)] at this
    omega
  refine hs.trans ?_
  unfold opM
  have hc : chgE (l.length + 1) ≤ 36 * (Nat.log 2 (l.length + 2) + 1) := by
    have := two_le_L l.length
    unfold chgE
    rw [show l.length + 1 + 1 = l.length + 2 from rfl]; omega
  have hr : replayE (54 * balLen m) (l.length + 1 + 2 * (54 * balLen m)) ≤
      8154 * (balLen m * (Nat.log 2 (m + 2) + 1)) := by
    unfold replayE
    generalize Nat.log 2 (l.length + 1 + 2 * (54 * balLen m) + 1) = g at *
    generalize balLen m = B at *
    generalize hLL : Nat.log 2 (m + 2) + 1 = L at *
    have : B ≤ B * L := Nat.le_mul_of_pos_right _ (by omega)
    have hg : 2 * (3 * (3 * g + 9)) ≤ 99 * L := by omega
    calc _ = 162 * B + 81 * (B * (2 * (3 * (3 * g + 9)))) + 1 := by ring
      _ ≤ 162 * B + 81 * (B * (99 * L)) + 1 := by gcongr
      _ = 8019 * (B * L) + 162 * B + 1 := by ring
      _ ≤ _ := by
        have : 2 * B ≤ B * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hL
        omega
  have hk : (2 * S.k + 3) * (4 * chgE (l.length + 1)) ≤ 5616 * balLen m := by
    calc _ ≤ (2 * S.k + 3) * (4 * (36 * (Nat.log 2 (l.length + 2) + 1))) := by gcongr
      _ = 144 * ((2 * S.k + 3) * (Nat.log 2 (l.length + 2) + 1)) := by ring
      _ ≤ 144 * (13 * (3 * balLen m)) := Nat.mul_le_mul_left _ (hK.trans (Nat.mul_le_mul_left _ b1))
      _ = _ := by ring
  have h6 : 2 * balLen m ≤ balLen m * (Nat.log 2 (m + 2) + 1) := by
    rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hL
  omega

theorem buildI_blocks (l : List ℤ) :
    (buildI l).val.blks.length * qOf (buildI l).val.k ≤ l.length + (qOf (buildI l).val.k - 1) := by
  obtain ⟨k, hk⟩ := isK_exists l.length
  obtain ⟨c1, -⟩ := climbS_spec hk l.length 0 (Nat.zero_le _) (by have := hk.le_n; omega)
  have hq4 := four_le_qOf k
  obtain ⟨-, -, -, h4, -⟩ := chunksS_spec (q := qOf k) (N := l.length) (by omega) l.length .nil l []
    (Nat.le_mul_of_pos_right _ (by omega)) Ordnode.valid_nil rfl le_rfl
  have e1 : (buildI l).val.k = k := c1
  have e2 : (buildI l).val.blks = (chunksS (qOf k) l.length .nil l).val := by
    rw [← (boundS_spec k).1, ← c1]; rfl
  rw [e1, e2]; exact h4

/-- **The nodes created by preprocessing.** -/
theorem buildT_num (l : List ℤ) :
    (buildT l).made ≤ 4032 * ((l.length + 1) * (Nat.log 2 (l.length + 2) + 1)) := by
  refine (buildT_made l).trans ?_
  have h1 := buildI_blocks l
  have h2 := q_num (buildI_spec l).1.good.isK
  have h3 := balLen_le l.length
  have hq := four_le_qOf (buildI l).val.k
  have hL := two_le_L l.length
  generalize (buildI l).val.blks.length = K at *
  generalize qOf (buildI l).val.k = q at *
  have hlog : Nat.log 2 (l.length + q + 1) ≤ Nat.log 2 (l.length + 2) + 4 := by
    have := Nat.log_mono_right (b := 2) (show l.length + q + 1 ≤ (l.length + 2) * 2 * 2 * 2 * 2 by omega)
    rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)] at this
    omega
  have hr : replayE q (l.length + q) ≤ 112 * (q * (Nat.log 2 (l.length + 2) + 1)) := by
    unfold replayE
    generalize Nat.log 2 (l.length + q + 1) = g at *
    generalize hLL : Nat.log 2 (l.length + 2) + 1 = L at *
    have hg : 3 * (3 * g + 9) ≤ 9 * L + 54 := by omega
    calc _ ≤ 3 * (q + q * (9 * L + 54)) + 1 := by gcongr
      _ = 27 * (q * L) + 165 * q + 1 := by ring
      _ ≤ _ := by
        have : 2 * q ≤ q * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hL
        omega
  calc _ ≤ K * (4 * (112 * (q * (Nat.log 2 (l.length + 2) + 1)))) := by gcongr
    _ = 448 * (K * q * (Nat.log 2 (l.length + 2) + 1)) := by ring
    _ ≤ 448 * (9 * (l.length + 1) * (Nat.log 2 (l.length + 2) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

/-! ### The parts that are not shared -/

theorem Blk.own_le {L : List ℤ} {B : Blk} (h : BlkOK L B) {n : ℕ} (h0 : B.vals.length ≤ n) :
    B.own ≤ 19 * (B.vals.length * (Nat.log 2 (n + 2) + 1)) + 9 := by
  have h1 := mkWin_cells (B.vals.map some).toArray 0 B.vals.length
  have h2 : cellsOpt QTree.cells B.tr ≤ 2 * B.vals.length + 1 := by
    have ho := h.tr
    cases ht : B.tr with
    | none => simp [cellsOpt]
    | some t =>
      rw [ht] at ho
      have h5 := ho.2.2.1
      have h6 := qcells_eq t
      have h7 : t.toP.leaves.length ≤ B.vals.length := by
        rw [h5, List.length_map, Finset.length_sort]
        exact Finset.card_image_le.trans (List.toFinset_card_le _)
      simp only [cellsOpt]; omega
  have h3 : cellsO B.bt ≤ 2 * B.vals.length + 1 := by
    rw [cellsO_eq h.btv.sz, DynLIS.size_eq_card h.btv, h.bts]
    have := List.toFinset_card_le B.vals
    omega
  have h5 : 13 * B.vals.length * (Nat.log 2 B.vals.length + 1) ≤ 13 * (B.vals.length * (Nat.log 2 (n + 2) + 1)) := by
    rw [Nat.mul_assoc]
    have := Nat.log_mono_right (b := 2) (show B.vals.length ≤ n + 2 by omega)
    gcongr
  have h6 : B.vals.length ≤ B.vals.length * (Nat.log 2 (n + 2) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold Blk.own
  rw [h.nd]
  change 1 + B.vals.length + (1 + (nodeOf B.vals).cells) + _ + _ ≤ _
  change (nodeOf B.vals).cells ≤ _ at h1
  omega

theorem own_blks {n : ℕ} : ∀ (Bs : List Blk) (L : List ℤ), BlksOK L Bs → (valsOf Bs).length ≤ n →
    (Bs.map Blk.own).sum ≤ 19 * ((valsOf Bs).length * (Nat.log 2 (n + 2) + 1)) + Bs.length * 9
  | [], _, _, _ => by simp
  | B :: Bs, L, h, hl => by
    rw [valsOf_cons, List.length_append] at hl ⊢
    have h1 := Blk.own_le h.1 (n := n) (by omega)
    have h2 := own_blks (n := n) Bs _ h.2 (by omega)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, add_one_mul]
    omega

/-- **The parts that are not shared**, in every state. -/
theorem OKI.own {l : List ℤ} {S : IState} (h : OKI l S) :
    S.own ≤ 35 * ((l.length + 1) * (Nat.log 2 (l.length + 2) + 1)) := by
  have h1 := own_blks (n := l.length) S.blks [] h.ok (by rw [h.vals])
  rw [h.vals] at h1
  have h2 : cellsO S.wk ≤ 2 * l.length + 1 := by
    rw [cellsO_eq h.wv.sz, DynLIS.size_eq_card h.wv, h.ws]
    have := List.toFinset_card_le l
    omega
  have h3 := h.length
  have h6 := h.good.isK.le_n
  have hL := two_le_L l.length
  unfold IState.own
  generalize Nat.log 2 (l.length + 2) + 1 = L at *
  generalize l.length = n at *
  have a2 : 2 * (n + 1) ≤ (n + 1) * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hL
  have a3 : n * L ≤ (n + 1) * L := Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

end RangeLIS.SqrtIndel
