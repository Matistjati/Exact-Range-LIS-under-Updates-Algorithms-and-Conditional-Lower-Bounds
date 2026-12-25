import RangeLIS.SqrtIndelStep

/-!
# Insertions and deletions, counted: building a block, the wave, and the change of one block

Proofs. `mkBlk_spec`: a block that is built is right. `waveL_spec`: the wave makes all later blocks right for the new
elements before them, in at most `waveE b N` steps for each. `replaceS_spec`: one block gets or loses one element.
`insB_spec`, `delB_spec`: the same for the block that contains a given position. Everywhere `b` bounds the length of a
block and `N` the number of elements.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-! ### Only the tails before a block matter -/

theorem patience_congr {L L' : List ℤ} (h : patience L = patience L') (M : List ℤ) :
    patience (L ++ M) = patience (L' ++ M) := by
  rw [patience_append, patience_append, h]

theorem BlkOK.congr {L L' : List ℤ} {B : Blk} (h : BlkOK L B) (e : patience L = patience L') : BlkOK L' B :=
  ⟨h.len, h.nd, h.wf, e ▸ h.tr, h.btv, h.bts, h.av, h.as.trans (patience_congr e _)⟩

theorem BlksOK.congr : ∀ {Bs : List Blk} {L L' : List ℤ}, BlksOK L Bs → patience L = patience L' → BlksOK L' Bs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, e => ⟨h.1.congr e, h.2.congr (patience_congr e _)⟩

theorem valsOf_cons (B : Blk) (Bs : List Blk) : valsOf (B :: Bs) = B.vals ++ valsOf Bs := rfl

/-! ### Replaying a block -/

theorem replay_ok {L vs : List ℤ} {T : Ordnode ℤ} (hv : Ordnode.Valid T) (hT : tset T = patience L) (ev : List ℤ)
    {b N : ℕ} (hb : vs.length ≤ b) (hN : (L ++ vs).length ≤ N) :
    Ordnode.Valid (replayS vs T ev).val.1 ∧ tset (replayS vs T ev).val.1 = patience (L ++ vs) ∧
      (replayS vs T ev).cost ≤ 3 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 1 := by
  obtain ⟨h1, -, h3⟩ := replayS_spec vs ⟨T, [], 0, 0⟩ ev
  simp only at h1 h3
  change _ = (treeReplay vs T).t at h1
  change _ ≤ 3 * ((treeReplay vs T).succs + (treeReplay vs T).work) + 1 at h3
  obtain ⟨l1, l2, -, -, -, -, -, l3, l4⟩ := lemma81 vs T hv
  rw [h1]
  refine ⟨l1, by rw [l2, phiFold_eq, hT, patience_append], ?_⟩
  have hs := size_le_of hv hT
  rw [List.length_append] at hN
  have h4 : Nat.log 2 (Ordnode.size T + vs.length + 1) ≤ Nat.log 2 (N + 1) := Nat.log_mono_right (by omega)
  have h5 : (treeReplay vs T).work ≤ b * (3 * (3 * Nat.log 2 (N + 1) + 9)) := l4.trans (by gcongr)
  omega

/-- The steps for building a block. -/
def mkE (b N : ℕ) : ℕ :=
  122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 + 3 * buildBound (cW b) b (3 * Nat.log 2 (N + 1) + 8) +
    3 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 2 * b + 5

theorem mkBlk_spec {L vs : List ℤ} {T : Ordnode ℤ} (hv : Ordnode.Valid T) (hT : tset T = patience L) {b N : ℕ}
    (hb : vs.length ≤ b) (hN : (L ++ vs).length ≤ N) :
    BlkOK L (mkBlk vs T).val ∧ (mkBlk vs T).val.vals = vs ∧ (mkBlk vs T).cost ≤ mkE b N := by
  -- the block as block 2 of a state of `DynLIS`
  set s := ghost L [] vs none none ∅ with hs
  have hblk : blk s 2 = vs := ghost_blk₂ _ _ _ _ _ _
  have hts : s.tails.getD (2 - 1) ∅ = patience L := by
    change patience (L ++ ([] ++ [])) = _; simp
  have hnd := winOK_node vs hb
  obtain ⟨t1, t2, t3, t4⟩ := buildTreeS_sim (nd := some (nodeOf vs)) (s := s) (k := 2) (cM := cW b)
    (by rw [hblk]; exact hnd) [.nil, T]
  obtain ⟨f1, f2, f3⟩ := buildTreeC_fst (cW b) s [.nil, T] 2 hv (hT.trans hts.symm)
  have hok := treeOK_buildTree s 2
  have hsz := size_le_of hv hT
  have t5 := buildTreeC_cost (cW b) s [.nil, T] 2 b (3 * Nat.log 2 (N + 1) + 8) (by rw [hblk]; exact hb)
    (hgt_le_of_size hv (hsz.trans (by rw [List.length_append] at hN; omega)))
  rw [hblk] at t1 t2 t3 t4 f3
  change ∀ t, (buildTreeS (some (nodeOf vs)) vs T).val.1 = some t → _ at t1
  change (buildTreeS (some (nodeOf vs)) vs T).val.1.map _ = _ at t2
  change (buildTreeS (some (nodeOf vs)) vs T).val.2 = _ at t3
  change (buildTreeS (some (nodeOf vs)) vs T).cost ≤ _ at t4
  obtain ⟨r1, r2, r3⟩ := replay_ok hv hT [] hb hN
  have hm := mkWin_cost (vs.map some).toArray 0 hb
  have hval : (mkBlk vs T).val = ⟨vs, vs.length, some (nodeOf vs), (buildTreeS (some (nodeOf vs)) vs T).val.1,
      (buildTreeS (some (nodeOf vs)) vs T).val.2, (replayS vs T []).val.1⟩ := by
    simp only [mkBlk, val_bind, val_mapL, val_toArrayL, val_pure, List.size_toArray, List.length_map]; rfl
  have hcost : (mkBlk vs T).cost = 1 + ((vs.length + 1) + ((vs.length + 1) + ((mkWin (vs.map some).toArray 0 vs.length).cost +
      ((buildTreeS (some (nodeOf vs)) vs T).cost + ((replayS vs T []).cost + 0))))) := by
    simp only [mkBlk, cost_bind, val_mapL, cost_mapL, val_toArrayL, cost_toArrayL, cost_pure, cost_tick, List.size_toArray,
      List.length_map]; rfl
  rw [hval, hcost]
  refine ⟨⟨rfl, rfl, t1, ?_, by rw [t3]; exact f2, by rw [t3]; exact f3, r1, r2⟩, rfl, ?_⟩
  · change TreeOK' vs (patience L) ((buildTreeS (some (nodeOf vs)) vs T).val.1.map QTree.toP)
    rw [t2, f1, ← hts]
    have := hok
    unfold TreeOK at this
    rwa [hblk] at this
  · have h6 : 122 * (vs.length + 1) * (Nat.log 2 b + 1) ^ 2 ≤ 122 * (b + 1) * (Nat.log 2 b + 1) ^ 2 := by gcongr
    unfold mkE
    omega

/-! ### The wave -/

/-- The steps of the wave in one block. -/
def waveE (b N : ℕ) : ℕ := searchE b N + shiftE b + changeE N + 1

/-- The elements before a block, with `y` between `P` and `Q` if `present`. -/
def pre (P Q : List ℤ) (y : ℤ) (present : Bool) : List ℤ := P ++ ((side y present).toList ++ Q)

theorem pre_append (P Q M : List ℤ) (y : ℤ) (p : Bool) : pre P Q y p ++ M = pre P (Q ++ M) y p := by
  simp [pre, List.append_assoc]

theorem pre_true (P Q : List ℤ) (y : ℤ) : pre P Q y true = P ++ y :: Q := rfl
theorem pre_false (P Q : List ℤ) (y : ℤ) : pre P Q y false = P ++ Q := rfl

theorem pre_length (P Q : List ℤ) (y : ℤ) (p : Bool) : (pre P Q y p).length ≤ (P ++ y :: Q).length := by
  cases p <;> simp [pre, side]

theorem pre_ite {P Q : List ℤ} {y : ℤ} (del : Bool) :
    patience (pre P Q y del) = if del then patience (P ++ y :: Q) else patience (P ++ Q) := by cases del <;> rfl

theorem pre_ite' {P Q : List ℤ} {y : ℤ} (del : Bool) :
    patience (pre P Q y !del) = if del then patience (P ++ Q) else patience (P ++ y :: Q) := by cases del <;> rfl

/-- The profile before the next block changes by the pair. -/
theorem pre_shift {P Q : List ℤ} {y : ℤ} {α : ℤ} {β : WithTop ℤ} (del : Bool)
    (h : RelPair (patience (P ++ y :: Q)) (patience (P ++ Q)) α β) (u : ℤ) :
    (((patience (pre P Q y !del)).filter (· ≤ u)).card : ℤ) =
      ((patience (pre P Q y del)).filter (· ≤ u)).card + (if del then -1 else 1) * ind α β u := by
  have := shift_of_relPair del h u
  rw [changeSet_spec del h] at this
  rw [pre_ite', pre_ite]; exact this

theorem waveL_spec {P : List ℤ} {y : ℤ} {del : Bool} {wk : Ordnode ℤ} {b N : ℕ} (hwv : Ordnode.Valid wk)
    (hNw : Ordnode.size wk ≤ N) : ∀ (Bs : List Blk) (Q : List ℤ) (T : Ordnode ℤ) (α : ℤ) (β : WithTop ℤ),
    BlksOK (pre P Q y del) Bs → (∀ B ∈ Bs, B.vals.length ≤ b) →
    Ordnode.Valid T → tset T = patience (pre P Q y del) →
    (∀ v ∈ P ++ y :: Q ++ valsOf Bs, v ∈ tset wk) → (P ++ y :: Q ++ valsOf Bs).length ≤ N →
    RelPair (patience (P ++ y :: Q)) (patience (P ++ Q)) α β →
    let r := waveL del (loW (tset wk)) (topW (tset wk)) wk T α β Bs
    BlksOK (pre P Q y !del) r.val ∧ r.val.map Blk.vals = Bs.map Blk.vals ∧ r.val.map Blk.len = Bs.map Blk.len ∧
      r.cost ≤ Bs.length * waveE b N + 1
  | [], Q, T, α, β, _, _, _, _, _, _, _ => ⟨trivial, rfl, rfl, by simp [waveL]⟩
  | B :: Bs, Q, T, α, β, hB, hb, hTv, hT, hw, hN, hp => by
    intro r
    obtain ⟨hB1, hB2⟩ := hB
    have hbB := hb B List.mem_cons_self
    have hassoc : P ++ y :: Q ++ valsOf (B :: Bs) = P ++ y :: (Q ++ B.vals) ++ valsOf Bs := by
      simp [valsOf_cons, List.append_assoc]
    rw [hassoc] at hw hN
    have hlen : (P ++ y :: Q ++ B.vals).length ≤ N := by
      simp only [List.length_append, List.length_cons] at hN ⊢; omega
    obtain ⟨s1, s2⟩ := wave_step (del := del) hB1 hbB hTv hT hwv (fun v hv => hw v (by
        simp only [List.mem_append, List.mem_cons] at hv ⊢; tauto)) hlen hNw hp
    obtain ⟨t1, t2, t3⟩ := shiftS_spec hB1 hbB del α β (pre_shift del hp)
    have hcons : (B :: Bs).length * waveE b N = Bs.length * waveE b N + waveE b N := by
      rw [List.length_cons, add_one_mul]
    -- the block with its new probe tree
    have hB' : ∀ T', Ordnode.Valid T' → tset T' = patience (pre P Q y (!del) ++ B.vals) →
        BlkOK (pre P Q y !del) ⟨B.vals, B.len, B.nd, (shiftS del α β B).val, B.bt, T'⟩ := fun T' v' s' =>
      ⟨hB1.len, hB1.nd, t1, t2, hB1.btv, hB1.bts, v', s'⟩
    obtain ⟨sr, hsr⟩ : ∃ sr, sr = searchS 1 (predLS ⟨B.nd, B.tr, T, B.after⟩ (loW (tset wk)) del α β)
      (predRS ⟨B.nd, B.tr, T, B.after⟩ (loW (tset wk)) del α β) (loW (tset wk)) (topW (tset wk)) wk := ⟨_, rfl⟩
    simp only [← hsr] at s1 s2
    rcases s2 with ⟨heq, hnone⟩ | ⟨α', β', hrel, hsome⟩
    · have hr : r.val = ⟨B.vals, B.len, B.nd, (shiftS del α β B).val, B.bt, B.after⟩ :: Bs ∧
          r.cost = 1 + (sr.cost + ((shiftS del α β B).cost + 0)) := by
        constructor <;> simp only [r, waveL, val_bind, cost_bind, cost_tick, ← hsr, hnone, val_pure, cost_pure]
      have he : patience (pre P Q y del ++ B.vals) = patience (pre P Q y (!del) ++ B.vals) := by
        cases del
        · exact heq.symm
        · exact heq
      rw [hr.1, hr.2]
      refine ⟨⟨hB' _ hB1.av (hB1.as.trans he), hB2.congr he⟩, rfl, rfl, ?_⟩
      rw [hcons]; have : waveE b N = searchE b N + shiftE b + changeE N + 1 := rfl; omega
    · have hold : tset B.after = if del then patience (P ++ y :: Q ++ B.vals) else patience (P ++ Q ++ B.vals) := by
        rw [hB1.as]; cases del <;> rfl
      obtain ⟨c1, c2, c3⟩ := changeS_spec hrel del hB1.av hold (N := N) (by
        refine (size_le_of hB1.av hB1.as).trans (le_trans ?_ hlen)
        have := pre_length P Q y del
        simp only [List.length_append] at this ⊢; omega)
      have hnew : tset (changeS del α' β' B.after).val = patience (pre P Q y (!del) ++ B.vals) := by
        rw [c2]; cases del <;> rfl
      have hrel' : RelPair (patience (P ++ y :: (Q ++ B.vals))) (patience (P ++ (Q ++ B.vals))) α' β' := by
        have e1 : P ++ y :: (Q ++ B.vals) = P ++ y :: Q ++ B.vals := by simp
        have e2 : P ++ (Q ++ B.vals) = P ++ Q ++ B.vals := by simp
        rw [e1, e2]; exact hrel
      obtain ⟨i1, i2, i3, i4⟩ := waveL_spec hwv hNw Bs (Q ++ B.vals) B.after α' β' (by rw [← pre_append]; exact hB2)
        (fun C hC => hb C (List.mem_cons_of_mem _ hC)) hB1.av (by rw [← pre_append]; exact hB1.as) hw hN hrel'
      obtain ⟨w, hwd⟩ : ∃ w, w = waveL del (loW (tset wk)) (topW (tset wk)) wk B.after α' β' Bs := ⟨_, rfl⟩
      simp only [← hwd] at i1 i2 i3 i4
      have hr : r.val = ⟨B.vals, B.len, B.nd, (shiftS del α β B).val, B.bt, (changeS del α' β' B.after).val⟩ :: w.val ∧
          r.cost = 1 + (sr.cost + ((shiftS del α β B).cost + ((changeS del α' β' B.after).cost + (w.cost + 0)))) := by
        constructor <;> simp only [r, waveL, val_bind, cost_bind, cost_tick, ← hsr, hsome, val_pure, cost_pure, ← hwd]
      rw [hr.1, hr.2]
      refine ⟨⟨hB' _ c1 hnew, by rw [pre_append]; exact i1⟩, ?_, ?_, ?_⟩
      · simp only [List.map_cons, i2]
      · simp only [List.map_cons, i3]
      · rw [hcons]; have : waveE b N = searchE b N + shiftE b + changeE N + 1 := rfl; omega

/-! ### One block gets or loses an element -/

/-- With and without the element, the tails are equal or differ by one pair. -/
theorem rel1_pre (P Q : List ℤ) (y : ℤ) : Rel1 (patience (P ++ y :: Q)) (patience (P ++ Q)) := by
  have := interval_lemma (ghostArr P Q [] none) P.length y (ghostB P Q [])
  rw [ghost_set, ghost_set, ghost_take₁, ghost_take₁] at this
  exact this

theorem minDiff_ev {A A' : Ordnode ℤ} (hA : Ordnode.Valid A) (hA' : Ordnode.Valid A') {ev : List ℤ}
    (h : ∀ z, z ∉ ev → (z ∈ tset A ↔ z ∈ tset A')) : (minDiffS A A' ev).val = (tset A \ tset A').min := by
  rw [minDiffS_val hA hA']
  congr 1
  refine Finset.filter_true_of_mem fun z hz => ?_
  by_contra hc
  rw [Finset.mem_sdiff] at hz
  exact hz.2 ((h z hc).1 hz.1)

/-- The steps for the block that changes. -/
def replaceE (b N : ℕ) : ℕ :=
  6 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 8 * b * (6 * Nat.log 2 (N + 1) + 19) + mkE b N +
    2 * (3 * Nat.log 2 (N + 1) + 9) + 6

theorem replaceS_spec {L M₁ M₂ vs : List ℤ} {y : ℤ} {del : Bool} {wk T : Ordnode ℤ} {B : Blk} {Bs : List Blk} {b N : ℕ}
    (hwv : Ordnode.Valid wk) (hNw : Ordnode.size wk ≤ N) (hB : BlkOK L B) (hBs : BlksOK (L ++ B.vals) Bs)
    (hold : B.vals = pre M₁ M₂ y del) (hnew : vs = pre M₁ M₂ y !del)
    (hb : ∀ C ∈ Bs, C.vals.length ≤ b) (hbM : (M₁ ++ y :: M₂).length ≤ b)
    (hTv : Ordnode.Valid T) (hT : tset T = patience L)
    (hw : ∀ v ∈ L ++ (M₁ ++ y :: M₂) ++ valsOf Bs, v ∈ tset wk) (hN : (L ++ (M₁ ++ y :: M₂) ++ valsOf Bs).length ≤ N) :
    let r := replaceS del wk T B vs Bs
    BlksOK L r.val ∧ r.val.map Blk.vals = vs :: Bs.map Blk.vals ∧ r.val.map Blk.len = vs.length :: Bs.map Blk.len ∧
      r.cost ≤ Bs.length * waveE b N + replaceE b N := by
  intro r
  have hpre : ∀ p, L ++ pre M₁ M₂ y p = pre (L ++ M₁) M₂ y p := fun p => by simp [pre, List.append_assoc]
  have hbo : B.vals.length ≤ b := hold ▸ (pre_length _ _ _ _).trans hbM
  have hbn : vs.length ≤ b := hnew ▸ (pre_length _ _ _ _).trans hbM
  have hNo : (L ++ B.vals).length ≤ N := by
    have := pre_length M₁ M₂ y del
    rw [← hold] at this
    simp only [List.length_append] at this hN ⊢; omega
  have hNn : (L ++ vs).length ≤ N := by
    have := pre_length M₁ M₂ y (!del)
    rw [← hnew] at this
    simp only [List.length_append] at this hN ⊢; omega
  obtain ⟨o1, o2, o3⟩ := replay_ok hTv hT [] hbo hNo
  obtain ⟨ro, hro⟩ : ∃ ro, ro = replayS B.vals T [] := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3⟩ := replay_ok hTv hT ro.val.2 hbn hNn
  obtain ⟨-, -, ot⟩ := replayS_touched B.vals T [] hTv
  obtain ⟨-, ns, nt⟩ := replayS_touched vs T ro.val.2 hTv
  have ol := replayS_length B.vals T []
  have nl := replayS_length vs T ro.val.2
  obtain ⟨rn, hrn⟩ : ∃ rn, rn = replayS vs T ro.val.2 := ⟨_, rfl⟩
  rw [← hro] at o1 o2 o3 ot ol
  rw [← hrn] at n1 n2 n3 ns nt nl
  obtain ⟨m1, m2, m3⟩ := mkBlk_spec hTv hT hbn hNn
  -- the pair
  have hall : ∀ z, z ∉ rn.val.2 → (z ∈ tset rn.val.1 ↔ z ∈ tset ro.val.1) := fun z hz =>
    (nt z hz).trans (ot z fun h => hz (ns h)).symm
  obtain ⟨A, hA⟩ : ∃ A, A = minDiffS (if del then ro.val.1 else rn.val.1) (if del then rn.val.1 else ro.val.1) rn.val.2 :=
    ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = minDiffS (if del then rn.val.1 else ro.val.1) (if del then ro.val.1 else rn.val.1) rn.val.2 :=
    ⟨_, rfl⟩
  set hi := patience (L ++ M₁ ++ y :: M₂) with hhi
  set low := patience (L ++ M₁ ++ M₂) with hlow
  rw [hold, hpre, pre_ite] at o2
  rw [hnew, hpre, pre_ite'] at n2
  have hAv : A.val = (hi \ low).min := by
    rw [hA]; cases del
    · exact (minDiff_ev n1 o1 hall).trans (by rw [n2, o2]; rfl)
    · exact (minDiff_ev o1 n1 fun z hz => (hall z hz).symm).trans (by rw [n2, o2]; rfl)
  have hDv : D.val = (low \ hi).min := by
    rw [hD]; cases del
    · exact (minDiff_ev o1 n1 fun z hz => (hall z hz).symm).trans (by rw [n2, o2]; rfl)
    · exact (minDiff_ev n1 o1 hall).trans (by rw [n2, o2]; rfl)
  have hgo : hgt ro.val.1 ≤ 3 * Nat.log 2 (N + 1) + 8 := by
    refine hgt_le_of_size o1 ?_
    rw [size_eq_card o1, o2, ← pre_ite, ← hpre, ← hold]
    exact (patience_card_le _).trans hNo
  have hgn : hgt rn.val.1 ≤ 3 * Nat.log 2 (N + 1) + 8 := by
    refine hgt_le_of_size n1 ?_
    rw [size_eq_card n1, n2, ← pre_ite', ← hpre, ← hnew]
    exact (patience_card_le _).trans hNn
  have hev : rn.val.2.length * (2 * (3 * Nat.log 2 (N + 1) + 8) + 3) ≤ 4 * b * (6 * Nat.log 2 (N + 1) + 19) := by
    refine Nat.mul_le_mul ?_ (by omega)
    simp only [List.length_nil] at ol; omega
  have hAc : A.cost ≤ 4 * b * (6 * Nat.log 2 (N + 1) + 19) + 1 := by
    rw [hA]
    refine (minDiffS_cost _ _ (3 * Nat.log 2 (N + 1) + 8) ?_ ?_ _).trans (by omega) <;> split_ifs <;> assumption
  have hDc : D.cost ≤ 4 * b * (6 * Nat.log 2 (N + 1) + 19) + 1 := by
    rw [hD]
    refine (minDiffS_cost _ _ (3 * Nat.log 2 (N + 1) + 8) ?_ ?_ _).trans (by omega) <;> split_ifs <;> assumption
  have h8 : 8 * b * (6 * Nat.log 2 (N + 1) + 19) = 2 * (4 * b * (6 * Nat.log 2 (N + 1) + 19)) := by ring
  have holdA : tset B.after = patience (pre (L ++ M₁) M₂ y del) := by rw [hB.as, hold, hpre]
  rcases rel1_pre (L ++ M₁) M₂ y with heq | ⟨α, β, hrel⟩
  · have hAt : A.val = ⊤ := by
      rw [hAv, show hi = low from heq, Finset.sdiff_self]; rfl
    have hr : r.val = (mkBlk vs T).val :: Bs ∧
        r.cost = 1 + (ro.cost + (rn.cost + (A.cost + (D.cost + ((mkBlk vs T).cost + 0))))) := by
      constructor <;> simp only [r, replaceS, val_bind, cost_bind, cost_tick, ← hro, ← hrn, ← hA, ← hD, hAt, val_pure, cost_pure]
    have he : patience (L ++ B.vals) = patience (L ++ vs) := by
      rw [hold, hnew, hpre, hpre, pre_ite, pre_ite', show patience (L ++ M₁ ++ y :: M₂) = _ from heq]
    rw [hr.1, hr.2]
    refine ⟨⟨m1, by rw [m2]; exact hBs.congr he⟩, by simp [m2], by simp [m1.len, m2], ?_⟩
    unfold replaceE; omega
  · obtain ⟨d1, d2⟩ := sdiff_min_of_relPair hrel
    rw [← hhi, ← hlow] at d1 d2
    have hAt : A.val = (α : WithTop ℤ) := hAv.trans d1
    have hDt : D.val = β := hDv.trans d2
    have hsplit : L ++ (M₁ ++ y :: M₂) ++ valsOf Bs = L ++ M₁ ++ y :: M₂ ++ valsOf Bs := by simp
    rw [hsplit] at hw hN
    obtain ⟨w1, w2, w3, w4⟩ := waveL_spec (P := L ++ M₁) (y := y) (del := del) hwv hNw Bs M₂ B.after α β
      (by rw [← hpre, ← hold]; exact hBs) hb hB.av holdA hw hN hrel
    obtain ⟨w, hwd⟩ : ∃ w, w = waveL del (loW (tset wk)) (topW (tset wk)) wk B.after α β Bs := ⟨_, rfl⟩
    simp only [← hwd] at w1 w2 w3 w4
    have hr : r.val = (mkBlk vs T).val :: w.val ∧ r.cost = 1 + (ro.cost + (rn.cost + (A.cost + (D.cost +
        ((mkBlk vs T).cost + ((minS wk).cost + ((maxS wk).cost + (w.cost + 0)))))))) := by
      constructor <;> simp only [r, replaceS, val_bind, cost_bind, cost_tick, ← hro, ← hrn, ← hA, ← hD, hAt, hDt, val_pure,
        cost_pure] <;> (rw [hwd, ← lo_eq hwv, ← top_eq hwv]; rfl)
    have hgw : hgt wk ≤ 3 * Nat.log 2 (N + 1) + 8 := hgt_le_of_size hwv hNw
    have k1 : (minS wk).cost ≤ hgt wk + 1 := by rw [minS_eq]; exact minC_cost wk
    have k2 : (maxS wk).cost ≤ hgt wk + 1 := by rw [maxS_eq]; exact maxC_cost wk
    rw [hr.1, hr.2]
    refine ⟨⟨m1, by rw [m2, hnew, hpre]; exact w1⟩, by simp [m2, w2], by simp [m1.len, m2, w3], ?_⟩
    unfold replaceE; omega

end RangeLIS.SqrtIndel
