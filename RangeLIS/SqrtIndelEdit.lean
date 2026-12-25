import RangeLIS.SqrtIndelWave
import RangeLIS.SqrtIndelSize

/-!
# Insertions and deletions, counted: the edit, splits and merges, the queries

Proofs. Every operation on the list of blocks keeps all blocks right (`BlksOK`) and changes the elements (`valsOf`) and
the lengths as it should: `insB_spec`, `delB_spec`, `splitS_spec`, `mergeS_spec`, `chunksS_spec`. The lengths follow the
functions of `SqrtIndelSize.lean`.
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg DynLIS

/-- The lengths. -/
def lensOf (Bs : List Blk) : List ℕ := Bs.map Blk.len

theorem valsOf_eq (Bs : List Blk) : valsOf Bs = (Bs.map Blk.vals).flatten := by
  unfold valsOf; rw [List.flatMap_def]

theorem lensOf_cons (B : Blk) (Bs : List Blk) : lensOf (B :: Bs) = B.len :: lensOf Bs := rfl

theorem lensOf_length (Bs : List Blk) : (lensOf Bs).length = Bs.length := List.length_map _

theorem lens_sum : ∀ {Bs : List Blk} {L : List ℤ}, BlksOK L Bs → (lensOf Bs).sum = (valsOf Bs).length
  | [], _, _ => rfl
  | B :: Bs, _, h => by
    rw [lensOf_cons, List.sum_cons, lens_sum h.2, valsOf_cons, List.length_append, h.1.len]

theorem vals_le : ∀ {Bs : List Blk} {L : List ℤ} {b : ℕ}, BlksOK L Bs → (∀ x ∈ lensOf Bs, x ≤ b) →
    ∀ B ∈ Bs, B.vals.length ≤ b
  | C :: Bs, _, b, h, hb, B, hB => by
    rcases List.mem_cons.1 hB with rfl | hB
    · rw [← h.1.len]; exact hb _ List.mem_cons_self
    · exact vals_le h.2 (fun x hx => hb x (List.mem_cons_of_mem _ hx)) B hB

/-! ### Changing the values of a block -/

theorem insL_spec (y : ℤ) : ∀ (i : ℕ) (l : List ℤ),
    (insL y i l).val = l.take i ++ y :: l.drop i ∧ (insL y i l).cost ≤ l.length + 1
  | i, [] => by simp [insL]
  | 0, z :: l => by simp [insL]
  | i + 1, z :: l => by
    obtain ⟨h1, h2⟩ := insL_spec y i l
    simp only [insL, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, List.length_cons]
    exact ⟨rfl, by omega⟩

theorem delL_spec : ∀ (i : ℕ) (l : List ℤ), i < l.length →
    ∃ z, (delL i l).val = (some z, l.take i ++ l.drop (i + 1)) ∧ l = l.take i ++ z :: l.drop (i + 1) ∧
      (delL i l).cost ≤ l.length + 1
  | _, [], h => by simp at h
  | 0, z :: l, _ => ⟨z, rfl, rfl, by simp [delL]⟩
  | i + 1, z :: l, h => by
    obtain ⟨w, h1, h2, h3⟩ := delL_spec i l (by simpa using h)
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [delL, val_bind, val_pure, h1]; rfl
    · rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, ← h2]
    · simp only [delL, cost_bind, cost_tick, cost_pure, List.length_cons]; omega

/-- The steps of the edit in a list of `K` blocks. -/
def editE (K b N : ℕ) : ℕ := K * (waveE b N + 1) + replaceE b N + b + 3

theorem editE_succ (K b N : ℕ) : editE (K + 1) b N = editE K b N + (waveE b N + 1) := by
  unfold editE; ring

theorem insB_spec {wk : Ordnode ℤ} {y : ℤ} {b N : ℕ} (hwv : Ordnode.Valid wk) (hNw : Ordnode.size wk ≤ N) (hb1 : 1 ≤ b) :
    ∀ (Bs : List Blk) (i : ℕ) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs → i ≤ (valsOf Bs).length →
    (∀ x ∈ lensOf Bs, x + 1 ≤ b) → Ordnode.Valid T → tset T = patience L → (∀ v ∈ L ++ valsOf Bs, v ∈ tset wk) →
    y ∈ tset wk → (L ++ valsOf Bs).length + 1 ≤ N →
    let r := insB wk y i T Bs
    BlksOK L r.val ∧ (∃ X Y, valsOf Bs = X ++ Y ∧ X.length = i ∧ valsOf r.val = X ++ y :: Y) ∧
      (lensOf Bs = [] ∧ lensOf r.val = [1] ∨
        ∃ A x C, lensOf Bs = A ++ x :: C ∧ lensOf r.val = A ++ (x + 1) :: C) ∧
      r.cost ≤ editE Bs.length b N
  | [], i, T, L, _, hi, _, hTv, hT, _, _, hN => by
    intro r
    obtain ⟨m1, m2, m3⟩ := mkBlk_spec (vs := [y]) hTv hT hb1 (N := N) (by simpa [valsOf] using hN)
    have hr : r.val = [(mkBlk [y] T).val] ∧ r.cost = 1 + ((mkBlk [y] T).cost + 0) := ⟨rfl, rfl⟩
    rw [hr.1, hr.2]
    refine ⟨⟨m1, trivial⟩, ⟨[], [], rfl, ?_, by simp [valsOf, m2]⟩, Or.inl ⟨rfl, by simp [lensOf, m1.len, m2]⟩, ?_⟩
    · simp [valsOf] at hi; exact hi.symm
    · unfold editE replaceE; omega
  | B :: Bs, i, T, L, hB, hi, hb, hTv, hT, hw, hy, hN => by
    intro r
    obtain ⟨hB1, hB2⟩ := hB
    rw [valsOf_cons] at hw hN hi
    have hassoc : L ++ (B.vals ++ valsOf Bs) = L ++ B.vals ++ valsOf Bs := (List.append_assoc _ _ _).symm
    by_cases h : i ≤ B.len
    · obtain ⟨i1, i2⟩ := insL_spec y i B.vals
      have htd := List.take_append_drop i B.vals
      have hbB := hb B.len List.mem_cons_self
      rw [hB1.len] at hbB h
      obtain ⟨p1, p2, p3, p4⟩ := replaceS_spec (del := false) (b := b) (N := N) (M₁ := B.vals.take i) (M₂ := B.vals.drop i)
        (y := y) (vs := (insL y i B.vals).val) hwv hNw hB1 hB2 htd.symm i1
        (vals_le hB2 fun x hx => (Nat.le_succ x).trans (hb x (List.mem_cons_of_mem _ hx)))
        (by
          have := congrArg List.length htd
          simp only [List.length_append, List.length_cons] at this ⊢; omega) hTv hT
        (by
          intro v hv
          simp only [List.mem_append, List.mem_cons] at hv
          rcases hv with (hv | hv | rfl | hv) | hv
          · exact hw v (by simp [hv])
          · exact hw v (by simp [List.mem_of_mem_take hv])
          · exact hy
          · exact hw v (by simp [List.mem_of_mem_drop hv])
          · exact hw v (by simp [hv]))
        (by
          have := congrArg List.length htd
          simp only [List.length_append, List.length_cons] at this hN ⊢; omega)
      have hr : r.val = (replaceS false wk T B (insL y i B.vals).val Bs).val ∧
          r.cost = 1 + ((insL y i B.vals).cost + (replaceS false wk T B (insL y i B.vals).val Bs).cost) := by
        rw [← hB1.len] at h
        constructor <;> simp only [r, insB, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte]
      rw [hr.1, hr.2]
      have hv : valsOf (replaceS false wk T B (insL y i B.vals).val Bs).val = (insL y i B.vals).val ++ valsOf Bs := by
        rw [valsOf_eq, p2, List.flatten_cons, ← valsOf_eq]
      refine ⟨p1, ⟨B.vals.take i, B.vals.drop i ++ valsOf Bs, ?_, by simp [h], ?_⟩, Or.inr ⟨[], B.len, lensOf Bs, rfl, ?_⟩, ?_⟩
      · rw [valsOf_cons, ← List.append_assoc, htd]
      · rw [hv, i1]; simp
      · change lensOf _ = _
        unfold lensOf
        rw [p3, i1, hB1.len]
        have := congrArg List.length htd
        simp only [List.length_append, List.length_cons, List.nil_append] at this ⊢
        congr 1; omega
      · unfold editE
        have : (B :: Bs).length * (waveE b N + 1) = Bs.length * waveE b N + Bs.length + (waveE b N + 1) := by
          rw [List.length_cons]; ring
        omega
    · obtain ⟨j1, ⟨X, Y, j2, j3, j4⟩, j5, j6⟩ := insB_spec hwv hNw hb1 Bs (i - B.len) B.after (L ++ B.vals) hB2 (by
          rw [List.length_append, ← hB1.len] at hi; omega) (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hB1.av hB1.as
        (by rw [← hassoc]; exact hw) hy (by rw [← hassoc]; exact hN)
      have hr : r.val = B :: (insB wk y (i - B.len) B.after Bs).val ∧
          r.cost = 1 + ((insB wk y (i - B.len) B.after Bs).cost + 0) := by
        constructor <;> simp only [r, insB, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure, cost_pure]
      rw [hr.1, hr.2]
      refine ⟨⟨hB1, j1⟩, ⟨B.vals ++ X, Y, by rw [valsOf_cons, j2, List.append_assoc], ?_, ?_⟩, ?_, ?_⟩
      · rw [List.length_append, j3, ← hB1.len]; omega
      · rw [valsOf_cons, j4, List.append_assoc]
      · rcases j5 with ⟨e1, e2⟩ | ⟨A, x, C, e1, e2⟩
        · exfalso
          have : (valsOf Bs).length = 0 := by rw [← lens_sum hB2, e1]; rfl
          rw [List.length_append, ← hB1.len] at hi; omega
        · exact Or.inr ⟨B.len :: A, x, C, by rw [lensOf_cons, e1]; rfl, by rw [lensOf_cons, e2]; rfl⟩
      · rw [List.length_cons, editE_succ]; omega

theorem delB_spec {wk : Ordnode ℤ} {b N : ℕ} (hwv : Ordnode.Valid wk) (hNw : Ordnode.size wk ≤ N) :
    ∀ (Bs : List Blk) (i : ℕ) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs → i < (valsOf Bs).length →
    (∀ x ∈ lensOf Bs, x ≤ b) → Ordnode.Valid T → tset T = patience L → (∀ v ∈ L ++ valsOf Bs, v ∈ tset wk) →
    (L ++ valsOf Bs).length ≤ N →
    let r := delB wk i T Bs
    BlksOK L r.val.2 ∧ (∃ X z Y, valsOf Bs = X ++ z :: Y ∧ X.length = i ∧ valsOf r.val.2 = X ++ Y ∧ r.val.1 = some z) ∧
      (∃ A x C, lensOf Bs = A ++ (x + 1) :: C ∧ lensOf r.val.2 = A ++ x :: C) ∧
      r.cost ≤ editE Bs.length b N
  | [], i, T, L, _, hi, _, _, _, _, _ => by simp [valsOf] at hi
  | B :: Bs, i, T, L, hB, hi, hb, hTv, hT, hw, hN => by
    intro r
    obtain ⟨hB1, hB2⟩ := hB
    rw [valsOf_cons] at hw hN hi
    have hassoc : L ++ (B.vals ++ valsOf Bs) = L ++ B.vals ++ valsOf Bs := (List.append_assoc _ _ _).symm
    by_cases h : i < B.len
    · have h' := h
      rw [hB1.len] at h'
      obtain ⟨z, d1, d2, d3⟩ := delL_spec i B.vals h'
      have hbB := hb B.len List.mem_cons_self
      rw [hB1.len] at hbB
      obtain ⟨p1, p2, p3, p4⟩ := replaceS_spec (del := true) (b := b) (N := N) (M₁ := B.vals.take i)
        (M₂ := B.vals.drop (i + 1)) (y := z) (vs := (delL i B.vals).val.2) hwv hNw hB1 hB2 d2 (by rw [d1]; rfl)
        (vals_le hB2 fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by rw [← d2]; exact hbB) hTv hT
        (by rw [← d2, ← hassoc]; exact hw) (by rw [← d2, ← hassoc]; exact hN)
      have hr : r.val = ((delL i B.vals).val.1, (replaceS true wk T B (delL i B.vals).val.2 Bs).val) ∧
          r.cost = 1 + ((delL i B.vals).cost + ((replaceS true wk T B (delL i B.vals).val.2 Bs).cost + 0)) := by
        constructor <;> simp only [r, delB, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure, cost_pure]
      rw [hr.1, hr.2]
      have hv : valsOf (replaceS true wk T B (delL i B.vals).val.2 Bs).val = (delL i B.vals).val.2 ++ valsOf Bs := by
        rw [valsOf_eq, p2, List.flatten_cons, ← valsOf_eq]
      refine ⟨p1, ⟨B.vals.take i, z, B.vals.drop (i + 1) ++ valsOf Bs, ?_, by simp [h'.le], ?_, by rw [d1]⟩,
        ⟨[], B.len - 1, lensOf Bs, ?_, ?_⟩, ?_⟩
      · rw [valsOf_cons]; conv_lhs => rw [d2]
        simp
      · rw [hv, d1]; simp
      · rw [lensOf_cons, List.nil_append]; congr 1; omega
      · change lensOf _ = _
        unfold lensOf
        rw [p3, d1, hB1.len]
        simp only [List.length_append, List.length_take, List.length_drop, List.nil_append]
        congr 1; omega
      · unfold editE
        have : (B :: Bs).length * (waveE b N + 1) = Bs.length * waveE b N + Bs.length + (waveE b N + 1) := by
          rw [List.length_cons]; ring
        omega
    · obtain ⟨j1, ⟨X, z, Y, j2, j3, j4, j5⟩, ⟨A, x, C, e1, e2⟩, j6⟩ := delB_spec hwv hNw Bs (i - B.len) B.after
        (L ++ B.vals) hB2 (by rw [List.length_append, ← hB1.len] at hi; omega)
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hB1.av hB1.as
        (by rw [← hassoc]; exact hw) (by rw [← hassoc]; exact hN)
      have hr : r.val = ((delB wk (i - B.len) B.after Bs).val.1, B :: (delB wk (i - B.len) B.after Bs).val.2) ∧
          r.cost = 1 + ((delB wk (i - B.len) B.after Bs).cost + 0) := by
        constructor <;> simp only [r, delB, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure, cost_pure]
      rw [hr.1, hr.2]
      refine ⟨⟨hB1, j1⟩, ⟨B.vals ++ X, z, Y, by rw [valsOf_cons, j2, List.append_assoc], ?_, ?_, j5⟩,
        ⟨B.len :: A, x, C, by rw [lensOf_cons, e1]; rfl, by rw [lensOf_cons, e2]; rfl⟩, ?_⟩
      · rw [List.length_append, j3, ← hB1.len]; omega
      · rw [valsOf_cons, j4, List.append_assoc]
      · rw [List.length_cons, editE_succ]; omega

theorem occursS_spec (z : ℤ) {H : ℕ} : ∀ {Bs : List Blk} {L : List ℤ}, BlksOK L Bs → (∀ B ∈ Bs, hgt B.bt ≤ H) →
    ((occursS z Bs).val = true ↔ z ∈ valsOf Bs) ∧ (occursS z Bs).cost ≤ Bs.length * (H + 2) + 1
  | [], _, _, _ => by simp [occursS, valsOf]
  | B :: Bs, _, h, hH => by
    obtain ⟨i1, i2⟩ := occursS_spec z h.2 (fun C hC => hH C (List.mem_cons_of_mem _ hC))
    have h1 := memS_val z h.1.btv.ord
    have h2 := memS_cost z B.bt
    have h3 := hH B List.mem_cons_self
    rw [h.1.bts, List.mem_toFinset] at h1
    have e : (B :: Bs).length * (H + 2) = Bs.length * (H + 2) + (H + 2) := by rw [List.length_cons, add_one_mul]
    rw [valsOf_cons, List.mem_append, e]
    simp only [occursS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
    by_cases hm : (memS z B.bt).val = true
    · simp only [hm, ↓reduceIte, h1.1 hm, true_or, true_and]; omega
    · have hn : z ∉ B.vals := fun hc => hm (h1.2 hc)
      simp only [hm, Bool.false_eq_true, ↓reduceIte, i1]
      exact ⟨by simp [hn], by omega⟩

/-! ### Splits and merges -/

theorem statS_spec : ∀ Bs : List Blk, (statS Bs).val = (Bs.length, (lensOf Bs).foldr max 0) ∧
    (statS Bs).cost = Bs.length + 1
  | [] => ⟨rfl, rfl⟩
  | B :: Bs => by
    obtain ⟨h1, h2⟩ := statS_spec Bs
    simp only [statS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, lensOf_cons, List.foldr_cons,
      List.length_cons]
    exact ⟨trivial, by omega⟩

/-- The steps of a split or a merge in a list of `K` blocks. -/
def cutE (K b N : ℕ) : ℕ := K + 2 * mkE b N + 2 * b + 6

theorem splitS_spec (m : ℕ) {b N : ℕ} : ∀ (Bs : List Blk) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs →
    Ordnode.Valid T → tset T = patience L → (∀ x ∈ lensOf Bs, x ≤ b) → (L ++ valsOf Bs).length ≤ N →
    let r := splitS m T Bs
    BlksOK L r.val ∧ valsOf r.val = valsOf Bs ∧ lensOf r.val = splitN m (lensOf Bs) ∧ r.cost ≤ cutE Bs.length b N
  | [], T, L, _, _, _, _, _ => ⟨trivial, rfl, rfl, by simp only [splitS, cost_bind, cost_tick, cost_pure, cutE]; omega⟩
  | B :: Bs, T, L, hB, hTv, hT, hb, hN => by
    intro r
    obtain ⟨hB1, hB2⟩ := hB
    rw [valsOf_cons] at hN
    have hbB := hb B.len List.mem_cons_self
    by_cases h : m ≤ B.len
    · set c := (B.len + 1) / 2 with hc
      have htd := List.take_append_drop c B.vals
      have hl1 : (B.vals.take c).length = c := by rw [List.length_take, ← hB1.len]; omega
      have hl2 : (B.vals.drop c).length = B.len - c := by rw [List.length_drop, ← hB1.len]
      have hN' : (L ++ B.vals).length ≤ N := by simp only [List.length_append] at hN ⊢; omega
      obtain ⟨m1, m2, m3⟩ := mkBlk_spec (vs := B.vals.take c) (b := b) (N := N) hTv hT (by omega) (by
        simp only [List.length_append, hl1, ← hB1.len] at hN' ⊢; omega)
      have hs := m1.as
      rw [m2] at hs
      obtain ⟨n1, n2, n3⟩ := mkBlk_spec (vs := B.vals.drop c) (b := b) (N := N) m1.av hs (by omega) (by
        rw [List.append_assoc, htd]; exact hN')
      have hr : r.val = (mkBlk (B.vals.take c) T).val ::
            (mkBlk (B.vals.drop c) (mkBlk (B.vals.take c) T).val.after).val :: Bs ∧
          r.cost = 1 + ((c + 1) + ((c + 1) + ((mkBlk (B.vals.take c) T).cost +
            ((mkBlk (B.vals.drop c) (mkBlk (B.vals.take c) T).val.after).cost + 0)))) := by
        constructor <;> simp only [r, splitS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure,
          cost_pure, val_takeL, val_dropL, cost_takeL, cost_dropL, ← hc]
      rw [hr.1, hr.2]
      refine ⟨⟨m1, by rw [m2]; exact n1, by rw [m2, n2, List.append_assoc, htd]; exact hB2⟩, ?_, ?_, ?_⟩
      · rw [valsOf_cons, valsOf_cons, valsOf_cons, m2, n2, ← List.append_assoc, htd]
      · rw [lensOf_cons, lensOf_cons, lensOf_cons, m1.len, n1.len, m2, n2, hl1, hl2, splitN, ite_eq_left h]
      · unfold cutE; rw [List.length_cons]; omega
    · obtain ⟨i1, i2, i3, i4⟩ := splitS_spec m (N := N) Bs B.after (L ++ B.vals) hB2 hB1.av hB1.as
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by rw [← List.append_assoc] at hN; exact hN)
      have hr : r.val = B :: (splitS m B.after Bs).val ∧ r.cost = 1 + ((splitS m B.after Bs).cost + 0) := by
        constructor <;> simp only [r, splitS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure, cost_pure]
      rw [hr.1, hr.2]
      refine ⟨⟨hB1, i1⟩, by rw [valsOf_cons, valsOf_cons, i2], ?_, ?_⟩
      · rw [lensOf_cons, lensOf_cons, i3, splitN, ite_eq_right h]
      · unfold cutE at i4 ⊢; rw [List.length_cons]; omega

theorem mergeS_spec (q : ℕ) {b N : ℕ} (hq : q ≤ b) : ∀ (Bs : List Blk) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs →
    Ordnode.Valid T → tset T = patience L → (L ++ valsOf Bs).length ≤ N →
    let r := mergeS q T Bs
    BlksOK L r.val ∧ valsOf r.val = valsOf Bs ∧ lensOf r.val = mergeN q (lensOf Bs) ∧ r.cost ≤ cutE Bs.length b N
  | [], T, L, _, _, _, _ => ⟨trivial, rfl, rfl, by simp only [mergeS, cost_bind, cost_tick, cost_pure, cutE]; omega⟩
  | [B], T, L, hB, _, _, _ => ⟨hB, rfl, rfl, by simp only [mergeS, cost_bind, cost_tick, cost_pure, cutE]; omega⟩
  | B :: C :: Cs, T, L, hB, hTv, hT, hN => by
    intro r
    obtain ⟨hB1, hC1, hC2⟩ := hB
    rw [valsOf_cons] at hN
    by_cases h : B.len + C.len ≤ q
    · have hl : (B.vals ++ C.vals).length = B.len + C.len := by rw [List.length_append, hB1.len, hC1.len]
      obtain ⟨m1, m2, m3⟩ := mkBlk_spec (vs := B.vals ++ C.vals) (b := b) (N := N) hTv hT (by omega) (by
        rw [valsOf_cons] at hN
        simp only [List.length_append] at hN ⊢; omega)
      have hr : r.val = (mkBlk (B.vals ++ C.vals) T).val :: Cs ∧
          r.cost = 1 + ((B.vals.length + 1) + ((mkBlk (B.vals ++ C.vals) T).cost + 0)) := by
        constructor <;> simp only [r, mergeS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure,
          cost_pure, val_appendL, cost_appendL]
      rw [hr.1, hr.2]
      refine ⟨⟨m1, by rw [m2, ← List.append_assoc]; exact hC2⟩, ?_, ?_, ?_⟩
      · rw [valsOf_cons, valsOf_cons, valsOf_cons, m2, List.append_assoc]
      · rw [lensOf_cons, lensOf_cons, lensOf_cons, m1.len, m2, hl, mergeN, ite_eq_left h]
      · unfold cutE; rw [← hB1.len]; omega
    · obtain ⟨i1, i2, i3, i4⟩ := mergeS_spec q (N := N) hq (C :: Cs) B.after (L ++ B.vals) ⟨hC1, hC2⟩ hB1.av hB1.as
        (by rw [← List.append_assoc] at hN; exact hN)
      have hr : r.val = B :: (mergeS q B.after (C :: Cs)).val ∧
          r.cost = 1 + ((mergeS q B.after (C :: Cs)).cost + 0) := by
        constructor <;> simp only [r, mergeS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, h, ↓reduceIte, val_pure, cost_pure]
      rw [hr.1, hr.2]
      refine ⟨⟨hB1, i1⟩, by rw [valsOf_cons, i2, valsOf_cons B], ?_, ?_⟩
      · rw [lensOf_cons, i3, lensOf_cons B, lensOf_cons C, mergeN, ite_eq_right h]
      · unfold cutE at i4 ⊢; rw [List.length_cons]; omega

theorem mergesS_spec (k q : ℕ) {b N : ℕ} (hq : q ≤ b) : ∀ (j : ℕ) (Bs : List Blk), BlksOK [] Bs →
    (valsOf Bs).length ≤ N →
    let r := mergesS k q j Bs
    BlksOK [] r.val ∧ valsOf r.val = valsOf Bs ∧ lensOf r.val = mergesN k q j (lensOf Bs) ∧
      r.cost ≤ j * (cutE Bs.length b N + Bs.length + 2) + 1
  | 0, Bs, hB, _ => ⟨hB, rfl, rfl, by simp [mergesS]⟩
  | j + 1, Bs, hB, hN => by
    intro r
    obtain ⟨s1, s2⟩ := statS_spec Bs
    rw [add_one_mul]
    by_cases h : 2 * k + 3 < Bs.length
    · obtain ⟨m1, m2, m3, m4⟩ := mergeS_spec q (N := N) hq Bs .nil [] hB Ordnode.valid_nil rfl hN
      obtain ⟨i1, i2, i3, i4⟩ := mergesS_spec k q (N := N) hq j (mergeS q .nil Bs).val m1 (by rw [m2]; exact hN)
      have hlen : (mergeS q .nil Bs).val.length ≤ Bs.length := by
        have := mergeN_length q (lensOf Bs)
        rw [← m3, lensOf_length, lensOf_length] at this
        rcases this with h | ⟨h, -⟩
        · omega
        · rw [← lensOf_length, h, lensOf_length]
      have hr : r.val = (mergesS k q j (mergeS q .nil Bs).val).val ∧
          r.cost = 1 + ((Bs.length + 1) + ((mergeS q .nil Bs).cost + (mergesS k q j (mergeS q .nil Bs).val).cost)) := by
        constructor <;> simp only [r, mergesS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, s1, s2, h, ↓reduceIte]
      rw [hr.1, hr.2]
      refine ⟨i1, i2.trans m2, ?_, ?_⟩
      · rw [i3, m3, mergesN, lensOf_length, ite_eq_left h]
      · have : j * (cutE (mergeS q .nil Bs).val.length b N + (mergeS q .nil Bs).val.length + 2) ≤
            j * (cutE Bs.length b N + Bs.length + 2) := Nat.mul_le_mul_left _ (by unfold cutE; omega)
        omega
    · have hr : r.val = Bs ∧ r.cost = 1 + ((Bs.length + 1) + 0) := by
        constructor <;> simp only [r, mergesS, val_bind, cost_bind, cost_tick, val_ite, cost_ite, s1, s2, h, ↓reduceIte,
          val_pure, cost_pure]
      rw [hr.1, hr.2]
      refine ⟨hB, rfl, ?_, by omega⟩
      rw [mergesN, lensOf_length, ite_eq_right h]

/-! ### The answer and the queries -/

theorem lastS_spec' : ∀ (Bs : List Blk) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs → Ordnode.Valid T →
    tset T = patience L → (lastS' T Bs).val = DynLIS.lis (L ++ valsOf Bs) ∧ (lastS' T Bs).cost = Bs.length + 1
  | [], T, L, _, hv, hT => by
    simp only [lastS', val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨by rw [size_eq_card hv, hT, ← lis_eq_card_patience]; simp [valsOf], rfl⟩
  | B :: Bs, T, L, h, _, _ => by
    obtain ⟨h1, h2⟩ := lastS_spec' Bs B.after (L ++ B.vals) h.2 h.1.av h.1.as
    simp only [lastS', val_bind, cost_bind, cost_tick, h1, h2, valsOf_cons, List.append_assoc, List.length_cons]
    exact ⟨trivial, by omega⟩

theorem prefixB_spec {b N : ℕ} : ∀ (Bs : List Blk) (r : ℕ) (T : Ordnode ℤ) (L : List ℤ), BlksOK L Bs → Ordnode.Valid T →
    tset T = patience L → (∀ x ∈ lensOf Bs, x ≤ b) → (L ++ valsOf Bs).length ≤ N →
    (prefixB r T Bs).val = DynLIS.lis (L ++ (valsOf Bs).take r) ∧
      (prefixB r T Bs).cost ≤ Bs.length + b + 3 * (b + b * (3 * (3 * Nat.log 2 (N + 1) + 9))) + 3
  | [], r, T, L, _, hv, hT, _, _ => by
    simp only [prefixB, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact ⟨by rw [size_eq_card hv, hT, ← lis_eq_card_patience]; simp [valsOf], by omega⟩
  | B :: Bs, r, T, L, h, hv, hT, hb, hN => by
    rw [valsOf_cons] at hN ⊢
    by_cases hr : r < B.len
    · have hbB := hb B.len List.mem_cons_self
      have hl : (B.vals.take r).length = r := by rw [List.length_take, ← h.1.len]; omega
      obtain ⟨p1, p2, p3⟩ := replay_ok (vs := B.vals.take r) (b := b) (N := N) hv hT [] (by omega) (by
        simp only [List.length_append, hl, ← h.1.len] at hN ⊢; omega)
      simp only [prefixB, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure, hr, ↓reduceIte, val_takeL,
        cost_takeL]
      refine ⟨?_, by omega⟩
      rw [size_eq_card p1, p2, ← lis_eq_card_patience, List.take_append_of_le_length (by rw [← h.1.len]; omega)]
    · obtain ⟨h1, h2⟩ := prefixB_spec (b := b) (N := N) Bs (r - B.len) B.after (L ++ B.vals) h.2 h.1.av h.1.as
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by rw [List.append_assoc]; exact hN)
      simp only [prefixB, val_bind, val_ite, cost_bind, cost_ite, cost_tick, hr, ↓reduceIte, h1, List.length_cons]
      refine ⟨?_, by omega⟩
      rw [List.take_append, List.take_of_length_le (l := B.vals) (by rw [← h.1.len]; omega), ← h.1.len, List.append_assoc]

/-! ### Preprocessing -/

theorem chunksS_spec {q N : ℕ} (hq : 1 ≤ q) : ∀ (fuel : ℕ) (T : Ordnode ℤ) (l L : List ℤ), l.length ≤ fuel * q →
    Ordnode.Valid T → tset T = patience L → (L ++ l).length ≤ N →
    let r := chunksS q fuel T l
    BlksOK L r.val ∧ valsOf r.val = l ∧ (∀ x ∈ lensOf r.val, x ≤ q) ∧ r.val.length * q ≤ l.length + (q - 1) ∧
      r.cost ≤ r.val.length * (mkE q N + 2 * q + 3) + 1
  | 0, T, l, L, hl, _, _, _ => by
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨trivial, rfl, by simp [chunksS, lensOf], by simp [chunksS], by simp [chunksS]⟩
  | fuel + 1, T, [], L, _, _, _, _ =>
    ⟨trivial, rfl, by simp [chunksS, lensOf], by simp [chunksS], by simp [chunksS]⟩
  | fuel + 1, T, z :: l', L, hl, hTv, hT, hN => by
    intro r
    obtain ⟨l, hle⟩ : ∃ l, l = z :: l' := ⟨_, rfl⟩
    have hpos : 0 < l.length := by rw [hle]; simp
    rw [← hle] at hl hN ⊢
    have htd := List.take_append_drop q l
    obtain ⟨m1, m2, m3⟩ := mkBlk_spec (vs := l.take q) (b := q) (N := N) hTv hT (by simp) (by
      simp only [List.length_append, List.length_take] at hN ⊢; omega)
    have hs := m1.as
    rw [m2] at hs
    obtain ⟨i1, i2, i3, i4, i5⟩ := chunksS_spec (N := N) hq fuel (mkBlk (l.take q) T).val.after (l.drop q) (L ++ l.take q) (by
      rw [List.length_drop]; rw [add_one_mul] at hl; omega) m1.av hs (by rw [List.append_assoc, htd]; exact hN)
    obtain ⟨w, hw⟩ : ∃ w, w = chunksS q fuel (mkBlk (l.take q) T).val.after (l.drop q) := ⟨_, rfl⟩
    simp only [← hw] at i1 i2 i3 i4 i5
    have hr : r.val = (mkBlk (l.take q) T).val :: w.val ∧
        r.cost = 1 + ((q + 1) + ((q + 1) + ((mkBlk (l.take q) T).cost + (w.cost + 0)))) := by
      rw [hw, hle]; exact ⟨rfl, rfl⟩
    rw [hr.1, hr.2]
    refine ⟨⟨m1, by rw [m2]; exact i1⟩, by rw [valsOf_cons, m2, i2, htd], ?_, ?_, ?_⟩
    · intro x hx
      rw [lensOf_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [m1.len, m2]; simp
      · exact i3 x hx
    · rw [List.length_cons, add_one_mul]
      rw [List.length_drop] at i4
      rcases Nat.lt_or_ge l.length q with h | h
      · have h0 : w.val.length * q ≤ q - 1 := by omega
        have : w.val.length = 0 := by
          by_contra hc
          have := Nat.mul_le_mul_right q (Nat.one_le_iff_ne_zero.2 hc); omega
        rw [this]; omega
      · omega
    · rw [List.length_cons, add_one_mul]; omega

end RangeLIS.SqrtIndel
