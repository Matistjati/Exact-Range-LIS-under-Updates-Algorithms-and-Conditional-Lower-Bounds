import RangeLIS.NlognIndel

/-!
# Insertions and deletions: how many nodes an operation creates

Proofs. `b` bounds the length of a block and `N` the number of elements in a tree of tails. Building a block costs one replay
(`mkBlkT_made`); an operation makes at most eight replays, and one insertion and one deletion in the tree of every later
block (`stepT_made`).
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg Tally

/-- What the counts use about a block. -/
structure Light (N : ℕ) (B : Blk) : Prop where
  len : B.len = B.vals.length
  valid : Ordnode.Valid B.after
  size : Ordnode.size B.after ≤ N

theorem light_of : ∀ {Bs : List Blk} {L : List ℤ} {N : ℕ}, BlksOK L Bs → (L ++ valsOf Bs).length ≤ N →
    ∀ B ∈ Bs, Light N B
  | C :: Bs, L, N, h, hN, B, hB => by
    rw [valsOf_cons, ← List.append_assoc] at hN
    rcases List.mem_cons.1 hB with rfl | hB
    · refine ⟨h.1.len, h.1.av, (size_le_of h.1.av h.1.as).trans (le_trans ?_ hN)⟩
      simp
    · exact light_of h.2 hN B hB

theorem mkBlkT_made {vs : List ℤ} {T : Ordnode ℤ} {b M N : ℕ} (hv : Ordnode.Valid T) (hs : Ordnode.size T ≤ M)
    (hb : vs.length ≤ b) (hN : M + b ≤ N) : (mkBlkT vs T).made ≤ 4 * replayE b N ∧
      Ordnode.Valid (mkBlkT vs T).val.after ∧ Ordnode.size (mkBlkT vs T).val.after ≤ M + b := by
  obtain ⟨h1, h2, h3⟩ := replayS_cost hv [] hb (N := N) (by omega)
  have e1 : (mkBlkT vs T).made = 4 * (replayS vs T []).cost := by
    simp only [mkBlkT, made_bind, made_plain, made_trees, made_pure, Nat.zero_add, Nat.add_zero]
  have e2 : (mkBlkT vs T).val.after = (replayS vs T []).val.1 := by
    simp only [mkBlkT, Tally.val_bind, val_trees, Tally.val_pure]
  rw [e1, e2]
  exact ⟨Nat.mul_le_mul_left _ h3, h1, by omega⟩

theorem waveLT_made (del : Bool) (lo top : ℤ) (wk : Ordnode ℤ) {N : ℕ} : ∀ (Bs : List Blk) (T : Ordnode ℤ) (α : ℤ)
    (β : WithTop ℤ), (∀ B ∈ Bs, Light N B) → (waveLT del lo top wk T α β Bs).made ≤ Bs.length * (4 * chgE N)
  | [], _, _, _, _ => by simp [waveLT]
  | B :: Bs, T, α, β, h => by
    have hB := h B List.mem_cons_self
    rw [List.length_cons, add_one_mul]
    simp only [waveLT, made_bind, made_plain, val_plain, Nat.zero_add]
    split
    · exact Nat.zero_le _
    · rename_i α' β' _
      have h1 := (changeS_cost del α' β' hB.valid hB.size).2.2
      have h2 := waveLT_made del lo top wk Bs B.after α' β' (fun C hC => h C (List.mem_cons_of_mem _ hC))
      simp only [made_bind, made_trees, made_pure]
      omega

theorem replaceT_made {del : Bool} {wk T : Ordnode ℤ} {B : Blk} {vs : List ℤ} {Bs : List Blk} {b N M : ℕ}
    (hv : Ordnode.Valid T) (hs : Ordnode.size T ≤ N) (hM : N + b ≤ M) (hB : B.vals.length ≤ b) (hvs : vs.length ≤ b)
    (h : ∀ C ∈ Bs, Light N C) :
    (replaceT del wk T B vs Bs).made ≤ 12 * replayE b M + Bs.length * (4 * chgE N) := by
  have h1 := fun ev => (replayS_cost hv ev hB (N := M) (by omega)).2.2
  have h2 := fun ev => (replayS_cost hv ev hvs (N := M) (by omega)).2.2
  have h3 := (mkBlkT_made hv hs hvs hM).1
  have key : ∀ A1 A2 A3 A4 : ℕ, A1 ≤ replayE b M → A2 ≤ replayE b M → A3 ≤ 4 * replayE b M →
      A4 ≤ Bs.length * (4 * chgE N) →
      4 * A1 + (4 * A2 + (A3 + A4)) ≤ 12 * replayE b M + Bs.length * (4 * chgE N) := by omega
  simp only [replaceT, made_bind, made_plain, made_trees, val_plain, val_trees, Nat.zero_add]
  refine key _ _ _ _ (h1 _) (h2 _) h3 ?_
  split
  · exact Nat.zero_le _
  · simp only [made_bind, made_plain, made_pure, val_plain, Nat.zero_add, Nat.add_zero]
    exact waveLT_made _ _ _ _ _ _ _ _ h

theorem insBT_made (wk : Ordnode ℤ) (y : ℤ) {b N M : ℕ} (hb1 : 1 ≤ b) (hM : N + b ≤ M) : ∀ (Bs : List Blk) (i : ℕ)
    (T : Ordnode ℤ), Ordnode.Valid T → Ordnode.size T ≤ N → (∀ C ∈ Bs, Light N C) →
    (∀ C ∈ Bs, C.vals.length + 1 ≤ b) →
    (insBT wk y i T Bs).made ≤ 12 * replayE b M + Bs.length * (4 * chgE N)
  | [], _, T, hv, hs, _, _ => by
    have h3 := (mkBlkT_made (vs := [y]) hv hs hb1 hM).1
    simp only [insBT, made_bind, made_plain, made_pure, List.length_nil]
    omega
  | B :: Bs, i, T, hv, hs, h, hb => by
    have hB := h B List.mem_cons_self
    have hbB := hb B List.mem_cons_self
    have h' : ∀ C ∈ Bs, Light N C := fun C hC => h C (List.mem_cons_of_mem _ hC)
    have hl : (insL y i B.vals).val.length ≤ b := by
      rw [(insL_spec y i B.vals).1]
      have := congrArg List.length (List.take_append_drop i B.vals)
      simp only [List.length_append, List.length_cons] at this ⊢; omega
    have h1 := replaceT_made (del := false) (wk := wk) hv hs hM (by omega : B.vals.length ≤ b) hl h'
    have h2 := insBT_made wk y hb1 hM Bs (i - B.len) B.after hB.valid hB.size h'
      (fun C hC => hb C (List.mem_cons_of_mem _ hC))
    rw [List.length_cons, add_one_mul]
    simp only [insBT, made_bind, made_plain, made_pure, made_ite, val_plain]
    split_ifs <;> omega

theorem delL_length : ∀ (i : ℕ) (l : List ℤ), (delL i l).val.2.length ≤ l.length
  | _, [] => by simp [delL]
  | 0, _ :: _ => by simp [delL]
  | i + 1, _ :: l => by
    have := delL_length i l
    simp only [delL, Steps.val_bind, Steps.val_pure, List.length_cons]; omega

theorem delBT_made (wk : Ordnode ℤ) {b N M : ℕ} (hM : N + b ≤ M) : ∀ (Bs : List Blk) (i : ℕ)
    (T : Ordnode ℤ), Ordnode.Valid T → Ordnode.size T ≤ N → (∀ C ∈ Bs, Light N C) → (∀ C ∈ Bs, C.vals.length ≤ b) →
    (delBT wk i T Bs).made ≤ 12 * replayE b M + Bs.length * (4 * chgE N)
  | [], _, T, _, _, _, _ => by
    simp only [delBT, made_bind, made_plain, made_pure]
    omega
  | B :: Bs, i, T, hv, hs, h, hb => by
    have hB := h B List.mem_cons_self
    have hbB := hb B List.mem_cons_self
    have h' : ∀ C ∈ Bs, Light N C := fun C hC => h C (List.mem_cons_of_mem _ hC)
    have h1 := replaceT_made (del := true) (wk := wk) hv hs hM hbB ((delL_length i B.vals).trans hbB) h'
    have h2 := delBT_made wk hM Bs (i - B.len) B.after hB.valid hB.size h'
      (fun C hC => hb C (List.mem_cons_of_mem _ hC))
    rw [List.length_cons, add_one_mul]
    simp only [delBT, made_bind, made_plain, made_pure, made_ite, val_plain]
    split_ifs <;> omega

theorem splitT_made (m : ℕ) {b N M : ℕ} (hM : N + 2 * b ≤ M) : ∀ (Bs : List Blk) (T : Ordnode ℤ), Ordnode.Valid T →
    Ordnode.size T ≤ N → (∀ C ∈ Bs, Light N C) → (∀ C ∈ Bs, C.vals.length ≤ b) →
    (splitT m T Bs).made ≤ 8 * replayE b M
  | [], _, _, _, _, _ => by simp [splitT]
  | B :: Bs, T, hv, hs, h, hb => by
    have hB := h B List.mem_cons_self
    have hbB := hb B List.mem_cons_self
    have h2 := splitT_made m hM Bs B.after hB.valid hB.size (fun C hC => h C (List.mem_cons_of_mem _ hC))
      (fun C hC => hb C (List.mem_cons_of_mem _ hC))
    obtain ⟨a1, a2, a3⟩ := mkBlkT_made (vs := B.vals.take ((B.len + 1) / 2)) (b := b) (N := M) hv hs
      ((List.length_take_le' _ _).trans hbB) (by omega)
    have b1 := (mkBlkT_made (vs := B.vals.drop ((B.len + 1) / 2)) (b := b) (N := M) a2 a3
      (by rw [List.length_drop]; omega) (by omega)).1
    simp only [splitT, made_bind, made_plain, made_pure, made_ite, val_plain, val_takeL, val_dropL]
    split_ifs <;> omega

theorem mergeT_made {q b N M : ℕ} (hq : q ≤ b) (hM : N + b ≤ M) : ∀ (Bs : List Blk) (T : Ordnode ℤ), Ordnode.Valid T →
    Ordnode.size T ≤ N → (∀ C ∈ Bs, Light N C) → (mergeT q T Bs).made ≤ 4 * replayE b M
  | [], _, _, _, _ => by simp [mergeT]
  | [B], _, _, _, _ => by simp [mergeT]
  | B :: C :: Cs, T, hv, hs, h => by
    have hB := h B List.mem_cons_self
    have hC := h C (by simp)
    have h2 := mergeT_made hq hM (C :: Cs) B.after hB.valid hB.size (fun D hD => h D (List.mem_cons_of_mem _ hD))
    rw [mergeT]
    simp only [made_bind, made_plain, made_pure, made_ite, val_plain, val_appendL, Nat.zero_add, Nat.add_zero]
    split_ifs with hc
    · exact (mkBlkT_made hv hs (by rw [List.length_append, ← hB.len, ← hC.len]; omega) hM).1
    · exact h2

theorem mergesT_made (k : ℕ) {q b N M : ℕ} (hq : q ≤ b) (hM : N + b ≤ M) : ∀ (j : ℕ) (Bs : List Blk), BlksOK [] Bs →
    (valsOf Bs).length ≤ N → (mergesT k q j Bs).made ≤ j * (4 * replayE b M)
  | 0, _, _, _ => by simp [mergesT]
  | j + 1, Bs, h, hN => by
    obtain ⟨m1, m2, -, -⟩ := mergeS_spec q (N := N) hq Bs .nil [] h Ordnode.valid_nil rfl hN
    have h1 := mergeT_made hq hM Bs .nil Ordnode.valid_nil (Nat.zero_le _) (light_of (L := []) h hN)
    have h2 := mergesT_made k hq hM j (mergeS q .nil Bs).val m1 (by rw [m2]; exact hN)
    rw [← val_of_forget (mergeT_forget q Bs .nil)] at h2
    rw [add_one_mul]
    simp only [mergesT, made_bind, made_plain, made_pure, made_ite]
    split_ifs <;> (try simp only [val_plain]) <;> omega

theorem finishT_made {n k : ℕ} {wk : Ordnode ℤ} {Bs : List Blk} {b N M : ℕ} (h : BlksOK [] Bs)
    (hN : (valsOf Bs).length ≤ N) (hb : ∀ x ∈ lensOf Bs, x ≤ b) (hq : qOf (finishS n k wk Bs).val.k ≤ b)
    (hM : N + 2 * b ≤ M) : (finishT n k wk Bs).made ≤ 20 * replayE b M := by
  change qOf (climbS n 3 (k - 1)).val ≤ b at hq
  generalize hk : (climbS n 3 (k - 1)).val = k' at hq
  have hl := light_of (L := []) h hN
  obtain ⟨b1, -⟩ := boundS_spec k'
  have h1 := splitT_made (statS Bs).val.2 hM Bs .nil Ordnode.valid_nil (Nat.zero_le _) hl (vals_le h hb)
  obtain ⟨a1, a2, -, -⟩ := splitS_spec (statS Bs).val.2 (N := N) Bs .nil [] h Ordnode.valid_nil rfl hb hN
  rw [← val_of_forget (splitT_forget _ Bs .nil)] at a1 a2
  have h2 := mergesT_made k' hq (by omega : N + b ≤ M) 3 _ a1 (by rw [a2]; exact hN)
  have h3 := mergesT_made k' hq (by omega : N + b ≤ M) 3 Bs h hN
  have e : (finishT n k wk Bs).made = (balanceT k' Bs).made := by
    simp only [finishT, made_bind, made_plain, made_pure, val_plain, hk, Nat.zero_add, Nat.add_zero]
  rw [e]
  simp only [balanceT, made_bind, made_plain, made_pure, made_ite, Tally.val_ite, Tally.val_pure]
  split_ifs <;> simp only [val_plain, b1] <;> omega

/-- The nodes created by one operation, for `K` blocks. -/
def opM (K b N : ℕ) : ℕ := 32 * replayE b (N + 2 * b) + K * (4 * chgE N)

theorem stepT_made {l : List ℤ} {S : IState} (h : OKI l S) (o : Op) {b : ℕ} (hb : 2 * qOf S.k + 2 ≤ b)
    (hq : qOf (stepI S o).val.k ≤ b) : (stepT S o).made ≤ opM (2 * S.k + 3) b (l.length + 1) := by
  have hK := Nat.mul_le_mul_right (4 * chgE (l.length + 1)) h.length
  have hlt : ∀ C ∈ S.blks, Light (l.length + 1) C :=
    light_of (L := []) h.ok (by rw [List.nil_append, h.vals]; exact Nat.le_succ _)
  have hle : ∀ x ∈ lensOf S.blks, x + 1 ≤ b := fun x hx => (Nat.succ_le_succ (h.good.le x hx)).trans hb
  have hle' : ∀ C ∈ S.blks, C.vals.length + 1 ≤ b := by
    intro C hC
    have h1 : C.len + 1 ≤ b := hle C.len (List.mem_map_of_mem hC)
    rwa [(hlt C hC).len] at h1
  have hsz : Ordnode.size S.wk ≤ l.length := by rw [DynLIS.size_eq_card h.wv, h.ws]; exact List.toFinset_card_le _
  unfold opM
  cases o with
  | ins i y =>
    by_cases hi : i ≤ S.n
    · have hi' : i ≤ l.length := by rw [← h.n]; exact hi
      have hwk : (insertS y S.wk).val = Ordnode.insert y S.wk := by rw [insertS_eq, val_ofPair, DynLIS.insertC_fst]
      have hwv : Ordnode.Valid (insertS y S.wk).val := by rw [hwk]; exact Ordnode.insert.valid y h.wv
      have hws : DynLIS.tset (insertS y S.wk).val = insert y l.toFinset := by rw [hwk, DynLIS.tset_insert h.wv, h.ws]
      have hsz' : Ordnode.size (insertS y S.wk).val ≤ l.length + 1 := by
        rw [DynLIS.size_eq_card hwv, hws]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (List.toFinset_card_le _))
      obtain ⟨r1, ⟨X, Y, r2, r3, r4⟩, r5, -⟩ := insB_spec (y := y) (b := b) hwv hsz' (by omega) S.blks i .nil [] h.ok
        (by rw [h.vals]; exact hi') hle Ordnode.valid_nil rfl
        (fun v hv => by rw [hws]; rw [List.nil_append, h.vals] at hv; simp [hv]) (by rw [hws]; simp)
        (by rw [List.nil_append, h.vals])
      have h1 := insBT_made (insertS y S.wk).val y (b := b) (N := l.length + 1) (M := l.length + 1 + 2 * b) (by omega)
        (by omega) S.blks i .nil Ordnode.valid_nil (Nat.zero_le _) hlt hle'
      have hR : (stepI S (.ins i y)).val =
          (finishS (S.n + 1) S.k (insertS y S.wk).val (insB (insertS y S.wk).val y i .nil S.blks).val).val := by
        simp only [stepI, insertI, Steps.val_bind, Steps.val_ite, hi, ↓reduceIte]
      rw [hR] at hq
      have hlens : ∀ x ∈ lensOf (insB (insertS y S.wk).val y i .nil S.blks).val, x ≤ b := by
        intro x hx
        rcases r5 with ⟨-, e2⟩ | ⟨A, w, C, e1, e2⟩
        · rw [e2] at hx; simp at hx; omega
        · rw [e2] at hx
          have g : ∀ z ∈ A ++ w :: C, z + 1 ≤ b := e1 ▸ hle
          rcases List.mem_append.1 hx with hx | hx
          · have := g x (by simp [hx]); omega
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact g w (by simp)
            · have := g x (by simp [hx]); omega
      have hvl : (valsOf (insB (insertS y S.wk).val y i .nil S.blks).val).length ≤ l.length + 1 := by
        have : l.length = (X ++ Y).length := by rw [← r2, h.vals]
        rw [r4, this]; simp; omega
      have h2 := finishT_made (M := l.length + 1 + 2 * b) r1 hvl hlens hq le_rfl
      simp only [stepT, insertT, made_bind, made_plain, made_ite, val_plain, hi, ↓reduceIte,
        val_of_forget (insBT_forget _ _ _ _ _)]
      omega
    · simp only [stepT, insertT, made_bind, made_plain, made_ite, made_pure, hi, ↓reduceIte]
      omega
  | del i =>
    by_cases hi : i < S.n
    · have hi' : i < l.length := by rw [← h.n]; exact hi
      obtain ⟨r1, ⟨X, z, Y, r2, r3, r4, r5⟩, ⟨A, x, C, e1, e2⟩, -⟩ := delB_spec (b := b) (N := l.length + 1) h.wv
        (hsz.trans (Nat.le_succ _)) S.blks i .nil [] h.ok (by rw [h.vals]; exact hi')
        (fun x hx => (Nat.le_succ x).trans (hle x hx)) Ordnode.valid_nil rfl
        (fun v hv => by rw [h.ws]; rw [List.nil_append, h.vals] at hv; simp [hv])
        (by rw [List.nil_append, h.vals]; exact Nat.le_succ _)
      have h1 := delBT_made S.wk (b := b) (N := l.length + 1) (M := l.length + 1 + 2 * b)
        (by omega) S.blks i .nil Ordnode.valid_nil (Nat.zero_le _) hlt (fun C hC => (Nat.le_succ _).trans (hle' C hC))
      have hlens : ∀ w ∈ lensOf (delB S.wk i .nil S.blks).val.2, w ≤ b := by
        intro w hw
        rw [e2] at hw
        have g : ∀ z ∈ A ++ (x + 1) :: C, z + 1 ≤ b := e1 ▸ hle
        rcases List.mem_append.1 hw with hw | hw
        · exact (Nat.le_succ w).trans (g w (by simp [hw]))
        · rcases List.mem_cons.1 hw with rfl | hw
          · have := g (w + 1) (by simp); omega
          · exact (Nat.le_succ w).trans (g w (by simp [hw]))
      have hvl : (valsOf (delB S.wk i .nil S.blks).val.2).length ≤ l.length + 1 := by
        have : l.length = (X ++ z :: Y).length := by rw [← r2, h.vals]
        rw [r4, this]; simp; omega
      have h2 : ∀ wk, (finishT (S.n - 1) S.k wk (delB S.wk i .nil S.blks).val.2).made ≤
          20 * replayE b (l.length + 1 + 2 * b) := by
        intro wk
        refine finishT_made r1 hvl hlens ?_ le_rfl
        have hR : (stepI S (.del i)).val.k = (climbS (S.n - 1) 3 (S.k - 1)).val := by
          simp only [stepI, deleteI, Steps.val_bind, Steps.val_ite, hi, ↓reduceIte, r5]
          split_ifs <;> rfl
        rw [hR] at hq; exact hq
      simp only [stepT, deleteT, made_bind, made_plain, made_ite, hi, ↓reduceIte,
        val_of_forget (delBT_forget _ _ _ _), r5, made_pure, Tally.val_pure]
      have g1 := h2 S.wk
      have g2 := h2 (eraseS z S.wk).val
      split_ifs <;> (try simp only [val_plain]) <;> omega
    · simp only [stepT, deleteT, made_bind, made_plain, made_ite, made_pure, hi, ↓reduceIte]
      omega

/-! ### Preprocessing -/

theorem chunksT_made {q N M : ℕ} (hM : N + q ≤ M) : ∀ (fuel : ℕ) (T : Ordnode ℤ) (l : List ℤ), Ordnode.Valid T →
    Ordnode.size T + l.length ≤ N → (chunksT q fuel T l).made ≤ (chunksT q fuel T l).val.length * (4 * replayE q M)
  | 0, _, _, _, _ => by simp [chunksT]
  | _ + 1, _, [], _, _ => by simp [chunksT]
  | fuel + 1, T, z :: l, hv, hs => by
    obtain ⟨w, hw⟩ : ∃ w, w = z :: l := ⟨_, rfl⟩
    rw [← hw] at hs ⊢
    have hl : (w.take q).length ≤ q := List.length_take_le _ _
    obtain ⟨a1, a2, -⟩ := mkBlkT_made (vs := w.take q) (b := q) (M := N) (N := M) hv (by omega) hl hM
    have a3 := (mkBlkT_made (vs := w.take q) (b := (w.take q).length) (N := Ordnode.size T + (w.take q).length) hv
      le_rfl le_rfl le_rfl).2.2
    have hd := congrArg List.length (List.take_append_drop q w)
    rw [List.length_append] at hd
    have ih := chunksT_made hM fuel (mkBlkT (w.take q) T).val.after (w.drop q) a2 (by omega)
    have e : chunksT q (fuel + 1) T w = (do
        plain tick
        let a ← plain (takeL q w)
        let r ← plain (dropL q w)
        let B ← mkBlkT a T
        let Bs ← chunksT q fuel B.after r
        return B :: Bs) := by rw [hw]; rfl
    rw [e]
    simp only [made_bind, made_plain, made_pure, val_plain, val_takeL, val_dropL, Tally.val_bind, Tally.val_pure,
      List.length_cons, add_one_mul]
    omega

theorem buildT_made (l : List ℤ) :
    (buildT l).made ≤ (buildI l).val.blks.length * (4 * replayE (qOf (buildI l).val.k) (l.length + qOf (buildI l).val.k)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = (climbS l.length l.length 0).val := ⟨_, rfl⟩
  have e1 : (buildI l).val.k = k := hk.symm
  have e2 : (buildI l).val.blks = (chunksT (qOf k) l.length .nil l).val := by
    rw [val_of_forget (chunksT_forget _ _ _ _), ← (boundS_spec k).1, hk]; rfl
  have e3 : (buildT l).made = (chunksT (qOf k) l.length .nil l).made := by
    rw [← (boundS_spec k).1, hk]
    simp only [buildT, made_bind, made_plain, made_pure, val_plain, val_lenL, Nat.zero_add, Nat.add_zero]
  rw [e1, e2, e3]
  exact chunksT_made le_rfl _ _ _ Ordnode.valid_nil (by simp)

end RangeLIS.SqrtIndel
