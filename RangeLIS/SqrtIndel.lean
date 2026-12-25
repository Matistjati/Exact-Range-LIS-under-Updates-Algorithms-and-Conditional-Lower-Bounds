import RangeLIS.SqrtIndelNum

/-!
# The √N structure under insertions and deletions, with every operation counted

Main results, for every list `l` of integers and every sequence `ops` of insertions and deletions at any positions:
* `runI_ok`: the state after `ops` is right for the list `applyAll l ops` (`OKI`).
* `reportI_exact`, `reportI_cost`: the report is the length of a longest strictly increasing subsequence; one step.
* `prefixI_spec`: the same for the first `r` elements, `6200 · balLen n · L` steps.
* `stepI_real`: **one operation takes at most `9.3 · 10⁶ (√n + 1) L^(5/2)` steps**, worst case, `n` being the current length.
* `buildI_cost`: preprocessing takes at most `230000 (n + 1) L²` steps.
* `runI_cells`: the state has at most `45 (n + 1) L + 4 ⌊√n⌋ · LIS` cells.
-/

namespace RangeLIS

namespace SqrtIndel

open Steps SqrtAlg DynLIS

/-- The state `S` is right for the list `l`. -/
structure OKI (l : List ℤ) (S : IState) : Prop where
  n : S.n = l.length
  ok : BlksOK [] S.blks
  vals : valsOf S.blks = l
  good : Good l.length S.k (lensOf S.blks)
  wv : Ordnode.Valid S.wk
  ws : tset S.wk = l.toFinset
  ans : S.ans = DynLIS.lis l

theorem OKI.length {l : List ℤ} {S : IState} (h : OKI l S) : S.blks.length ≤ 2 * S.k + 3 := by
  rw [← lensOf_length]; exact h.good.len

/-! ### Balancing -/

theorem splitN_length (m : ℕ) : ∀ ls : List ℕ, (splitN m ls).length ≤ ls.length + 1
  | [] => by simp [splitN]
  | x :: xs => by
    have := splitN_length m xs
    unfold splitN; split_ifs <;> simp only [List.length_cons] <;> omega

theorem balanceS_spec {k b N : ℕ} {Bs : List Blk} (h : BlksOK [] Bs) (hb : ∀ x ∈ lensOf Bs, x ≤ b) (hq : qOf k ≤ b)
    (hN : (valsOf Bs).length ≤ N) :
    BlksOK [] (balanceS k Bs).val ∧ valsOf (balanceS k Bs).val = valsOf Bs ∧
      lensOf (balanceS k Bs).val = balN k (lensOf Bs) ∧
      (balanceS k Bs).cost ≤ 3 * Nat.size (k + 1) + 4 * cutE (Bs.length + 1) b N + 4 * Bs.length + 20 := by
  obtain ⟨b1, b2⟩ := boundS_spec k
  obtain ⟨s1, s2⟩ := statS_spec Bs
  obtain ⟨r, hr⟩ : ∃ r, r = (if qOf k + 1 < (lensOf Bs).foldr max 0 then splitS ((lensOf Bs).foldr max 0) .nil Bs
    else pure Bs : Steps (List Blk)) := ⟨_, rfl⟩
  have hsplit : BlksOK [] r.val ∧ valsOf r.val = valsOf Bs ∧
      lensOf r.val = (if qOf k + 1 < (lensOf Bs).foldr max 0 then splitN ((lensOf Bs).foldr max 0) (lensOf Bs)
        else lensOf Bs) ∧ r.val.length ≤ Bs.length + 1 ∧ r.cost ≤ cutE (Bs.length + 1) b N := by
    rw [hr]
    split_ifs with hm
    · obtain ⟨a1, a2, a3, a4⟩ := splitS_spec ((lensOf Bs).foldr max 0) (N := N) Bs .nil [] h Ordnode.valid_nil rfl hb hN
      refine ⟨a1, a2, a3, ?_, a4.trans (by unfold cutE; omega)⟩
      rw [← lensOf_length, a3, ← lensOf_length Bs]; exact splitN_length _ _
    · exact ⟨h, rfl, rfl, Nat.le_succ _, Nat.zero_le _⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := hsplit
  obtain ⟨m1, m2, m3, m4⟩ := mergesS_spec k (qOf k) (N := N) hq 3 r.val r1 (by rw [r2]; exact hN)
  have hv : (balanceS k Bs).val = (mergesS k (qOf k) 3 r.val).val := by
    simp only [balanceS, val_bind, b1, s1]
    rw [hr]; split_ifs <;> rfl
  have hc : (balanceS k Bs).cost = 1 + ((boundS k).cost + ((Bs.length + 1) + (r.cost +
      (mergesS k (qOf k) 3 r.val).cost))) := by
    simp only [balanceS, cost_bind, cost_tick, b1, s1, s2]
    rw [hr]; split_ifs <;> rfl
  rw [hv, hc]
  refine ⟨m1, m2.trans r2, ?_, ?_⟩
  · rw [m3, r3]; rfl
  · have : cutE r.val.length b N ≤ cutE (Bs.length + 1) b N := by unfold cutE; omega
    omega

theorem finishS_spec {n k n₀ k₀ N : ℕ} {wk : Ordnode ℤ} {Bs : List Blk} {l : List ℤ} (h : BlksOK [] Bs)
    (hv : valsOf Bs = l) (hn : n = l.length) (hp : Pre n k n₀ k₀ (lensOf Bs)) (hkk : k ≤ k₀ + 1)
    (hb : ∀ x ∈ lensOf Bs, x ≤ 2 * qOf k₀ + 2) (hN : l.length ≤ N) (hwv : Ordnode.Valid wk)
    (hws : tset wk = l.toFinset) :
    OKI l (finishS n k₀ wk Bs).val ∧
      (finishS n k₀ wk Bs).cost ≤ finishE (2 * k₀ + 3) (2 * qOf k₀ + 2) N (Nat.size (k + 1)) := by
  have hk0 := hp.k₀_le
  have hK : Bs.length ≤ 2 * k₀ + 3 := by rw [← lensOf_length]; exact hp.len
  obtain ⟨c1, c2⟩ := climbS_spec hp.isK 3 (k₀ - 1) (by omega) (by omega)
  have hq : qOf k ≤ 2 * qOf k₀ + 2 := by
    have := qOf_mono hkk; have := qOf_succ k₀; omega
  obtain ⟨b1, b2, b3, b4⟩ := balanceS_spec (N := N) h hb hq (by rw [hv]; exact hN)
  obtain ⟨s1, s2⟩ := lastS_spec' (balanceS k Bs).val .nil [] b1 Ordnode.valid_nil rfl
  have hg := good_bal hp
  rw [← b3] at hg
  have hval : (finishS n k₀ wk Bs).val = ⟨n, k, (balanceS k Bs).val, wk, DynLIS.lis l⟩ := by
    simp only [finishS, val_bind, val_pure, c1, s1, b2, hv, List.nil_append]
  have hcost : (finishS n k₀ wk Bs).cost = 1 + ((climbS n 3 (k₀ - 1)).cost + ((balanceS k Bs).cost +
      (((balanceS k Bs).val.length + 1) + 0))) := by
    simp only [finishS, cost_bind, cost_tick, cost_pure, c1, s2]
  have hlen := hg.len
  rw [lensOf_length] at hlen
  rw [hval, hcost]
  subst hn
  refine ⟨⟨rfl, b1, b2.trans hv, hg, hwv, hws, rfl⟩, ?_⟩
  have e1 : (k - (k₀ - 1) + 1) * (Nat.size (k + 1) + 2) ≤ 3 * (Nat.size (k + 1) + 2) := Nat.mul_le_mul_right _ (by omega)
  have e2 : cutE (Bs.length + 1) (2 * qOf k₀ + 2) N ≤ cutE (2 * k₀ + 3 + 1) (2 * qOf k₀ + 2) N := by unfold cutE; omega
  unfold finishE
  omega

/-! ### One operation -/

theorem insertIdx_append (y : ℤ) : ∀ X Y : List ℤ, (X ++ Y).insertIdx X.length y = X ++ y :: Y
  | [], Y => by simp
  | x :: X, Y => by
    rw [List.cons_append, List.length_cons, List.insertIdx_succ_cons, insertIdx_append y X Y, List.cons_append]

theorem eraseIdx_append (z : ℤ) : ∀ X Y : List ℤ, (X ++ z :: Y).eraseIdx X.length = X ++ Y
  | [], Y => by simp
  | x :: X, Y => by
    rw [List.cons_append, List.length_cons, List.eraseIdx_cons_succ, eraseIdx_append z X Y, List.cons_append]

theorem insertI_spec {l : List ℤ} {S : IState} (h : OKI l S) {i : ℕ} (hi : i ≤ l.length) (y : ℤ) :
    ∃ σ ≤ Nat.log 2 (l.length + 2) + 5, OKI (l.insertIdx i y) (insertI S i y).val ∧
      (insertI S i y).cost ≤ opE (2 * S.k + 3) (2 * qOf S.k + 2) (l.length + 1) σ := by
  obtain ⟨k', hk'⟩ := isK_exists (l.length + 1)
  have hk1 := h.good.isK
  have hkk := hk1.succ hk'
  -- the tree of the values
  have hwk : (insertS y S.wk).val = Ordnode.insert y S.wk := by rw [insertS_eq, val_ofPair, insertC_fst]
  have hwv : Ordnode.Valid (insertS y S.wk).val := by rw [hwk]; exact Ordnode.insert.valid y h.wv
  have hws : tset (insertS y S.wk).val = insert y l.toFinset := by rw [hwk, tset_insert h.wv, h.ws]
  have hsz : Ordnode.size S.wk ≤ l.length := by rw [size_eq_card h.wv, h.ws]; exact List.toFinset_card_le _
  have hsz' : Ordnode.size (insertS y S.wk).val ≤ l.length + 1 := by
    rw [size_eq_card hwv, hws]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (List.toFinset_card_le _))
  have hwc : (insertS y S.wk).cost ≤ 3 * Nat.log 2 (l.length + 1 + 1) + 9 := by
    have h1 := insertC_cost y S.wk
    have h2 := hgt_le_of_size h.wv (show Ordnode.size S.wk ≤ l.length + 1 by omega)
    rw [insertS_eq, cost_ofPair]; omega
  have hle : ∀ x ∈ lensOf S.blks, x + 1 ≤ 2 * qOf S.k + 2 := fun x hx => Nat.succ_le_succ (h.good.le x hx)
  obtain ⟨r1, ⟨X, Y, r2, r3, r4⟩, r5, r6⟩ := insB_spec (y := y) hwv hsz' (by omega) S.blks i .nil [] h.ok
    (by rw [h.vals]; exact hi) hle Ordnode.valid_nil rfl
    (fun v hv => by rw [hws]; rw [List.nil_append, h.vals] at hv; simp [hv]) (by rw [hws]; simp)
    (by rw [List.nil_append, h.vals])
  obtain ⟨R, hR⟩ : ∃ R, R = insB (insertS y S.wk).val y i .nil S.blks := ⟨_, rfl⟩
  simp only [← hR] at r1 r4 r5 r6
  have hl : l = X ++ Y := h.vals.symm.trans r2
  have hl' : l.insertIdx i y = X ++ y :: Y := by rw [hl, ← r3]; exact insertIdx_append y X Y
  have hlen' : (l.insertIdx i y).length = l.length + 1 := by rw [hl', hl]; simp; omega
  have hpre : Pre (l.length + 1) k' l.length S.k (lensOf R.val) := by
    rcases r5 with ⟨e1, e2⟩ | ⟨A, x, C, e1, e2⟩
    · have h0 : l.length = 0 := by rw [← h.good.sum, e1]; rfl
      rw [e2, h0]; rw [h0] at hk1 hk'
      exact pre_ins_nil hk1 hk'
    · rw [e2]; have hg := h.good; rw [e1] at hg; exact pre_ins hg hk'
  have hlens : ∀ x ∈ lensOf R.val, x ≤ 2 * qOf S.k + 2 := by
    intro x hx
    rcases r5 with ⟨e1, e2⟩ | ⟨A, w, C, e1, e2⟩
    · rw [e2] at hx; simp at hx; omega
    · rw [e2] at hx
      have g : ∀ z ∈ A ++ w :: C, z + 1 ≤ 2 * qOf S.k + 2 := e1 ▸ hle
      rcases List.mem_append.1 hx with hx | hx
      · have := g x (by simp [hx]); omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact g w (by simp)
        · have := g x (by simp [hx]); omega
  obtain ⟨f1, f2⟩ := finishS_spec (N := l.length + 1) (wk := (insertS y S.wk).val) r1 (r4.trans hl'.symm) hlen'.symm hpre
    hkk hlens hlen'.le hwv (by rw [hws, hl', hl]; ext v; simp)
  have hsn : i ≤ S.n := by rw [h.n]; exact hi
  have hr : (insertI S i y).val = (finishS (l.length + 1) S.k (insertS y S.wk).val R.val).val ∧
      (insertI S i y).cost = 1 + ((insertS y S.wk).cost + (R.cost +
        (finishS (l.length + 1) S.k (insertS y S.wk).val R.val).cost)) := by
    constructor <;> simp only [insertI, val_bind, cost_bind, cost_tick, val_ite, cost_ite, hsn, hi, ↓reduceIte, ← hR, h.n]
  have hσ : Nat.size (k' + 1) ≤ Nat.log 2 (l.length + 2) + 5 := by
    have h1 := size_succ_le k'
    have h2 := size_le_L (n := l.length + 1) hk'.le_n
    have h3 : Nat.log 2 (l.length + 1 + 2) ≤ Nat.log 2 (l.length + 2) + 1 := by
      have e : Nat.log 2 ((l.length + 2) * 2) = Nat.log 2 (l.length + 2) + 1 := Nat.log_mul_base (by norm_num) (by omega)
      have := Nat.log_mono_right (b := 2) (show l.length + 1 + 2 ≤ (l.length + 2) * 2 by omega)
      omega
    omega
  refine ⟨Nat.size (k' + 1), hσ, ?_, ?_⟩
  · rw [hr.1]; exact f1
  · rw [hr.2]
    have e3 : editE S.blks.length (2 * qOf S.k + 2) (l.length + 1) ≤ editE (2 * S.k + 3) (2 * qOf S.k + 2) (l.length + 1) := by
      have := h.length
      unfold editE; gcongr
    unfold opE
    omega

theorem deleteI_spec {l : List ℤ} {S : IState} (h : OKI l S) {i : ℕ} (hi : i < l.length) :
    ∃ σ ≤ Nat.log 2 (l.length + 2) + 5, OKI (l.eraseIdx i) (deleteI S i).val ∧
      (deleteI S i).cost ≤ opE (2 * S.k + 3) (2 * qOf S.k + 2) (l.length + 1) σ := by
  obtain ⟨n', hn'⟩ : ∃ n', l.length = n' + 1 := ⟨l.length - 1, by omega⟩
  obtain ⟨k', hk'⟩ := isK_exists n'
  have hk1 := h.good.isK
  rw [hn'] at hk1
  have hkk := hk'.mono hk1 (Nat.le_succ _)
  have hsz : Ordnode.size S.wk ≤ l.length := by rw [size_eq_card h.wv, h.ws]; exact List.toFinset_card_le _
  have hgw := hgt_le_of_size h.wv (show Ordnode.size S.wk ≤ l.length + 1 by omega)
  have hle : ∀ x ∈ lensOf S.blks, x ≤ 2 * qOf S.k + 2 := fun x hx => (h.good.le x hx).trans (Nat.le_succ _)
  obtain ⟨r1, ⟨X, z, Y, r2, r3, r4, r5⟩, ⟨A, x, C, e1, e2⟩, r6⟩ := delB_spec (N := l.length + 1) h.wv (hsz.trans (Nat.le_succ _))
    S.blks i .nil [] h.ok (by rw [h.vals]; exact hi) hle Ordnode.valid_nil rfl
    (fun v hv => by rw [h.ws]; rw [List.nil_append, h.vals] at hv; simp [hv])
    (by rw [List.nil_append, h.vals]; exact Nat.le_succ _)
  obtain ⟨R, hR⟩ : ∃ R, R = delB S.wk i .nil S.blks := ⟨_, rfl⟩
  simp only [← hR] at r1 r4 r5 r6 e2
  have hl : l = X ++ z :: Y := h.vals.symm.trans r2
  have hl' : l.eraseIdx i = X ++ Y := by rw [hl, ← r3]; exact eraseIdx_append z X Y
  have hlen' : (l.eraseIdx i).length = n' := by
    rw [hl']; have := hn'; rw [hl] at this; simp at this ⊢; omega
  have hpre : Pre n' k' (n' + 1) S.k (lensOf R.val.2) := by
    have hg := h.good
    rw [e1, hn'] at hg
    rw [e2]; exact pre_del hg hk'
  have hlens : ∀ w ∈ lensOf R.val.2, w ≤ 2 * qOf S.k + 2 := by
    intro w hw
    rw [e2] at hw
    have g : ∀ z ∈ A ++ (x + 1) :: C, z ≤ 2 * qOf S.k + 2 := e1 ▸ hle
    rcases List.mem_append.1 hw with hw | hw
    · exact g w (by simp [hw])
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact (Nat.le_succ _).trans (g (w + 1) (by simp))
      · exact g w (by simp [hw])
  -- the value leaves the tree if it was the last one
  have hbt : ∀ B ∈ R.val.2, hgt B.bt ≤ 3 * Nat.log 2 (l.length + 1 + 1) + 8 := by
    have key : ∀ (Bs : List Blk) (L : List ℤ), BlksOK L Bs → ∀ B ∈ Bs, Ordnode.Valid B.bt ∧
        Ordnode.size B.bt ≤ (valsOf Bs).length := by
      intro Bs
      induction Bs with
      | nil => intro _ _ B hB; simp at hB
      | cons D Bs ih =>
        intro L hD B hB
        rw [valsOf_cons, List.length_append]
        rcases List.mem_cons.1 hB with rfl | hB
        · refine ⟨hD.1.btv, ?_⟩
          rw [size_eq_card hD.1.btv, hD.1.bts]
          exact (List.toFinset_card_le _).trans (Nat.le_add_right _ _)
        · obtain ⟨g1, g2⟩ := ih _ hD.2 B hB
          exact ⟨g1, by omega⟩
    intro B hB
    obtain ⟨g1, g2⟩ := key _ _ r1 B hB
    refine hgt_le_of_size g1 (g2.trans ?_)
    rw [r4, ← hl', hlen']; omega
  obtain ⟨o1, o2⟩ := occursS_spec z r1 hbt
  obtain ⟨W, hW⟩ : ∃ W, W = (do
        let m ← occursS z R.val.2
        if m then pure S.wk else eraseS z S.wk : Steps (Ordnode ℤ)) := ⟨_, rfl⟩
  have hR2 : R.val.2.length = S.blks.length := by
    rw [← lensOf_length, ← lensOf_length S.blks, e1, e2]; simp
  have hWs : Ordnode.Valid W.val ∧ tset W.val = (l.eraseIdx i).toFinset ∧
      W.cost ≤ S.blks.length * (3 * Nat.log 2 (l.length + 1 + 1) + 10) + 1 + (3 * Nat.log 2 (l.length + 1 + 1) + 10) := by
    rw [hR2, show 3 * Nat.log 2 (l.length + 1 + 1) + 8 + 2 = 3 * Nat.log 2 (l.length + 1 + 1) + 10 from rfl] at o2
    rw [hW]
    simp only [val_bind, cost_bind, val_ite, cost_ite, val_pure, cost_pure]
    by_cases hm : (occursS z R.val.2).val = true
    · have hz := o1.1 hm
      rw [r4] at hz
      simp only [hm, ↓reduceIte]
      refine ⟨h.wv, ?_, by omega⟩
      rw [h.ws, hl', hl]
      ext v
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hz ⊢
      constructor
      · rintro (hv | rfl | hv) <;> tauto
      · tauto
    · have hz : z ∉ X ++ Y := fun hc => hm (o1.2 (by rw [r4]; exact hc))
      obtain ⟨g1, g2⟩ := eraseS_spec z S.wk
      have g3 := eraseC_cost z S.wk
      rw [eraseC_fst] at g1
      simp only [hm, Bool.false_eq_true, ↓reduceIte, g1]
      refine ⟨Ordnode.erase.valid z h.wv, ?_, by omega⟩
      rw [tset_erase h.wv, h.ws, hl', hl]
      ext v
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, List.mem_cons] at hz ⊢
      constructor
      · rintro ⟨hv, hv'⟩; tauto
      · rintro hv
        refine ⟨?_, by tauto⟩
        rintro rfl; exact hz hv
  obtain ⟨w1, w2, w3⟩ := hWs
  obtain ⟨f1, f2⟩ := finishS_spec (N := l.length + 1) (wk := W.val) r1 (r4.trans hl'.symm) hlen'.symm hpre
    (by omega) hlens (by omega) w1 w2
  have hsn : i < S.n := by rw [h.n]; exact hi
  have hn1 : S.n - 1 = n' := by rw [h.n]; omega
  have hr : (deleteI S i).val = (finishS n' S.k W.val R.val.2).val ∧
      (deleteI S i).cost = 1 + (R.cost + (W.cost + (finishS n' S.k W.val R.val.2).cost)) := by
    by_cases hm : (occursS z R.val.2).val = true <;> constructor <;>
      simp only [deleteI, val_bind, cost_bind, cost_tick, val_ite, cost_ite, hsn, ↓reduceIte, ← hR, r5, hW, hn1, hm,
        Bool.false_eq_true, Nat.add_assoc]
  have hσ : Nat.size (k' + 1) ≤ Nat.log 2 (l.length + 2) + 5 := by
    have h1 := size_succ_le k'
    have h2 := size_le_L (n := l.length) (hk'.le_n.trans (by omega))
    omega
  refine ⟨Nat.size (k' + 1), hσ, ?_, ?_⟩
  · rw [hr.1]; exact f1
  · rw [hr.2]
    have hK := h.length
    have e3 : editE S.blks.length (2 * qOf S.k + 2) (l.length + 1) ≤ editE (2 * S.k + 3) (2 * qOf S.k + 2) (l.length + 1) := by
      unfold editE; gcongr
    have e4 : S.blks.length * (3 * Nat.log 2 (l.length + 1 + 1) + 10) ≤
        (2 * S.k + 3) * (3 * Nat.log 2 (l.length + 1 + 1) + 10) := Nat.mul_le_mul_right _ hK
    unfold opE
    omega

/-- **One operation**: the state stays right, and the steps are bounded in the current length. -/
theorem stepI_spec {l : List ℤ} {S : IState} (h : OKI l S) (o : Op) :
    OKI (o.apply l) (stepI S o).val ∧
      (stepI S o).cost ≤ 9300000 * balLen l.length * (Nat.log 2 (l.length + 2) + 1) ^ 2 := by
  have h1 : 1 ≤ 9300000 * balLen l.length * (Nat.log 2 (l.length + 2) + 1) ^ 2 :=
    Nat.one_le_iff_ne_zero.2 (by have := balLen_pos l.length; positivity)
  cases o with
  | ins i y =>
    by_cases hi : i ≤ l.length
    · obtain ⟨σ, hσ, a, b⟩ := insertI_spec h hi y
      exact ⟨a, b.trans (opE_num h.good.isK le_rfl hσ)⟩
    · have hn : ¬ i ≤ S.n := by rw [h.n]; exact hi
      have e : (stepI S (.ins i y)).val = S ∧ (stepI S (.ins i y)).cost = 1 := by
        constructor <;> simp only [stepI, insertI, val_bind, cost_bind, cost_tick, val_ite, cost_ite, hn, ↓reduceIte, val_pure,
          cost_pure]
      rw [e.1, e.2]
      refine ⟨?_, h1⟩
      change OKI (l.insertIdx i y) S
      rw [List.insertIdx_of_length_lt (by omega)]; exact h
  | del i =>
    by_cases hi : i < l.length
    · obtain ⟨σ, hσ, a, b⟩ := deleteI_spec h hi
      exact ⟨a, b.trans (opE_num h.good.isK le_rfl hσ)⟩
    · have hn : ¬ i < S.n := by rw [h.n]; exact hi
      have e : (stepI S (.del i)).val = S ∧ (stepI S (.del i)).cost = 1 := by
        constructor <;> simp only [stepI, deleteI, val_bind, cost_bind, cost_tick, val_ite, cost_ite, hn, ↓reduceIte, val_pure,
          cost_pure]
      rw [e.1, e.2]
      refine ⟨?_, h1⟩
      change OKI (l.eraseIdx i) S
      rw [List.eraseIdx_of_length_le (by omega)]; exact h

/-! ### Preprocessing -/

theorem buildI_spec (l : List ℤ) : OKI l (buildI l).val ∧
    (buildI l).cost ≤ 230000 * (l.length + 1) * (Nat.log 2 (l.length + 2) + 1) ^ 2 := by
  obtain ⟨k, hk⟩ := isK_exists l.length
  obtain ⟨c1, c2⟩ := climbS_spec hk l.length 0 (Nat.zero_le _) (by have := hk.le_n; omega)
  obtain ⟨b1, b2⟩ := boundS_spec k
  have hq4 := four_le_qOf k
  obtain ⟨h1, h2, h3, h4, h5⟩ := chunksS_spec (q := qOf k) (N := l.length) (by omega) l.length .nil l []
    (Nat.le_mul_of_pos_right _ (by omega)) Ordnode.valid_nil rfl le_rfl
  obtain ⟨C, hC⟩ : ∃ C, C = chunksS (qOf k) l.length .nil l := ⟨_, rfl⟩
  simp only [← hC] at h1 h2 h3 h4 h5
  obtain ⟨w1, w2⟩ := insertAllS_eq l .nil 1
  have w3 := foldl_insertC_cost l.length l .nil 1 Ordnode.valid_nil (by simp)
  have w4 := foldl_insertC_fst l .nil 1
  obtain ⟨w5, w6⟩ := buildFold_spec l .nil Ordnode.valid_nil
  dsimp only at w1 w2 w3 w4
  obtain ⟨s1, s2⟩ := lastS_spec' C.val .nil [] h1 Ordnode.valid_nil rfl
  have hm : C.val.length ≤ k + 1 := by
    by_contra hc
    have e1 := Nat.mul_le_mul_right (qOf k) (show k + 2 ≤ C.val.length by omega)
    have e2 := le_n_mul hk
    have e3 : (k + 2) * qOf k = (k + 1) * qOf k + qOf k := by ring
    omega
  have hval : (buildI l).val = ⟨l.length, k, C.val, (insertAllS l .nil).val, DynLIS.lis l⟩ := by
    simp only [buildI, val_bind, val_pure, val_lenL, c1, b1, ← hC, s1, h2, List.nil_append]
  have hcost : (buildI l).cost = 1 + ((l.length + 1) + ((climbS l.length l.length 0).cost + ((boundS k).cost + (C.cost +
      ((insertAllS l .nil).cost + ((C.val.length + 1) + 0)))))) := by
    simp only [buildI, cost_bind, cost_tick, cost_pure, val_lenL, cost_lenL, c1, b1, ← hC, s2]
  rw [hval, hcost]
  refine ⟨⟨rfl, h1, h2, ?_, ?_, ?_, rfl⟩, ?_⟩
  · refine good_init hk ?_ ?_ h3
    · rw [lens_sum h1, h2]
    · change (lensOf C.val).length ≤ 2 * k + 3
      rw [lensOf_length]; omega
  · change Ordnode.Valid (insertAllS l .nil).val
    rw [w1, w4]; exact w5
  · change tset (insertAllS l .nil).val = _
    rw [w1, w4, w6, tset_nil, Finset.union_empty]
  · have := build_num hk h4 hm
    rw [Nat.sub_zero] at c2
    omega

/-- **The state after any operations is right.** -/
theorem runI_ok (l : List ℤ) (ops : List Op) : OKI (applyAll l ops) (runI l ops) := by
  have key : ∀ (ops : List Op) (l : List ℤ) (S : IState), OKI l S →
      OKI (ops.foldl Op.apply l) (ops.foldl (fun S o => (stepI S o).val) S) := by
    intro ops
    induction ops with
    | nil => exact fun _ _ h => h
    | cons o ops ih => exact fun l S h => ih _ _ (stepI_spec h o).1
  exact key ops l _ (buildI_spec l).1

/-! ### Memory -/

theorem Blk.cells_le {L : List ℤ} {B : Blk} (h : BlkOK L B) {l : List ℤ} (hl : (L ++ B.vals).Sublist l) :
    B.cells ≤ 19 * (B.vals.length * (Nat.log 2 (l.length + 2) + 1)) + 2 * DynLIS.lis l + 10 := by
  have h0 : B.vals.length ≤ l.length := by
    have := hl.length_le; rw [List.length_append] at this; omega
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
    rw [cellsO_eq h.btv.sz, size_eq_card h.btv, h.bts]
    have := List.toFinset_card_le B.vals
    omega
  have h4 : cellsO B.after ≤ 2 * DynLIS.lis l + 1 := by
    rw [cellsO_eq h.av.sz, size_eq_card h.av, h.as, ← lis_eq_card_patience]
    have := DynLIS.lis_mono hl
    omega
  have h5 : 13 * B.vals.length * (Nat.log 2 B.vals.length + 1) ≤ 13 * (B.vals.length * (Nat.log 2 (l.length + 2) + 1)) := by
    rw [Nat.mul_assoc]
    have := Nat.log_mono_right (b := 2) (show B.vals.length ≤ l.length + 2 by omega)
    gcongr
  have h6 : B.vals.length ≤ B.vals.length * (Nat.log 2 (l.length + 2) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold Blk.cells
  rw [h.nd]
  change 1 + B.vals.length + (1 + (nodeOf B.vals).cells) + _ + _ + _ ≤ _
  change (nodeOf B.vals).cells ≤ _ at h1
  omega

theorem cells_blks (l : List ℤ) : ∀ (Bs : List Blk) (L : List ℤ), BlksOK L Bs → (L ++ valsOf Bs).Sublist l →
    (Bs.map Blk.cells).sum ≤ 19 * ((valsOf Bs).length * (Nat.log 2 (l.length + 2) + 1)) +
      Bs.length * (2 * DynLIS.lis l + 10)
  | [], _, _, _ => by simp
  | B :: Bs, L, h, hl => by
    rw [valsOf_cons, ← List.append_assoc] at hl
    have h1 := Blk.cells_le h.1 ((List.sublist_append_left _ _).trans hl)
    have h2 := cells_blks l Bs _ h.2 hl
    rw [List.map_cons, List.sum_cons, valsOf_cons, List.length_append, List.length_cons, Nat.add_mul, add_one_mul]
    omega

/-- **Space**, in every state. -/
theorem OKI.cells {l : List ℤ} {S : IState} (h : OKI l S) :
    S.cells ≤ 45 * (l.length + 1) * (Nat.log 2 (l.length + 2) + 1) + 4 * Nat.sqrt l.length * DynLIS.lis l := by
  have h1 := cells_blks l S.blks [] h.ok (by rw [List.nil_append, h.vals])
  rw [h.vals] at h1
  have h2 : cellsO S.wk ≤ 2 * l.length + 1 := by
    rw [cellsO_eq h.wv.sz, size_eq_card h.wv, h.ws]
    have := List.toFinset_card_le l
    omega
  have h3 := h.length
  have h4 := h.good.isK.le_sqrt
  have h5 := DynLIS.lis_le_length l
  have h6 := h.good.isK.le_n
  have hL := two_le_L l.length
  unfold IState.cells
  generalize Nat.log 2 (l.length + 2) + 1 = L at *
  generalize DynLIS.lis l = t at *
  generalize l.length = n at *
  have a1 : S.blks.length * (2 * t + 10) ≤ 4 * Nat.sqrt n * t + 26 * n + 30 := by
    calc _ ≤ (2 * S.k + 3) * (2 * t + 10) := Nat.mul_le_mul_right _ h3
      _ = 4 * S.k * t + 20 * S.k + 6 * t + 30 := by ring
      _ ≤ 4 * Nat.sqrt n * t + 20 * n + 6 * n + 30 := by gcongr
      _ = _ := by ring
  have a2 : 2 * (n + 1) ≤ (n + 1) * L := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hL
  have a3 : n * L ≤ (n + 1) * L := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [Nat.mul_assoc 45]
  omega

end SqrtIndel

open Steps SqrtAlg SqrtIndel

/-! ### The results -/

theorem buildI_cost (l : List ℤ) :
    (buildI l).cost ≤ 230000 * (l.length + 1) * (Nat.log 2 (l.length + 2) + 1) ^ 2 := (buildI_spec l).2

/-- **The report is exact.** -/
theorem reportI_exact (l : List ℤ) (ops : List Op) : (reportI (runI l ops)).val = lis (applyAll l ops) :=
  (runI_ok l ops).ans

theorem reportI_cost (S : IState) : (reportI S).cost = 1 := rfl

/-- **A prefix** of the current list. -/
theorem prefixI_spec (l : List ℤ) (ops : List Op) (r : ℕ) :
    (prefixI (runI l ops) r).val = lis ((applyAll l ops).take r) ∧
    (prefixI (runI l ops) r).cost ≤ 6200 * balLen (applyAll l ops).length * (Nat.log 2 ((applyAll l ops).length + 2) + 1) := by
  have h := runI_ok l ops
  obtain ⟨h1, h2⟩ := prefixB_spec (b := 2 * qOf (runI l ops).k + 2) (N := (applyAll l ops).length + 1) _ r .nil [] h.ok
    Ordnode.valid_nil rfl (fun x hx => (h.good.le x hx).trans (Nat.le_succ _))
    (by rw [List.nil_append, h.vals]; exact Nat.le_succ _)
  have h3 := prefix_num h.good.isK h.length
  refine ⟨?_, ?_⟩
  · rw [List.nil_append, h.vals] at h1; exact h1
  · have e : (prefixI (runI l ops) r).cost = 1 + (prefixB r .nil (runI l ops).blks).cost := rfl
    rw [e]; omega

/-- **One operation, worst case**, in the current length. -/
theorem stepI_cost (l : List ℤ) (ops : List Op) (o : Op) :
    (stepI (runI l ops) o).cost ≤
      9300000 * balLen (applyAll l ops).length * (Nat.log 2 ((applyAll l ops).length + 2) + 1) ^ 2 :=
  (stepI_spec (runI_ok l ops) o).2

/-- One operation in the usual form: `9300000 (√n + 1) L^(5/2)`. -/
theorem stepI_real (l : List ℤ) (ops : List Op) (o : Op) :
    ((stepI (runI l ops) o).cost : ℝ) ≤ 9300000 * (√(applyAll l ops).length + 1) *
      (Nat.log 2 ((applyAll l ops).length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ) := by
  have h : ((stepI (runI l ops) o).cost : ℝ) ≤ _ := Nat.cast_le.2 (stepI_cost l ops o)
  have h1 := balLen_pow (applyAll l ops).length
  push_cast at h
  linarith

/-- **Space.** -/
theorem runI_cells (l : List ℤ) (ops : List Op) :
    (runI l ops).cells ≤ 45 * ((applyAll l ops).length + 1) * (Nat.log 2 ((applyAll l ops).length + 2) + 1) +
      4 * Nat.sqrt (applyAll l ops).length * lis (applyAll l ops) :=
  (runI_ok l ops).cells

end RangeLIS
