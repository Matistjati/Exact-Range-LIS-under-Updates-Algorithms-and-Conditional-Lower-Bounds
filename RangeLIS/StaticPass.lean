import RangeLIS.StaticViews

/-!
# The ant, row pass

Blueprint: `BLUEPRINT_1.md` §P5–§P7. Proof package **B**. `antM` is the function both passes
realise: `min(Lo(i,k) + Hc(k), Hi(i,k) + Lr(i))`.
-/

namespace RangeLIS

/-- Consistency of a tagged row view and a tagged col view: the same points, tag by tag. -/
def TCons (X Y : TView) : Prop := ∀ r c b, (r, b, some c) ∈ X ↔ (c, b, some r) ∈ Y

/-- lo points with `row ≥ i`, `col < k`. -/
def mLo (X : TView) (i k : ℕ) : ℕ :=
  (X.filter (fun e => !e.2.1 && decide (i ≤ e.1) && oLt e.2.2 k)).length

/-- hi points with `row ≥ i`, `col < k`. -/
def mHi (X : TView) (i k : ℕ) : ℕ :=
  (X.filter (fun e => e.2.1 && decide (i ≤ e.1) && oLt e.2.2 k)).length

/-- lo rows `≥ i` (matched or not). -/
def mLr (X : TView) (i : ℕ) : ℕ := (X.filter (fun e => !e.2.1 && decide (i ≤ e.1))).length

/-- hi columns `< k` (matched or not). -/
def mHc (Y : TView) (k : ℕ) : ℕ := (Y.filter (fun e => e.2.1 && decide (e.1 < k))).length

/-- The combined matrix. -/
def antM (X Y : TView) (i k : ℕ) : ℕ := min (mLo X i k + mHc Y k) (mHi X i k + mLr X i)

/-! ### Generic helpers (reusable; prefix `rp`) -/

/-- Labels strictly increasing ⇒ an entry is determined by its label. -/
theorem rp_uniq {β : Type} {L : List (ℕ × β)} (hL : (L.map Prod.fst).Pairwise (· < ·))
    {a b : ℕ × β} (ha : a ∈ L) (hb : b ∈ L) (hab : a.1 = b.1) : a = b := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hL
    obtain ⟨h1, h2⟩ := hL
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd hab (Nat.ne_of_lt (h1 _ ⟨b, hb', rfl⟩))
    · exact absurd hab.symm (Nat.ne_of_lt (h1 _ ⟨a, ha', rfl⟩))
    · exact ih h2 ha' hb'

theorem rp_nodup {β : Type} {L : List (ℕ × β)} (hL : (L.map Prod.fst).Pairwise (· < ·)) :
    L.Nodup :=
  (List.pairwise_map.1 hL).imp (fun h e => by subst e; exact Nat.lt_irrefl _ h)

theorem rp_len_split {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter p).length = (L.filter (fun e => p e && q e)).length +
      (L.filter (fun e => p e && !q e)).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem rp_len_congr {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ e ∈ L, p e = q e) : (L.filter p).length = (L.filter q).length := by
  rw [List.filter_congr h]

theorem rp_len_le {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ e ∈ L, p e = true → q e = true) : (L.filter p).length ≤ (L.filter q).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left h

/-- Points of a tagged row view with tag `b`, as `(row, col)`. -/
def rpPX (b : Bool) (X : TView) : List (ℕ × ℕ) :=
  X.filterMap (fun e => if e.2.1 = b then e.2.2.map (fun c => (e.1, c)) else none)

/-- Points of a tagged col view with tag `b`, as `(row, col)`. -/
def rpPY (b : Bool) (Y : TView) : List (ℕ × ℕ) :=
  Y.filterMap (fun e => if e.2.1 = b then e.2.2.map (fun ρ => (ρ, e.1)) else none)

theorem rp_mem_PX {b : Bool} {X : TView} {p : ℕ × ℕ} : p ∈ rpPX b X ↔ (p.1, b, some p.2) ∈ X := by
  obtain ⟨p1, p2⟩ := p
  simp only [rpPX, List.mem_filterMap]
  constructor
  · rintro ⟨⟨r, b', o⟩, h, h2⟩
    by_cases hb : b' = b
    · subst hb; cases o <;> simp_all
    · simp [hb] at h2
  · intro h; exact ⟨_, h, by simp⟩

theorem rp_mem_PY {b : Bool} {Y : TView} {p : ℕ × ℕ} : p ∈ rpPY b Y ↔ (p.2, b, some p.1) ∈ Y := by
  obtain ⟨p1, p2⟩ := p
  simp only [rpPY, List.mem_filterMap]
  constructor
  · rintro ⟨⟨r, b', o⟩, h, h2⟩
    by_cases hb : b' = b
    · subst hb; cases o <;> simp_all
    · simp [hb] at h2
  · intro h; exact ⟨_, h, by simp⟩

theorem rp_nodup_PX (b : Bool) {X : TView} (hX : (X.map Prod.fst).Pairwise (· < ·)) :
    (rpPX b X).Nodup := by
  have : (rpPX b X).Pairwise (fun p q => p.1 < q.1) := by
    unfold rpPX
    rw [List.pairwise_filterMap]
    refine (List.pairwise_map.1 hX).imp ?_
    rintro ⟨r, b1, o1⟩ ⟨r', b2, o2⟩ h p hp p' hp'
    by_cases h1 : b1 = b <;> by_cases h2 : b2 = b <;> cases o1 <;> cases o2 <;> simp_all
    all_goals (subst hp; subst hp'; exact h)
  exact this.imp (fun h e => by subst e; exact Nat.lt_irrefl _ h)

theorem rp_nodup_PY (b : Bool) {Y : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·)) :
    (rpPY b Y).Nodup := by
  have : (rpPY b Y).Pairwise (fun p q => p.2 < q.2) := by
    unfold rpPY
    rw [List.pairwise_filterMap]
    refine (List.pairwise_map.1 hY).imp ?_
    rintro ⟨r, b1, o1⟩ ⟨r', b2, o2⟩ h p hp p' hp'
    by_cases h1 : b1 = b <;> by_cases h2 : b2 = b <;> cases o1 <;> cases o2 <;> simp_all
    all_goals (subst hp; subst hp'; exact h)
  exact this.imp (fun h e => by subst e; exact Nat.lt_irrefl _ h)

theorem rp_cnt_PX (b : Bool) (X : TView) (i k : ℕ) :
    (X.filter (fun e => (e.2.1 == b) && decide (i ≤ e.1) && oLt e.2.2 k)).length =
      ((rpPX b X).filter (fun p => decide (i ≤ p.1) && decide (p.2 < k))).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, rpPX,
    List.countP_filterMap]
  apply List.countP_congr
  rintro ⟨r, b', o⟩ _
  by_cases hb : b' = b <;> cases o <;> simp [hb, oLt]

theorem rp_cnt_PY (b : Bool) (Y : TView) (i k : ℕ) :
    (Y.filter (fun e => (e.2.1 == b) && decide (e.1 < k) && oGe e.2.2 i)).length =
      ((rpPY b Y).filter (fun p => decide (i ≤ p.1) && decide (p.2 < k))).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, rpPY,
    List.countP_filterMap]
  apply List.countP_congr
  rintro ⟨c, b', o⟩ _
  by_cases hb : b' = b <;> cases o <;> simp [hb, oGe, and_comm]

/-- Through `TCons`: points of tag `b` counted by rows equal those counted by columns. -/
theorem rp_tcons_cnt {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) (b : Bool) (i k : ℕ) :
    (X.filter (fun e => (e.2.1 == b) && decide (i ≤ e.1) && oLt e.2.2 k)).length =
      (Y.filter (fun e => (e.2.1 == b) && decide (e.1 < k) && oGe e.2.2 i)).length := by
  rw [rp_cnt_PX, rp_cnt_PY]
  have hp : (rpPX b X).Perm (rpPY b Y) := by
    rw [List.perm_ext_iff_of_nodup (rp_nodup_PX b hX) (rp_nodup_PY b hY)]
    intro p; rw [rp_mem_PX, rp_mem_PY]; exact hc p.1 p.2 b
  exact (hp.filter _).length_eq

/-- P5 (`row_cell`). The 2×2 arithmetic of one row: `Fl`, `Fh` are the two candidates at the
row below, `a = [c < k]`. First: a lo row. Second: a hi row. -/
theorem row_cell (Fl Fh a : ℕ) (ha : a ≤ 1) :
    min (Fl + a) (Fh + 1) = min Fl Fh + (if a = 1 ∨ Fh < Fl then 1 else 0) ∧
    min Fl (Fh + a) = min Fl Fh + (if a = 1 ∧ Fh < Fl then 1 else 0) := by
  constructor <;> split_ifs <;> omega

/-- P6a (`delta_col_form`). `δ(i,k) = Lo + Hc − Hi − Lr` counted by columns:
`Lo + Hc = #{active columns < k} + Hi`. -/
theorem delta_col_form {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) (i k : ℕ) :
    mLo X i k + mHc Y k =
      (Y.filter (fun e => decide (e.1 < k) && colAct i e)).length + mHi X i k := by
  have hlo := rp_tcons_cnt hX hY hc false i k
  have hhi := rp_tcons_cnt hX hY hc true i k
  have e1 : mLo X i k =
      (X.filter (fun e => (e.2.1 == false) && decide (i ≤ e.1) && oLt e.2.2 k)).length := by
    unfold mLo; apply rp_len_congr; intro e _; cases e.2.1 <;> simp
  have e2 : mHi X i k =
      (X.filter (fun e => (e.2.1 == true) && decide (i ≤ e.1) && oLt e.2.2 k)).length := by
    unfold mHi; apply rp_len_congr; intro e _; cases e.2.1 <;> simp
  have s1 := rp_len_split Y (fun e => decide (e.1 < k) && colAct i e) (fun e => e.2.1)
  have s2 := rp_len_split (Y.filter (fun e => e.2.1 && decide (e.1 < k))) (fun _ => true)
    (fun e => oGe e.2.2 i)
  have e3 : mHc Y k = (Y.filter (fun e => e.2.1 && decide (e.1 < k))).length := rfl
  have c1 : (Y.filter (fun e => (decide (e.1 < k) && colAct i e) && e.2.1)).length =
      ((Y.filter (fun e => e.2.1 && decide (e.1 < k))).filter
        (fun e => true && !oGe e.2.2 i)).length := by
    rw [List.filter_filter]; apply rp_len_congr
    rintro ⟨c, b, o⟩ _
    cases b <;> cases o with
    | none => simp [colAct, oGe]
    | some v => by_cases h1 : c < k <;> by_cases h2 : i ≤ v <;> simp [colAct, oGe, h1, h2] <;> omega
  have c2 : (Y.filter (fun e => (decide (e.1 < k) && colAct i e) && !e.2.1)).length =
      (Y.filter (fun e => (e.2.1 == false) && decide (e.1 < k) && oGe e.2.2 i)).length := by
    apply rp_len_congr
    rintro ⟨c, b, o⟩ _; cases b <;> cases o <;> simp [colAct, oGe, Bool.and_comm]
  have c3 : ((Y.filter (fun e => e.2.1 && decide (e.1 < k))).filter
        (fun e => true && oGe e.2.2 i)).length =
      (Y.filter (fun e => (e.2.1 == true) && decide (e.1 < k) && oGe e.2.2 i)).length := by
    rw [List.filter_filter]; apply rp_len_congr
    rintro ⟨c, b, o⟩ _; cases b <;> simp [Bool.and_comm]
  have e4 : (Y.filter (fun e => e.2.1 && decide (e.1 < k))).filter (fun _ => true) =
      Y.filter (fun e => e.2.1 && decide (e.1 < k)) := List.filter_true _
  rw [e4] at s2
  omega

/-- P7a (`adv_spec`). `adv` skips a prefix with at most `need` active entries; if it stops in
front of an entry, exactly `need` active ones were passed and that entry is active. -/
theorem adv_spec (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
    ∃ sk, ys = sk ++ (adv act t ys need).1 ∧ (sk.filter (act t)).length ≤ need ∧
      ((adv act t ys need).1 = [] ∨
        ((sk.filter (act t)).length = need ∧
          ∃ e rest, (adv act t ys need).1 = e :: rest ∧ act t e = true)) := by
  induction ys generalizing need with
  | nil => exact ⟨[], by simp [adv]⟩
  | cons e ys ih =>
    by_cases ha : act t e = true
    · cases need with
      | zero => exact ⟨[], by simp [adv, ha]⟩
      | succ n =>
        obtain ⟨sk, h1, h2, h3⟩ := ih n
        refine ⟨e :: sk, ?_, ?_, ?_⟩
        · simp only [adv, ha, ite_true]; rw [List.cons_append, ← h1]
        · simp only [List.filter_cons, ha, ite_true, List.length_cons]; omega
        · simp only [adv, ha, ite_true, List.filter_cons, List.length_cons]
          rcases h3 with h3 | ⟨h3, h4⟩
          · exact Or.inl h3
          · exact Or.inr ⟨by omega, h4⟩
    · obtain ⟨sk, h1, h2, h3⟩ := ih need
      have ha' : act t e = false := by simpa using ha
      refine ⟨e :: sk, ?_, ?_, ?_⟩
      · simp only [adv, ha', Bool.false_eq_true, ite_false]; rw [List.cons_append, ← h1]
      · simp only [List.filter_cons, ha', Bool.false_eq_true, ite_false]; exact h2
      · simp only [adv, ha', Bool.false_eq_true, ite_false, List.filter_cons]; exact h3

/-! ### The row pass: counting by rows -/

/-- Entries of `X` with label `≥ i` satisfying `P`. -/
def rpCnt (X : TView) (i : ℕ) (P : ℕ × Bool × Option ℕ → Bool) : ℕ :=
  (X.filter (fun e => decide (i ≤ e.1) && P e)).length

theorem rp_mLo_nf (X : TView) (i k : ℕ) : mLo X i k = rpCnt X i (fun e => !e.2.1 && oLt e.2.2 k) := by
  unfold mLo rpCnt; apply rp_len_congr; rintro ⟨r, b, o⟩ _
  cases b <;> cases decide (i ≤ r) <;> simp

theorem rp_mHi_nf (X : TView) (i k : ℕ) : mHi X i k = rpCnt X i (fun e => e.2.1 && oLt e.2.2 k) := by
  unfold mHi rpCnt; apply rp_len_congr; rintro ⟨r, b, o⟩ _
  cases b <;> cases decide (i ≤ r) <;> simp

theorem rp_mLr_nf (X : TView) (i : ℕ) : mLr X i = rpCnt X i (fun e => !e.2.1) := by
  unfold mLr rpCnt; apply rp_len_congr; rintro ⟨r, b, o⟩ _
  cases b <;> cases decide (i ≤ r) <;> rfl

/-- Gap fact: thresholds that no label separates give the same counts. -/
theorem rp_cnt_gap {X : TView} {i i' : ℕ} (hG : ∀ x ∈ X, (i ≤ x.1 ↔ i' ≤ x.1))
    (P : ℕ × Bool × Option ℕ → Bool) : rpCnt X i P = rpCnt X i' P := by
  unfold rpCnt; apply rp_len_congr; intro e he; rw [decide_eq_decide.mpr (hG e he)]

/-- Row fact: lowering the threshold past a label adds that row. -/
theorem rp_cnt_step {X : TView} (hX : (X.map Prod.fst).Pairwise (· < ·)) {e₀ : ℕ × Bool × Option ℕ}
    (he : e₀ ∈ X) (P : ℕ × Bool × Option ℕ → Bool) :
    rpCnt X e₀.1 P = rpCnt X (e₀.1 + 1) P + if P e₀ then 1 else 0 := by
  induction X with
  | nil => simp at he
  | cons x X ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hX
    obtain ⟨h1, h2⟩ := hX
    rcases List.mem_cons.1 he with rfl | he'
    · have : ∀ y ∈ X, (decide (e₀.1 ≤ y.1) && P y) = (decide (e₀.1 + 1 ≤ y.1) && P y) := by
        intro y hy
        have := h1 _ ⟨y, hy, rfl⟩
        simp [show e₀.1 ≤ y.1 by omega, show e₀.1 + 1 ≤ y.1 by omega]
      unfold rpCnt; simp only [List.filter_cons]
      rw [List.filter_congr this]; cases P e₀ <;> simp [show ¬ e₀.1 + 1 ≤ e₀.1 by omega]
    · have hlt := h1 _ ⟨e₀, he', rfl⟩
      have := ih h2 he'
      unfold rpCnt at this ⊢; simp only [List.filter_cons]
      simp only [show ¬ e₀.1 ≤ x.1 by omega, show ¬ e₀.1 + 1 ≤ x.1 by omega, decide_false,
        Bool.false_and, Bool.false_eq_true, ite_false]
      exact this

theorem rp_antM_gap {X Y : TView} {i i' : ℕ} (hG : ∀ x ∈ X, (i ≤ x.1 ↔ i' ≤ x.1)) (k : ℕ) :
    antM X Y i k = antM X Y i' k := by
  unfold antM; rw [rp_mLo_nf, rp_mLo_nf, rp_mHi_nf, rp_mHi_nf, rp_mLr_nf, rp_mLr_nf,
    rp_cnt_gap hG, rp_cnt_gap hG (fun e => e.2.1 && oLt e.2.2 k), rp_cnt_gap hG (fun e => !e.2.1)]

/-- A column's activity depends on the threshold only through the row labels. -/
theorem rp_colAct_gap {X Y : TView} (hc : TCons X Y) {i i' : ℕ}
    (hG : ∀ x ∈ X, (i ≤ x.1 ↔ i' ≤ x.1)) {e : ℕ × Bool × Option ℕ} (he : e ∈ Y) :
    colAct i e = colAct i' e := by
  obtain ⟨c, b, o⟩ := e
  cases o with
  | none => rfl
  | some p =>
    have hp := hG _ ((hc p c b).2 he)
    simp only at hp
    cases b <;> simp only [colAct, Bool.false_eq_true, ite_false, ite_true] <;>
      exact decide_eq_decide.mpr (by omega)

/-- Active entries of a list of columns at threshold `t`. -/
def actN (t : ℕ) (L : TView) : ℕ := (L.filter (colAct t)).length

/-- The invariant `I(t)` of the row pass (`Y = ps ++ ys`, `ps` passed). -/
def RInv (X Y : TView) (t : ℕ) (ps ys : TView) : Prop :=
  ps ++ ys = Y ∧ actN t ps ≤ mLr X t ∧
    (ys = [] ∨ (actN t ps = mLr X t ∧ ∃ e rest, ys = e :: rest ∧ colAct t e = true))

theorem rp_inv_gap {X Y : TView} (hc : TCons X Y) {i i' : ℕ}
    (hG : ∀ x ∈ X, (i ≤ x.1 ↔ i' ≤ x.1)) {ps ys : TView} (h : RInv X Y i' ps ys) :
    RInv X Y i ps ys := by
  obtain ⟨hps, h1, h2⟩ := h
  have hA : actN i ps = actN i' ps := by
    unfold actN; apply rp_len_congr; intro e he
    exact rp_colAct_gap hc hG (hps ▸ List.mem_append_left _ he)
  have hL : mLr X i = mLr X i' := by rw [rp_mLr_nf, rp_mLr_nf, rp_cnt_gap hG]
  refine ⟨hps, by omega, ?_⟩
  rcases h2 with h2 | ⟨h3, e, rest, h4, h5⟩
  · exact Or.inl h2
  · refine Or.inr ⟨by omega, e, rest, h4, ?_⟩
    rw [rp_colAct_gap hc hG (e := e) (hps ▸ List.mem_append_right _ (h4 ▸ List.mem_cons_self))]
    exact h5

theorem rp_sep {Y ps ys : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hps : ps ++ ys = Y) :
    (∀ p ∈ ps, ∀ q ∈ ys, p.1 < q.1) ∧ (ys.map Prod.fst).Pairwise (· < ·) := by
  subst hps
  rw [List.map_append, List.pairwise_append] at hY
  exact ⟨fun p hp q hq => hY.2.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq), hY.2.1⟩

/-- κ-lemma: under `I(t)`, `δ(t,k) ≥ 1` iff the column under the pointer is `< k`. -/
theorem rp_kappa {X Y : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·)) {t : ℕ} {ps ys : TView}
    (hI : RInv X Y t ps ys) (k : ℕ) :
    mLr X t + 1 ≤ (Y.filter (fun e => decide (e.1 < k) && colAct t e)).length ↔
      oLt (headL ys) k = true := by
  obtain ⟨hps, h1, h2⟩ := hI
  obtain ⟨hsep, hys⟩ := rp_sep hY hps
  subst hps
  rw [List.filter_append, List.length_append]
  have hle := rp_len_le ps (fun e => decide (e.1 < k) && colAct t e) (colAct t)
    (fun e _ h => by simp only [Bool.and_eq_true] at h; exact h.2)
  unfold actN at h1 h2
  rcases h2 with rfl | ⟨heq, e, rest, rfl, hact⟩
  · simp only [List.filter_nil, List.length_nil, headL, List.head?_nil, Option.map_none, oLt]
    simp only [Bool.false_eq_true, iff_false]; omega
  · simp only [headL, List.head?_cons, Option.map_some, oLt, decide_eq_true_eq]
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hys
    by_cases hk : e.1 < k
    · have hp : (ps.filter (fun e => decide (e.1 < k) && colAct t e)).length =
          (ps.filter (colAct t)).length := by
        apply rp_len_congr; intro p hp
        have := hsep p hp e List.mem_cons_self
        simp [show p.1 < k by omega]
      simp only [List.filter_cons, hk, decide_true, hact, Bool.and_self, ite_true,
        List.length_cons]
      simp only [iff_true]; omega
    · have h0 : (e :: rest).filter (fun e => decide (e.1 < k) && colAct t e) = [] := by
        rw [List.filter_eq_nil_iff]; intro q hq
        rcases List.mem_cons.1 hq with rfl | hq'
        · simp [hk]
        · have := hys.1 _ ⟨q, hq', rfl⟩; simp; omega
      rw [h0]; simp only [hk, iff_false, List.length_nil]; omega

/-- Between thresholds `r+1` and `r` only columns with partner `some r` change activity. -/
theorem rp_act_shift (L : TView) (r : ℕ) :
    actN r L + (L.filter (fun e => (e.2.1 == true) && e.2.2 == some r)).length =
      actN (r + 1) L + (L.filter (fun e => (e.2.1 == false) && e.2.2 == some r)).length := by
  induction L with
  | nil => simp [actN]
  | cons x L ih =>
    obtain ⟨c, b, o⟩ := x
    unfold actN at ih ⊢
    simp only [beq_true, beq_false] at ih ⊢
    simp only [List.filter_cons]
    cases b <;> cases o with
    | none => simp [colAct]; omega
    | some p =>
      rcases Nat.lt_trichotomy p r with h | rfl | h
      · simp [colAct, show p ≠ r by omega, show ¬ r ≤ p by omega, show p < r + 1 by omega,
          show ¬ r + 1 ≤ p by omega, h]; omega
      · simp [colAct, show ¬ p + 1 ≤ p by omega]; omega
      · simp [colAct, show p ≠ r by omega, show r ≤ p by omega, show ¬ p < r + 1 by omega,
          show r + 1 ≤ p by omega, show ¬ p < r by omega]; omega

theorem rp_mem_ps_iff {Y ps ys : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·))
    (hps : ps ++ ys = Y) {x : ℕ × Bool × Option ℕ} (hx : x ∈ Y) :
    x ∈ ps ↔ passedLt (some x.1) ys = true := by
  obtain ⟨hsep, hys⟩ := rp_sep hY hps
  constructor
  · intro h
    cases ys with
    | nil => rfl
    | cons q rest => simpa [passedLt] using hsep x h q List.mem_cons_self
  · intro h
    by_contra hn
    have hy : x ∈ ys := by
      rw [← hps, List.mem_append] at hx; exact hx.resolve_left hn
    cases ys with
    | nil => simp at hy
    | cons q rest =>
      simp only [passedLt, decide_eq_true_eq] at h
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact Nat.lt_irrefl _ h
      · simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hys
        have := hys.1 _ ⟨x, hy', rfl⟩; omega

/-- The passed columns with partner `some r`: only the row's own column, if passed. -/
theorem rp_partner_cnt {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {r : ℕ} {hi : Bool}
    {c : Option ℕ} (he : (r, hi, c) ∈ X) {ps ys : TView} (hps : ps ++ ys = Y) (b : Bool) :
    (ps.filter (fun e => (e.2.1 == b) && e.2.2 == some r)).length =
      if (b == hi && passedLt c ys) = true then 1 else 0 := by
  -- every such column is the row's column
  have key : ∀ x ∈ ps, ((x.2.1 == b) && x.2.2 == some r) = true → b = hi ∧ c = some x.1 := by
    rintro ⟨x1, xb, xo⟩ hx h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hX' := (hc r x1 xb).2 (hps ▸ List.mem_append_left _ hx)
    have := rp_uniq hX hX' he rfl
    simp only [Prod.mk.injEq, true_and] at this
    exact ⟨this.1, this.2.symm⟩
  by_cases hcase : b = hi ∧ c.isSome
  · obtain ⟨rfl, hs⟩ := hcase
    obtain ⟨c₀, rfl⟩ := Option.isSome_iff_exists.1 hs
    have hmY : (c₀, b, some r) ∈ Y := (hc r c₀ b).1 he
    have hcongr : ps.filter (fun e => (e.2.1 == b) && e.2.2 == some r) =
        ps.filter (· == (c₀, b, some r)) := by
      apply List.filter_congr
      intro x hx
      by_cases h : ((x.2.1 == b) && x.2.2 == some r) = true
      · obtain ⟨-, hx1⟩ := key x hx h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨x1, xb, xo⟩ := x
        simp only [Option.some.injEq] at hx1 h
        obtain ⟨rfl, rfl⟩ := h; subst hx1; simp
      · rw [Bool.not_eq_true] at h; rw [h]; symm
        rw [beq_eq_false_iff_ne]; rintro rfl; simp at h
    have hnd : ps.Nodup := (rp_nodup hY).sublist (hps ▸ List.sublist_append_left ps ys)
    rw [hcongr, ← List.countP_eq_length_filter, ← List.count_eq_countP]
    have hiff := rp_mem_ps_iff hY hps hmY
    simp only [beq_self_eq_true, Bool.true_and]
    by_cases hm : (c₀, b, some r) ∈ ps
    · rw [List.count_eq_one_of_mem hnd hm, if_pos (hiff.1 hm)]
    · rw [List.count_eq_zero_of_not_mem hm, if_neg (fun h => hm (hiff.2 h))]
  · have h0 : ps.filter (fun e => (e.2.1 == b) && e.2.2 == some r) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx h
      obtain ⟨h1, h2⟩ := key x hx h
      exact hcase ⟨h1, by simp [h2]⟩
    rw [h0, List.length_nil]; symm
    rw [if_neg]; intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases c with
    | none => simp [passedLt] at h2
    | some c₀ => exact hcase ⟨h1, rfl⟩

/-- Step (a): the output partner of a row, case by case. -/
theorem rp_out (hi : Bool) (c : Option ℕ) (ys : TView) (k : ℕ) :
    oLt (if (passedLt c ys == hi) = true then headL ys else c) k =
      if hi then (oLt c k && oLt (headL ys) k) else (oLt c k || oLt (headL ys) k) := by
  rcases ys with _ | ⟨⟨e1, eb, eo⟩, ys⟩ <;> rcases c with _ | c0 <;> cases hi <;>
    simp [passedLt, headL, oLt]
  all_goals (split_ifs <;> by_cases h2 : c0 < k <;> by_cases h3 : e1 < k <;>
    simp [h2, h3] <;> omega)

/-- Step (b), arithmetic: the 2×2 case analysis of `row_cell`. -/
theorem rp_arith_b (Lo Lo' Hi Hi' Lr Lr' Hc A : ℕ) (hi a κ : Bool)
    (hLo : Lo = Lo' + if (!hi && a) = true then 1 else 0)
    (hHi : Hi = Hi' + if (hi && a) = true then 1 else 0)
    (hLr : Lr = Lr' + if (!hi) = true then 1 else 0) (hδ : Lo' + Hc = A + Hi')
    (hκ : Lr' + 1 ≤ A ↔ κ = true) :
    min (Lo + Hc) (Hi + Lr) = min (Lo' + Hc) (Hi' + Lr') +
      if (if hi then a && κ else a || κ) = true then 1 else 0 := by
  have hc := row_cell (Lo' + Hc) (Hi' + Lr') (if a = true then 1 else 0) (by split_ifs <;> omega)
  cases hi <;> cases a <;> cases κ <;> simp at hLo hHi hLr hκ hc ⊢ <;> omega

/-- Step (c), arithmetic. -/
theorem rp_arith_c (aR aR1 cT cF Lr Lr1 s need : ℕ) (hi passed : Bool)
    (hsh : aR + cT = aR1 + cF) (hcT : cT = if (true == hi && passed) = true then 1 else 0)
    (hcF : cF = if (false == hi && passed) = true then 1 else 0)
    (hLr : Lr = Lr1 + if (!hi) = true then 1 else 0)
    (hneed : need = if (passed == hi) = true then 1 else 0) (hs : s ≤ need) (h1 : aR1 ≤ Lr1) :
    aR + s ≤ Lr ∧ (aR1 = Lr1 → s = need → aR + s = Lr) := by
  cases hi <;> cases passed <;> simp at hcT hcF hLr hneed <;> omega

/-- One row of the pass: `antM` grows by the output point, and `I(r)` holds after `adv`. -/
theorem rp_step {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {r : ℕ} {hi : Bool}
    {c : Option ℕ} (he : (r, hi, c) ∈ X) {ps ys : TView} (hI : RInv X Y (r + 1) ps ys) :
    (∀ k, antM X Y r k = antM X Y (r + 1) k +
      if oLt (if (passedLt c ys == hi) = true then headL ys else c) k = true then 1 else 0) ∧
    ∃ ps', RInv X Y r ps'
      (adv colAct r ys (if (passedLt c ys == hi) = true then 1 else 0)).1 := by
  have hLr : mLr X r = mLr X (r + 1) + if (!hi) = true then 1 else 0 := by
    rw [rp_mLr_nf, rp_mLr_nf]; exact rp_cnt_step hX he _
  refine ⟨fun k => ?_, ?_⟩
  · have hLo : mLo X r k = mLo X (r + 1) k + if (!hi && oLt c k) = true then 1 else 0 := by
      rw [rp_mLo_nf, rp_mLo_nf]; exact rp_cnt_step hX he _
    have hHi : mHi X r k = mHi X (r + 1) k + if (hi && oLt c k) = true then 1 else 0 := by
      rw [rp_mHi_nf, rp_mHi_nf]; exact rp_cnt_step hX he _
    rw [rp_out]
    exact rp_arith_b _ _ _ _ _ _ _ _ hi (oLt c k) (oLt (headL ys) k) hLo hHi hLr
      (delta_col_form hX hY hc (r + 1) k) (rp_kappa hY hI k)
  · obtain ⟨hps, h1, h2⟩ := hI
    obtain ⟨sk, hsk, hs1, hs2⟩ := adv_spec colAct r ys
      (if (passedLt c ys == hi) = true then 1 else 0)
    refine ⟨ps ++ sk, ?_, ?_⟩
    · rw [List.append_assoc, ← hsk, hps]
    have hsh := rp_act_shift ps r
    rw [rp_partner_cnt hX hY hc he hps true, rp_partner_cnt hX hY hc he hps false] at hsh
    have ar := rp_arith_c _ _ _ _ _ _ (sk.filter (colAct r)).length _ hi (passedLt c ys) hsh
      rfl rfl hLr rfl hs1 h1
    have hA : actN r (ps ++ sk) = actN r ps + (sk.filter (colAct r)).length := by
      unfold actN; rw [List.filter_append, List.length_append]
    rw [hA]
    refine ⟨ar.1, ?_⟩
    rcases hs2 with hs2 | ⟨hs2, e, rest, h4, h5⟩
    · exact Or.inl hs2
    · refine Or.inr ⟨?_, e, rest, h4, h5⟩
      rcases h2 with h2 | ⟨h3, -⟩
      · subst h2; simp [adv] at h4
      · exact ar.2 h3 hs2

theorem rp_rowGo_fst : ∀ (xs ys : TView), (rowGo xs ys).1.map Prod.fst = xs.map Prod.fst
  | [], _ => rfl
  | (r, hi, c) :: xs, ys => by
    simp only [rowGo, List.map_cons, List.cons.injEq, true_and]
    exact rp_rowGo_fst xs _

theorem rp_rsum_zero {L : View} {i : ℕ} (h : ∀ x ∈ L, x.1 < i) (k : ℕ) : rsum L i k = 0 := by
  unfold rsum; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; have := h x hx; simp; omega

theorem rp_rsum_cons (r : ℕ) (o : Option ℕ) (L : View) (i k : ℕ) :
    rsum ((r, o) :: L) i k = rsum L i k + if (i ≤ r ∧ oLt o k = true) then 1 else 0 := by
  unfold rsum; simp only [List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp

/-- Assembly of the row pass (induction on the rows still to process, by decreasing label):
`xs` are exactly the rows below `t`, and `I(t)` holds. -/
theorem rp_rowGo_spec {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) :
    ∀ (xs : TView) (t : ℕ) (ps ys : TView),
      (xs.map Prod.fst).Pairwise (fun a b => b < a) → (∀ e ∈ xs, e ∈ X) →
      (∀ e ∈ xs, e.1 < t) → (∀ e ∈ X, e.1 < t → e ∈ xs) → RInv X Y t ps ys →
      ∀ i k, i ≤ t → rsum (rowGo xs ys).1 i k + antM X Y t k = antM X Y i k := by
  intro xs
  induction xs with
  | nil =>
    intro t ps ys _ _ _ hlow _ i k hit
    have hG : ∀ x ∈ X, (i ≤ x.1 ↔ t ≤ x.1) := by
      intro x hx
      by_cases h : x.1 < t
      · exact absurd (hlow x hx h) (by simp)
      · omega
    simp only [rowGo, rsum, List.filter_nil, List.length_nil, Nat.zero_add]
    exact (rp_antM_gap hG k).symm
  | cons e xs ih =>
    obtain ⟨r, hi, c⟩ := e
    intro t ps ys hpw hsub hlt hlow hI i k hit
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hpw
    have he : (r, hi, c) ∈ X := hsub _ List.mem_cons_self
    have hrt : r < t := hlt _ List.mem_cons_self
    have hxs : ∀ x ∈ xs, x.1 < r := fun x hx => hpw.1 _ ⟨x, hx, rfl⟩
    -- rows below `t` have labels `≤ r`
    have hbelow : ∀ x ∈ X, x.1 < t → x.1 ≤ r := by
      intro x hx h
      rcases List.mem_cons.1 (hlow x hx h) with rfl | h'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hxs x h')
    have hG : ∀ j, r < j → j ≤ t → ∀ x ∈ X, (j ≤ x.1 ↔ t ≤ x.1) := by
      intro j hj hjt x hx
      by_cases h : x.1 < t
      · have := hbelow x hx h; omega
      · omega
    have hI1 : RInv X Y (r + 1) ps ys := rp_inv_gap hc (hG (r + 1) (by omega) hrt) hI
    obtain ⟨hstep, ps', hI2⟩ := rp_step hX hY hc he hI1
    have ih' := ih r ps' _ hpw.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hxs
      (by
        intro x hx h
        rcases List.mem_cons.1 (hlow x hx (by omega)) with rfl | h'
        · exact absurd h (Nat.lt_irrefl _)
        · exact h') hI2
    have hlabels := rp_rowGo_fst xs
      (adv colAct r ys (if (passedLt c ys == hi) = true then 1 else 0)).1
    simp only [rowGo]
    rw [rp_rsum_cons]
    have hgap1 := rp_antM_gap (Y := Y) (hG (r + 1) (by omega) hrt) k
    by_cases hir : i ≤ r
    · have h1 := ih' i k hir
      have h2 := hstep k
      by_cases ho : oLt (if (passedLt c ys == hi) = true then headL ys else c) k = true
      · simp only [hir, ho, and_self, ite_true] at h2 ⊢; omega
      · have hn : ¬ (i ≤ r ∧ oLt (if (passedLt c ys == hi) = true then headL ys else c) k = true) :=
          fun h => ho h.2
        rw [if_neg hn]; rw [if_neg ho] at h2; omega
    · have hz : rsum (rowGo xs (adv colAct r ys
          (if (passedLt c ys == hi) = true then 1 else 0)).1).1 i k = 0 := by
        apply rp_rsum_zero; intro x hx
        have : x.1 ∈ xs.map Prod.fst := by rw [← hlabels]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
        have := hxs y hy; omega
      rw [hz, if_neg (by omega), rp_antM_gap (Y := Y) (hG i (by omega) hit) k]
      omega

/-- The top of the row pass: `t₀` lies above every row label. -/
theorem rp_top {X : TView} (hX : (X.map Prod.fst).Pairwise (· < ·)) :
    ∀ e ∈ X, e.1 < (match X.reverse with | [] => 0 | e :: _ => e.1 + 1) := by
  have hr : (X.reverse.map Prod.fst).Pairwise (fun a b => b < a) := by
    rw [List.map_reverse, List.pairwise_reverse]; exact hX
  intro x hx
  have hx' : x ∈ X.reverse := List.mem_reverse.2 hx
  revert hr hx'
  cases X.reverse with
  | nil => intro _ h; simp at h
  | cons e rest =>
    intro hr hx'
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hr
    rcases List.mem_cons.1 hx' with rfl | h
    · simp
    · have := hr.1 _ ⟨x, h, rfl⟩; simp only; omega

/-- P7 (`rowPass_spec`). On a consistent tagged pair with increasing labels the row pass
returns the row view of `antM`. -/
theorem rowPass_spec {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) :
    (rowPass X Y).1.map Prod.fst = X.map Prod.fst ∧
    ∀ i k, rsum (rowPass X Y).1 i k = antM X Y i k := by
  have htop := rp_top hX
  have hrev : (X.reverse.map Prod.fst).Pairwise (fun a b => b < a) := by
    rw [List.map_reverse, List.pairwise_reverse]; exact hX
  generalize ht : (match X.reverse with | [] => 0 | e :: _ => e.1 + 1) = t₀ at htop
  obtain ⟨sk, hsk, hs1, hs2⟩ := adv_spec colAct t₀ Y 0
  have hz : ∀ x ∈ X, ¬ t₀ ≤ x.1 := fun x hx => by have := htop x hx; omega
  have hLr0 : mLr X t₀ = 0 := by
    unfold mLr; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro x hx; simp [hz x hx]
  have hI : RInv X Y t₀ sk (adv colAct t₀ Y 0).1 := by
    refine ⟨hsk.symm, by unfold actN; omega, ?_⟩
    rcases hs2 with h | ⟨h1, e, rest, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨by unfold actN; omega, e, rest, h2, h3⟩
  have hA0 : ∀ k, antM X Y t₀ k = 0 := by
    intro k; unfold antM
    have : mHi X t₀ k = 0 := by
      unfold mHi; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro x hx; simp [hz x hx]
    omega
  have spec := rp_rowGo_spec hX hY hc X.reverse t₀ sk _ hrev (fun e he => List.mem_reverse.1 he)
    (fun e he => htop e (List.mem_reverse.1 he)) (fun e he _ => List.mem_reverse.2 he) hI
  have hR : (rowPass X Y).1 = (rowGo X.reverse (adv colAct t₀ Y 0).1).1.reverse := by
    rw [← ht]; rfl
  rw [hR]
  refine ⟨?_, fun i k => ?_⟩
  · rw [List.map_reverse, rp_rowGo_fst, List.map_reverse, List.reverse_reverse]
  · have hr : rsum (rowGo X.reverse (adv colAct t₀ Y 0).1).1.reverse i k =
        rsum (rowGo X.reverse (adv colAct t₀ Y 0).1).1 i k := by
      simp only [rsum, List.filter_reverse, List.length_reverse]
    rw [hr]
    by_cases hit : i ≤ t₀
    · have := spec i k hit; rw [hA0] at this; omega
    · have hl := rp_rowGo_fst X.reverse (adv colAct t₀ Y 0).1
      rw [rp_rsum_zero, rp_antM_gap (i' := t₀), hA0]
      · intro x hx; have := htop x hx; omega
      · intro x hx
        have : x.1 ∈ X.reverse.map Prod.fst := by rw [← hl]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
        have := htop y (List.mem_reverse.1 hy); omega

end RangeLIS
