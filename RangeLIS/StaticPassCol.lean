import RangeLIS.StaticPass

/-!
# The ant, column pass

Blueprint: `BLUEPRINT_1.md` §P8 (the mirror image of §P5–§P7). Proof package **C**.
Self-contained: uses only the definitions of `StaticPass.lean` (`TCons`, `mLo`, `mHi`, `mLr`,
`mHc`, `antM`), none of its theorems (`adv_spec` is re-proved here as `advC_spec`).
-/

namespace RangeLIS

/-! ### Generic counting helpers -/

private theorem lenF_or {α : Type} (L : List α) (p q r : α → Bool)
    (h : ∀ e ∈ L, p e = (q e || r e)) (hd : ∀ e ∈ L, ¬ (q e = true ∧ r e = true)) :
    (L.filter p).length = (L.filter q).length + (L.filter r).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
      (fun e he => hd e (List.mem_cons_of_mem _ he))
    have hx := h x (by simp)
    have hdx := hd x (by simp)
    simp only [List.filter_cons]
    cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

private theorem lenF_congr {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ e ∈ L, p e = q e) : (L.filter p).length = (L.filter q).length := by
  rw [List.filter_congr h]

private theorem lenF_le {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ e ∈ L, p e = true → q e = true) : (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have hx := h x (by simp)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all
    omega

private theorem lenF_zero {α : Type} (L : List α) (p : α → Bool)
    (h : ∀ e ∈ L, p e = false) : (L.filter p).length = 0 := by
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he; simp [h e he]

/-- A filter whose hits are all one element `a` counts `[a ∈ L ∧ p a]` on a `Nodup` list. -/
private theorem lenF_unique {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (p : α → Bool) (a : α) (h : ∀ e ∈ L, p e = true → e = a) :
    (L.filter p).length = if a ∈ L ∧ p a = true then 1 else 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2 (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · have hxa : x = a := h x (by simp) hp
      subst hxa
      simp [hp, ih', hL.1]
    · have hp' : p x = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ite_false, ih', List.mem_cons]
      by_cases hax : a = x
      · subst hax; simp [hp']
      · simp [hax]

private theorem nodup_of_lbl {β : Type} {L : List (ℕ × β)}
    (h : (L.map Prod.fst).Pairwise (· < ·)) : L.Nodup :=
  List.Nodup.of_map Prod.fst (h.imp (fun hab => Nat.ne_of_lt hab))

private theorem eq_of_lbl {β : Type} {L : List (ℕ × β)}
    (h : (L.map Prod.fst).Pairwise (· < ·)) {a b : ℕ × β} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a.1 = b.1) : a = b := by
  rw [List.pairwise_map] at h
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · have := h.1 b hb'; omega
    · have := h.1 a ha'; omega
    · exact ih h.2 ha' hb'

/-! ### P5′ and P6b -/

/-- P5′ (`col_cell`). The 2×2 arithmetic of one column: `a = [ρ ≥ i]`. First: a lo column.
Second: a hi column. -/
theorem col_cell (Fl Fh a : ℕ) (ha : a ≤ 1) :
    min (Fl + a) Fh = min Fl Fh + (if a = 1 ∧ Fl < Fh then 1 else 0) ∧
    min (Fl + 1) (Fh + a) = min Fl Fh + (if a = 1 ∨ Fl < Fh then 1 else 0) := by
  constructor <;> split_ifs <;> omega

set_option linter.unusedVariables false in
/-- P6b (`delta_row_form`). `δ(i,k)` counted by rows: `Lo + #{active rows ≥ i} = Hi + Lr`. -/
theorem delta_row_form {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) (i k : ℕ) :
    mLo X i k + (X.filter (fun e => decide (i ≤ e.1) && rowAct k e)).length =
      mHi X i k + mLr X i := by
  clear hX hY hc
  unfold mLo mHi mLr
  induction X with
  | nil => simp
  | cons x X ih =>
    obtain ⟨r, b, o⟩ := x
    simp only [List.filter_cons]
    rcases o with _ | p
    · cases b <;> by_cases hir : i ≤ r <;> simp [rowAct, oLt, hir] at ih ⊢ <;> omega
    · rcases Nat.lt_or_ge p k with hpk | hpk
      · have h2 := Nat.not_le.2 hpk
        cases b <;> by_cases hir : i ≤ r <;> simp [rowAct, oLt, hir, hpk, h2] at ih ⊢ <;> omega
      · have h2 := Nat.not_lt.2 hpk
        cases b <;> by_cases hir : i ≤ r <;> simp [rowAct, oLt, hir, hpk, h2] at ih ⊢ <;> omega

/-! ### `adv` (a private copy of `adv_spec`, so that this file depends on no proof of B) -/

theorem advC_spec (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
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
        have hadv : adv act t (e :: ys) (n + 1) = ((adv act t ys n).1, (adv act t ys n).2 + 1) := by
          simp [adv, ha]
        refine ⟨e :: sk, ?_, ?_, ?_⟩
        · rw [hadv]; simp only [List.cons_append]; rw [← h1]
        · simp [ha]; omega
        · rw [hadv]; simp only [List.filter_cons, ha, ite_true, List.length_cons]
          rcases h3 with h3 | ⟨h3, h4⟩
          · exact Or.inl h3
          · exact Or.inr ⟨by omega, h4⟩
    · have ha' : act t e = false := by simpa using ha
      obtain ⟨sk, h1, h2, h3⟩ := ih need
      have hadv : adv act t (e :: ys) need = ((adv act t ys need).1, (adv act t ys need).2 + 1) := by
        simp [adv, ha']
      refine ⟨e :: sk, ?_, ?_, ?_⟩
      · rw [hadv]; simp only [List.cons_append]; rw [← h1]
      · simpa [List.filter_cons, ha'] using h2
      · rw [hadv]; simpa [List.filter_cons, ha'] using h3

/-! ### Facts about one consistent tagged pair -/

/-- The invariant `I′(t)`: `ps` are the rows already passed (largest labels first), `xs` the
rest of `X.reverse`. -/
def ColInv (Y : TView) (t : ℕ) (ps xs : TView) : Prop :=
  (ps.filter (rowAct t)).length ≤ mHc Y t ∧
    (xs = [] ∨ ((ps.filter (rowAct t)).length = mHc Y t ∧
      ∃ e rest, xs = e :: rest ∧ rowAct t e = true))

private theorem partner_mem {X Y : TView} (hc : TCons X Y) {e : ℕ × Bool × Option ℕ}
    (he : e ∈ X) {p : ℕ} (hp : e.2.2 = some p) : (p, e.2.1, some e.1) ∈ Y := by
  obtain ⟨r, b, o⟩ := e
  simp only at hp; subst hp; exact (hc r p b).1 he

/-- A row with partner `c` is the partner of the column `c`, with its tag. -/
private theorem row_of_col {X Y : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·))
    (hc : TCons X Y) {c : ℕ} {hi : Bool} {ρ : Option ℕ} (hcol : (c, hi, ρ) ∈ Y)
    {e : ℕ × Bool × Option ℕ} (he : e ∈ X) (hp : e.2.2 = some c) :
    e = (e.1, hi, some c) ∧ ρ = some e.1 := by
  have h1 := partner_mem hc he hp
  have h2 := eq_of_lbl hY h1 hcol rfl
  simp only [Prod.mk.injEq] at h2
  obtain ⟨r, b, o⟩ := e
  simp only at hp h2 ⊢
  exact ⟨by rw [hp, h2.2.1], h2.2.2.symm⟩

/-- Counting the rows with partner `c` in a sub-list of `X`. -/
private theorem cnt_col {X Y : TView} (hY : (Y.map Prod.fst).Pairwise (· < ·))
    (hc : TCons X Y) {c : ℕ} {hi : Bool} {ρ : Option ℕ} (hcol : (c, hi, ρ) ∈ Y)
    (L : TView) (hL : L.Nodup) (hsub : ∀ e ∈ L, e ∈ X) (q : ℕ × Bool × Option ℕ → Bool) :
    (L.filter (fun e => decide (e.2.2 = some c) && q e)).length =
      match ρ with
      | none => 0
      | some r => if (r, hi, some c) ∈ L ∧ q (r, hi, some c) = true then 1 else 0 := by
  rcases ρ with _ | r
  · apply lenF_zero
    intro e he
    by_cases hp : e.2.2 = some c
    · have := (row_of_col hY hc hcol (hsub e he) hp).2; simp at this
    · simp [hp]
  · simp only
    have := lenF_unique L hL (fun e => decide (e.2.2 = some c) && q e) (r, hi, some c)
      (by
        intro e he hpe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
        obtain ⟨h1, h2⟩ := row_of_col hY hc hcol (hsub e he) hpe.1
        simp only [Option.some.injEq] at h2
        rw [h1, h2])
    rw [this]; simp

/-- Gap: no column label in `[t, t')`. -/
def NoLbl (Y : TView) (t t' : ℕ) : Prop := ∀ e ∈ Y, ¬ (t ≤ e.1 ∧ e.1 < t')

private theorem gap_oLt {X Y : TView} (hc : TCons X Y) {t t' : ℕ} (hg : NoLbl Y t t')
    (htt : t ≤ t') {e : ℕ × Bool × Option ℕ} (he : e ∈ X) : oLt e.2.2 t = oLt e.2.2 t' := by
  rcases hp : e.2.2 with _ | p
  · rfl
  · have := hg _ (partner_mem hc he hp)
    simp only at this
    simp only [oLt, decide_eq_decide]; omega

private theorem gap_rowAct {X Y : TView} (hc : TCons X Y) {t t' : ℕ} (hg : NoLbl Y t t')
    (htt : t ≤ t') {e : ℕ × Bool × Option ℕ} (he : e ∈ X) : rowAct t e = rowAct t' e := by
  unfold rowAct
  rcases hp : e.2.2 with _ | p
  · rfl
  · have := hg _ (partner_mem hc he hp)
    simp only at this
    split_ifs <;> simp only [decide_eq_decide] <;> omega

private theorem gap_mHc {Y : TView} {t t' : ℕ} (hg : NoLbl Y t t') (htt : t ≤ t') :
    mHc Y t = mHc Y t' := by
  unfold mHc
  apply lenF_congr
  intro e he
  have := hg e he
  congr 1; simp only [decide_eq_decide]; omega

private theorem gap_antM {X Y : TView} (hc : TCons X Y) {t t' : ℕ} (hg : NoLbl Y t t')
    (htt : t ≤ t') (i : ℕ) : antM X Y i t = antM X Y i t' := by
  unfold antM mLo mHi
  rw [gap_mHc hg htt,
    lenF_congr X _ (fun e => !e.2.1 && decide (i ≤ e.1) && oLt e.2.2 t')
      (fun e he => by rw [gap_oLt hc hg htt he]),
    lenF_congr X (fun e => e.2.1 && decide (i ≤ e.1) && oLt e.2.2 t)
      (fun e => e.2.1 && decide (i ≤ e.1) && oLt e.2.2 t')
      (fun e he => by rw [gap_oLt hc hg htt he])]

private theorem gap_inv {X Y : TView} (hc : TCons X Y) {t t' : ℕ} (hg : NoLbl Y t t')
    (htt : t ≤ t') {ps xs : TView} (hsub : ∀ e ∈ ps ++ xs, e ∈ X) (h : ColInv Y t ps xs) :
    ColInv Y t' ps xs := by
  have hps : (ps.filter (rowAct t)).length = (ps.filter (rowAct t')).length :=
    lenF_congr _ _ _ (fun e he => gap_rowAct hc hg htt (hsub e (by simp [he])))
  unfold ColInv at h ⊢
  rw [← hps, ← gap_mHc hg htt]
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | ⟨h2, e, rest, h3, h4⟩
  · exact Or.inl h2
  · refine Or.inr ⟨h2, e, rest, h3, ?_⟩
    rw [← gap_rowAct hc hg htt (hsub e (by simp [h3]))]; exact h4

/-! ### Column facts (one column `(c, hi, ρ)`) -/

private theorem oLt_succ (o : Option ℕ) (c : ℕ) : oLt o (c + 1) = (oLt o c || decide (o = some c)) := by
  rcases o with _ | p
  · rfl
  · by_cases h : p < c <;> by_cases h' : p = c <;> simp [oLt, h, h'] <;> omega

private theorem oLt_self (o : Option ℕ) (c : ℕ) (h : o = some c) : oLt o c = false := by
  subst h; simp [oLt]

private theorem lo_shift (X : TView) (i c : ℕ) :
    mLo X i (c + 1) = mLo X i c +
      (X.filter (fun e => decide (e.2.2 = some c) && (!e.2.1 && decide (i ≤ e.1)))).length := by
  unfold mLo
  apply lenF_or
  · intro e _
    simp only [oLt_succ]
    generalize e.2.1 = a; generalize decide (i ≤ e.1) = b; generalize oLt e.2.2 c = x
    generalize decide (e.2.2 = some c) = y
    revert a b x y; decide
  · intro e _ ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [oLt_self _ _ h2.1] at h1; simp at h1

private theorem hi_shift (X : TView) (i c : ℕ) :
    mHi X i (c + 1) = mHi X i c +
      (X.filter (fun e => decide (e.2.2 = some c) && (e.2.1 && decide (i ≤ e.1)))).length := by
  unfold mHi
  apply lenF_or
  · intro e _
    simp only [oLt_succ]
    generalize e.2.1 = a; generalize decide (i ≤ e.1) = b; generalize oLt e.2.2 c = x
    generalize decide (e.2.2 = some c) = y
    revert a b x y; decide
  · intro e _ ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [oLt_self _ _ h2.1] at h1; simp at h1

private theorem col_facts {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {c : ℕ} {hi : Bool}
    {ρ : Option ℕ} (hcol : (c, hi, ρ) ∈ Y) (i : ℕ) :
    mLo X i (c + 1) = mLo X i c + (if hi = false ∧ oGe ρ i = true then 1 else 0) ∧
    mHi X i (c + 1) = mHi X i c + (if hi = true ∧ oGe ρ i = true then 1 else 0) ∧
    mHc Y (c + 1) = mHc Y c + (if hi = true then 1 else 0) := by
  have hXn := nodup_of_lbl hX
  refine ⟨?_, ?_, ?_⟩
  · rw [lo_shift, cnt_col hY hc hcol X hXn (fun _ h => h)]
    rcases ρ with _ | r
    · simp [oGe]
    · have hm : (r, hi, some c) ∈ X := (hc r c hi).2 hcol
      cases hi <;> simp [hm, oGe]
  · rw [hi_shift, cnt_col hY hc hcol X hXn (fun _ h => h)]
    rcases ρ with _ | r
    · simp [oGe]
    · have hm : (r, hi, some c) ∈ X := (hc r c hi).2 hcol
      cases hi <;> simp [hm, oGe]
  · unfold mHc
    rw [lenF_or Y _ (fun e => e.2.1 && decide (e.1 < c)) (fun e => e.2.1 && decide (e.1 = c))
      (fun e _ => by
        generalize e.2.1 = a
        by_cases h : e.1 < c <;> by_cases h' : e.1 = c <;> simp [h, h'] <;> omega)
      (fun e _ ⟨h1, h2⟩ => by simp at h1 h2; omega)]
    rw [lenF_unique Y (nodup_of_lbl hY) (fun e => e.2.1 && decide (e.1 = c)) (c, hi, ρ)
      (fun e he hp => eq_of_lbl hY he hcol (by simp at hp; exact hp.2))]
    cases hi <;> simp [hcol]

/-- Between thresholds `c` and `c + 1` only rows with partner `c` change activity:
a lo one becomes inactive, a hi one active. -/
private theorem act_shift (L : TView) (c : ℕ) :
    (L.filter (rowAct (c + 1))).length +
        (L.filter (fun e => decide (e.2.2 = some c) && !e.2.1)).length =
      (L.filter (rowAct c)).length +
        (L.filter (fun e => decide (e.2.2 = some c) && e.2.1)).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨r, b, o⟩ := x
    simp only [List.filter_cons]
    rcases o with _ | p
    · cases b <;> simp [rowAct] at ih ⊢ <;> omega
    · rcases Nat.lt_trichotomy p c with h | h | h
      · have h1 : ¬ c + 1 ≤ p := by omega
        have h2 : ¬ c ≤ p := by omega
        have h3 : p < c + 1 := by omega
        have h4 : p ≠ c := by omega
        cases b <;> simp [rowAct, h, h1, h2, h3, h4] at ih ⊢ <;> omega
      · subst h
        have h1 : ¬ p + 1 ≤ p := by omega
        cases b <;> simp [rowAct, h1] at ih ⊢ <;> omega
      · have h1 : c + 1 ≤ p := by omega
        have h2 : c ≤ p := by omega
        have h3 : ¬ p < c + 1 := by omega
        have h4 : p ≠ c := by omega
        have h5 : ¬ p < c := by omega
        cases b <;> simp [rowAct, h1, h2, h3, h4, h5] at ih ⊢ <;> omega

/-! ### The order of `X.reverse = ps ++ xs` -/

private theorem rev_order {X : TView} (hX : (X.map Prod.fst).Pairwise (· < ·)) {ps xs : TView}
    (hsplit : X.reverse = ps ++ xs) :
    (∀ a ∈ ps, ∀ b ∈ xs, b.1 < a.1) ∧ xs.Pairwise (fun a b => b.1 < a.1) := by
  have h : X.reverse.Pairwise (fun a b => b.1 < a.1) :=
    List.pairwise_reverse.2 (List.pairwise_map.1 hX)
  rw [hsplit, List.pairwise_append] at h
  exact ⟨h.2.2, h.2.1⟩

private theorem passed_eq {X : TView} (hX : (X.map Prod.fst).Pairwise (· < ·)) {ps xs : TView}
    (hsplit : X.reverse = ps ++ xs) {e : ℕ × Bool × Option ℕ} (he : e ∈ X) :
    passedGt (some e.1) xs = decide (e ∈ ps) := by
  have hm : e ∈ ps ++ xs := by rw [← hsplit]; simpa using he
  obtain ⟨h1, h2⟩ := rev_order hX hsplit
  rcases xs with _ | ⟨h, rest⟩
  · simp at hm; simp [passedGt, hm]
  · by_cases hp : e ∈ ps
    · have := h1 e hp h (by simp)
      simp [passedGt, hp, this]
    · have hx : e = h ∨ e ∈ rest := by simpa [hp] using hm
      rw [List.pairwise_cons] at h2
      simp only [passedGt, hp, decide_false, decide_eq_false_iff_not, Nat.not_lt]
      rcases hx with rfl | hx
      · exact le_refl _
      · exact le_of_lt (h2.1 e hx)

/-! ### The ι-lemma and the step -/

private theorem iota {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {c : ℕ} {ps xs : TView}
    (hsplit : X.reverse = ps ++ xs) (hinv : ColInv Y c ps xs) (i : ℕ) :
    mLo X i c + mHc Y c < mHi X i c + mLr X i ↔ oGe (headL xs) i = true := by
  have hd := delta_row_form hX hY hc i c
  have hA : (X.filter (fun e => decide (i ≤ e.1) && rowAct c e)).length =
      (ps.filter (fun e => decide (i ≤ e.1) && rowAct c e)).length +
        (xs.filter (fun e => decide (i ≤ e.1) && rowAct c e)).length := by
    rw [← List.length_append, ← List.filter_append, ← hsplit, List.filter_reverse,
      List.length_reverse]
  have hle : (ps.filter (fun e => decide (i ≤ e.1) && rowAct c e)).length ≤
      (ps.filter (rowAct c)).length := lenF_le _ _ _ (fun e _ h => by simp at h; exact h.2)
  obtain ⟨h1, h2⟩ := rev_order hX hsplit
  rcases hinv with ⟨hi1, rfl | ⟨heq, e0, rest, rfl, hact⟩⟩
  · simp [headL, oGe] at hA ⊢; omega
  · rw [List.pairwise_cons] at h2
    simp only [headL, List.head?_cons, Option.map_some, oGe, decide_eq_true_eq]
    by_cases hie : i ≤ e0.1
    · have hc1 : (ps.filter (fun e => decide (i ≤ e.1) && rowAct c e)).length =
          (ps.filter (rowAct c)).length := lenF_congr _ _ _ (fun e he => by
            have := h1 e he e0 (by simp); simp; omega)
      have hc2 : 1 ≤ ((e0 :: rest).filter (fun e => decide (i ≤ e.1) && rowAct c e)).length := by
        simp [hie, hact]
      simp only [hie, iff_true]; omega
    · have hc2 : ((e0 :: rest).filter (fun e => decide (i ≤ e.1) && rowAct c e)).length = 0 :=
        lenF_zero _ _ (fun e he => by
          rcases List.mem_cons.1 he with rfl | he
          · simp; omega
          · have := h2.1 e he; simp; omega)
      simp only [hie, iff_false]; omega

private theorem out_oGe (hi : Bool) (ρ : Option ℕ) (xs : TView) (i : ℕ) :
    oGe (if (passedGt ρ xs != hi) = true then headL xs else ρ) i =
      (if hi then (oGe ρ i || oGe (headL xs) i) else (oGe ρ i && oGe (headL xs) i)) := by
  rcases ρ with _ | r <;> rcases xs with _ | ⟨h, xs⟩ <;> cases hi <;>
    simp [passedGt, headL, oGe]
  all_goals split_ifs <;> simp <;> omega

/-! ### One column, and the induction over the columns -/

private theorem cnt_passed {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {c : ℕ} {hi : Bool}
    {ρ : Option ℕ} (hcol : (c, hi, ρ) ∈ Y) {ps xs : TView} (hsplit : X.reverse = ps ++ xs)
    (q : Bool → Bool) :
    (ps.filter (fun e => decide (e.2.2 = some c) && q e.2.1)).length =
      if (passedGt ρ xs && q hi) = true then 1 else 0 := by
  have hnd : ps.Nodup := by
    have h : (ps ++ xs).Nodup := by rw [← hsplit]; exact List.nodup_reverse.2 (nodup_of_lbl hX)
    exact h.sublist (List.sublist_append_left ps xs)
  have hsub : ∀ e ∈ ps, e ∈ X := fun e he =>
    List.mem_reverse.1 (by rw [hsplit]; exact List.mem_append_left _ he)
  rw [cnt_col hY hc hcol ps hnd hsub (fun e => q e.2.1)]
  rcases ρ with _ | r
  · simp [passedGt]
  · have hm : (r, hi, some c) ∈ X := (hc r c hi).2 hcol
    have hp := passed_eq hX hsplit hm
    simp only at hp
    simp only [hp]
    by_cases h1 : (r, hi, some c) ∈ ps <;> cases q hi <;> simp [h1]

private theorem col_arith (aR aR0 cLo cHi Hc Hc0 s need : ℕ) (hi P : Bool)
    (hsh : aR + cLo = aR0 + cHi) (hLo : cLo = if (P && !hi) = true then 1 else 0)
    (hHi : cHi = if (P && hi) = true then 1 else 0)
    (hHc : Hc = Hc0 + if hi = true then 1 else 0)
    (hneed : need = if (P != hi) = true then 1 else 0) (hs : s ≤ need) (h1 : aR0 ≤ Hc0) :
    aR + s ≤ Hc ∧ (aR0 = Hc0 → s = need → aR + s = Hc) := by
  cases hi <;> cases P <;> simp at hLo hHi hHc hneed <;> omega

/-- One column of the pass: `antM` grows by the output point, and `I′(c+1)` holds after `adv`. -/
private theorem col_step {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) {c : ℕ} {hi : Bool}
    {ρ : Option ℕ} (hcol : (c, hi, ρ) ∈ Y) {ps xs : TView} (hsplit : X.reverse = ps ++ xs)
    (hinv : ColInv Y c ps xs) :
    (∀ i, antM X Y i (c + 1) = antM X Y i c +
      if oGe (if (passedGt ρ xs != hi) = true then headL xs else ρ) i = true then 1 else 0) ∧
    ∃ ps', X.reverse = ps' ++
        (adv rowAct (c + 1) xs (if (passedGt ρ xs != hi) = true then 1 else 0)).1 ∧
      ColInv Y (c + 1) ps'
        (adv rowAct (c + 1) xs (if (passedGt ρ xs != hi) = true then 1 else 0)).1 := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨hlo, hhi, hhc⟩ := col_facts hX hY hc hcol i
    have hio := iota hX hY hc hsplit hinv i
    rw [out_oGe]
    unfold antM
    rw [hlo, hhi, hhc]
    generalize oGe ρ i = a at *
    generalize oGe (headL xs) i = b at *
    cases hi <;> cases a <;> cases b <;> simp at hio ⊢ <;> omega
  · obtain ⟨sk, hsk, hs1, hs2⟩ := advC_spec rowAct (c + 1) xs
      (if (passedGt ρ xs != hi) = true then 1 else 0)
    refine ⟨ps ++ sk, ?_, ?_⟩
    · rw [List.append_assoc, ← hsk, hsplit]
    have hsh := act_shift ps c
    have hlo : (ps.filter (fun e => decide (e.2.2 = some c) && !e.2.1)).length =
        if (passedGt ρ xs && !hi) = true then 1 else 0 :=
      cnt_passed hX hY hc hcol hsplit (fun b => !b)
    have hhi : (ps.filter (fun e => decide (e.2.2 = some c) && e.2.1)).length =
        if (passedGt ρ xs && hi) = true then 1 else 0 :=
      cnt_passed hX hY hc hcol hsplit (fun b => b)
    have hhc := (col_facts hX hY hc hcol 0).2.2
    have hA : ((ps ++ sk).filter (rowAct (c + 1))).length =
        (ps.filter (rowAct (c + 1))).length + (sk.filter (rowAct (c + 1))).length := by
      rw [List.filter_append, List.length_append]
    unfold ColInv at hinv ⊢
    obtain ⟨h1, h2⟩ := hinv
    have ar := col_arith _ _ _ _ _ _ (sk.filter (rowAct (c + 1))).length _ hi (passedGt ρ xs)
      hsh hlo hhi hhc rfl hs1 h1
    rw [hA]
    refine ⟨ar.1, ?_⟩
    rcases hs2 with hs2 | ⟨hs2, e, rest, h4, h5⟩
    · exact Or.inl hs2
    · refine Or.inr ⟨?_, e, rest, h4, h5⟩
      rcases h2 with h2 | ⟨h3, -⟩
      · subst h2; simp [adv] at h4
      · exact ar.2 h3 hs2

private theorem colGo_fst : ∀ (ys xs : TView), (colGo ys xs).1.map Prod.fst = ys.map Prod.fst
  | [], _ => rfl
  | (c, hi, ρ) :: ys, xs => by
    simp only [colGo, List.map_cons, List.cons.injEq, true_and]
    exact colGo_fst ys _

private theorem csum_cons (c : ℕ) (o : Option ℕ) (L : View) (i k : ℕ) :
    csum ((c, o) :: L) i k = csum L i k + if (c < k ∧ oGe o i = true) then 1 else 0 := by
  unfold csum; simp only [List.filter_cons, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp

private theorem csum_zero {L : View} {k : ℕ} (h : ∀ x ∈ L, k ≤ x.1) (i : ℕ) : csum L i k = 0 := by
  unfold csum; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro x hx; have := h x hx; simp; omega

/-- Assembly of the column pass (induction on the columns still to process): `ys` are exactly
the columns `≥ t`, `X.reverse = ps ++ xs`, and `I′(t)` holds. -/
private theorem colGo_spec {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) :
    ∀ (ys : TView) (t : ℕ) (ps xs : TView),
      (ys.map Prod.fst).Pairwise (· < ·) → (∀ e ∈ ys, e ∈ Y) →
      (∀ e ∈ ys, t ≤ e.1) → (∀ e ∈ Y, t ≤ e.1 → e ∈ ys) →
      X.reverse = ps ++ xs → ColInv Y t ps xs →
      ∀ i k, t ≤ k → csum (colGo ys xs).1 i k + antM X Y i t = antM X Y i k := by
  intro ys
  induction ys with
  | nil =>
    intro t ps xs _ _ _ hup _ _ i k htk
    have hg : NoLbl Y t k := fun e he h => by have := hup e he h.1; simp at this
    simp only [colGo, csum, List.filter_nil, List.length_nil, Nat.zero_add]
    exact gap_antM hc hg htk i
  | cons e ys ih =>
    obtain ⟨c, hi, ρ⟩ := e
    intro t ps xs hpw hsub hge hup hsplit hinv i k htk
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hpw
    have hcol : (c, hi, ρ) ∈ Y := hsub _ List.mem_cons_self
    have htc : t ≤ c := hge _ List.mem_cons_self
    have hys : ∀ x ∈ ys, c < x.1 := fun x hx => hpw.1 _ ⟨x, hx, rfl⟩
    have habove : ∀ x ∈ Y, t ≤ x.1 → c ≤ x.1 := by
      intro x hx h
      rcases List.mem_cons.1 (hup x hx h) with rfl | h'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (hys x h')
    have hg : ∀ j, j ≤ c → NoLbl Y t j := by
      intro j hjc x hx h; have := habove x hx h.1; omega
    have hsubX : ∀ e ∈ ps ++ xs, e ∈ X := fun e he =>
      List.mem_reverse.1 (by rw [hsplit]; exact he)
    have hinv1 := gap_inv hc (hg c (Nat.le_refl _)) htc hsubX hinv
    obtain ⟨hstep, ps', hsplit', hinv2⟩ := col_step hX hY hc hcol hsplit hinv1
    have ih' := ih (c + 1) ps' _ hpw.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      (fun x hx => hys x hx)
      (by
        intro x hx h
        rcases List.mem_cons.1 (hup x hx (by omega)) with rfl | h'
        · exact absurd h (by simp)
        · exact h') hsplit' hinv2
    have hlabels := colGo_fst ys
      (adv rowAct (c + 1) xs (if (passedGt ρ xs != hi) = true then 1 else 0)).1
    simp only [colGo]
    rw [csum_cons]
    have hgap0 := gap_antM (X := X) hc (hg c (Nat.le_refl _)) htc i
    by_cases hck : c < k
    · have h1 := ih' i k hck
      have h2 := hstep i
      by_cases ho : oGe (if (passedGt ρ xs != hi) = true then headL xs else ρ) i = true
      · simp only [ho, hck, and_self, ite_true] at h2 ⊢; omega
      · rw [Bool.not_eq_true] at ho
        simp only [ho, Bool.false_eq_true, and_false, ite_false, Nat.add_zero] at h2 ⊢; omega
    · have hz : csum (colGo ys (adv rowAct (c + 1) xs
          (if (passedGt ρ xs != hi) = true then 1 else 0)).1).1 i k = 0 := by
        apply csum_zero; intro x hx
        have : x.1 ∈ ys.map Prod.fst := by rw [← hlabels]; exact List.mem_map_of_mem hx
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 this
        have := hys y hy; omega
      rw [hz, ite_eq_right_iff.2 (fun h => absurd h.1 hck), Nat.zero_add]
      exact gap_antM hc (hg k (by omega)) htk i

/-- P8 (`colPass_spec`). On a consistent tagged pair with increasing labels the column pass
returns the col view of `antM`. -/
theorem colPass_spec {X Y : TView} (hX : (X.map Prod.fst).Pairwise (· < ·))
    (hY : (Y.map Prod.fst).Pairwise (· < ·)) (hc : TCons X Y) :
    (colPass X Y).1.map Prod.fst = Y.map Prod.fst ∧
    ∀ i k, csum (colPass X Y).1 i k = antM X Y i k := by
  refine ⟨colGo_fst Y _, fun i k => ?_⟩
  obtain ⟨sk, hsk, hs1, hs2⟩ := advC_spec rowAct 0 X.reverse 0
  have hHc0 : mHc Y 0 = 0 := lenF_zero _ _ (fun e _ => by simp)
  have hinv : ColInv Y 0 sk (adv rowAct 0 X.reverse 0).1 := by
    unfold ColInv; rw [hHc0]
    refine ⟨hs1, ?_⟩
    rcases hs2 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have h := colGo_spec hX hY hc Y 0 sk _ hY (fun _ h => h) (fun _ _ => Nat.zero_le _)
    (fun _ h _ => h) hsk hinv i k (Nat.zero_le _)
  have h0 : antM X Y i 0 = 0 := by
    unfold antM; rw [hHc0]
    have : mLo X i 0 = 0 := lenF_zero _ _ (fun e _ => by
      rcases e with ⟨r, b, _ | p⟩ <;> simp [oLt])
    omega
  simp only [colPass]
  omega

end RangeLIS
