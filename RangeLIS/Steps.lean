import RangeLIS.Fold
import RangeLIS.Monge
import Mathlib.Data.Finset.Max

/-!
# M1, M2: step keys exist, and the fold over many pieces (review M1, M2)

M1 discharges Q1's hypotheses `ht0`/`hmono`/`hrep` for the *output* of a fold, so Q1 can be
iterated; it also says the step keys are point keys (RESULT §1: "global keys outside the
query are harmless: the profile is constant across them") and gives their characterisation
`t j = min {b : j ≤ capProf τ P b}`. M2 folds identity (1) over consecutive pieces.

Statement-level definitions (trusted surface, added 2026-11-09): `IsStepRep`, `foldStep`,
`CutsOK`, `pieces`.
-/

namespace RangeLIS

/-- The capped profile is monotone in the key. -/
theorem capProf_mono (τ : ℕ) (P : List Pt) {b₁ b : WithBot Key} (h : b₁ ≤ b) :
    capProf τ P b₁ ≤ capProf τ P b := by
  unfold capProf
  exact min_le_min_right _ (winD_mono P le_rfl h)

/-! ### Proof of M1 -/

theorem capProf_le_top (τ : ℕ) (P : List Pt) (b : WithBot Key) :
    capProf τ P b ≤ min (lis (P.map Prod.snd)) τ := by
  unfold capProf winD
  exact min_le_min_right _ (lis_mono (List.filter_sublist.map _))

/-- The key just below `k` (keys have an integer second coordinate). -/
def predK (k : Key) : Key := toLex ((ofLex k).1, (ofLex k).2 - 1)

theorem le_predK (x k : Key) : x ≤ predK k ↔ x < k := by
  change toLex (ofLex x) ≤ toLex ((ofLex k).1, (ofLex k).2 - 1) ↔ toLex (ofLex x) < toLex (ofLex k)
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex]
  constructor <;> rintro (h | ⟨h₁, h₂⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only at h₂ ⊢; omega⟩
  · exact Or.inl h
  · exact Or.inr ⟨h₁, by simp only at h₂ ⊢; omega⟩

/-- Removing the (at most one) point with key `k` lowers the profile by at most one. -/
theorem winD_le_predK (P : List Pt) (k : Key) :
    winD P ⊥ (k : WithBot Key) ≤ winD P ⊥ (predK k : WithBot Key) + 1 := by
  obtain ⟨C, hs, hv, hw, hl⟩ := exists_sublist_winD P ⊥ k
  have h1 := sublist_le_winD (D := P) (C := C.filter (fun x => decide (key x ≠ k))) (a := ⊥)
    (b := predK k) (List.filter_sublist.trans hs) (hv.sublist (List.filter_sublist.map _))
    (fun x hx => by
      rw [List.mem_filter] at hx
      rw [inWin_iff]
      refine ⟨WithBot.bot_lt_coe _, WithBot.coe_le_coe.2 ((le_predK _ _).2 (lt_of_le_of_ne
        (WithBot.coe_le_coe.1 ((inWin_iff _ _ _).1 (hw x hx.1)).2) (by simpa using hx.2)))⟩)
  have h2 : (C.filter (fun x => !(decide (key x ≠ k)))).length ≤ 1 := by
    have hp : (C.filter (fun x => !(decide (key x ≠ k)))).Pairwise (fun x y => x.2 < y.2) :=
      (List.pairwise_map.1 hv).sublist List.filter_sublist
    have he : ∀ x ∈ C.filter (fun x => !(decide (key x ≠ k))), key x = k := fun x hx => by
      simpa using (List.mem_filter.1 hx).2
    generalize C.filter (fun x => !(decide (key x ≠ k))) = L at hp he
    match L, hp, he with
    | [], _, _ => simp
    | [_], _, _ => simp
    | x :: y :: L, hp, he =>
      exfalso
      have hxy := List.rel_of_pairwise_cons hp (List.mem_cons_self ..)
      have : x = y := key_inj ((he x (by simp)).trans (he y (by simp)).symm)
      rw [this] at hxy
      exact lt_irrefl _ hxy
  have := List.length_eq_length_filter_add (l := C) (fun x => decide (key x ≠ k))
  omega

/-- The point keys at which the capped profile is `≥ j`. -/
def stepKeySet (τ : ℕ) (P : List Pt) (j : ℕ) : Finset Key :=
  (P.map key).toFinset.filter (fun k => j ≤ capProf τ P (k : WithBot Key))

/-- The `j`-th step key: the least point key at which the capped profile reaches `j`. -/
def stepKey (τ : ℕ) (P : List Pt) (j : ℕ) : WithBot Key :=
  if j = 0 then ⊥ else
    if h : (stepKeySet τ P j).Nonempty then (((stepKeySet τ P j).min' h : Key) : WithBot Key)
    else ⊥

theorem stepKeySet_nonempty (τ : ℕ) (P : List Pt) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ min (lis (P.map Prod.snd)) τ) : (stepKeySet τ P j).Nonempty := by
  have hP : (P.map key).toFinset.Nonempty := by
    cases P with
    | nil => simp [lis] at h2; omega
    | cons q P => exact ⟨key q, by simp⟩
  refine ⟨(P.map key).toFinset.max' hP, Finset.mem_filter.2 ⟨Finset.max'_mem _ _, ?_⟩⟩
  have : winD P ⊥ (((P.map key).toFinset.max' hP : Key) : WithBot Key) =
      lis (P.map Prod.snd) :=
    winD_bot_of_le P _ fun q hq => WithBot.coe_le_coe.2
      (Finset.le_max' _ _ (List.mem_toFinset.2 (List.mem_map_of_mem hq)))
  unfold capProf
  rw [this]
  omega

theorem stepKey_eq (τ : ℕ) (P : List Pt) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ min (lis (P.map Prod.snd)) τ) :
    stepKey τ P j = (((stepKeySet τ P j).min' (stepKeySet_nonempty τ P j h1 h2) : Key) :
      WithBot Key) := by
  unfold stepKey
  split_ifs with h0 h
  · omega
  · rfl
  · exact absurd (stepKeySet_nonempty τ P j h1 h2) h

theorem stepKey_le_iff (τ : ℕ) (P : List Pt) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j ≤ min (lis (P.map Prod.snd)) τ) (b : WithBot Key) :
    stepKey τ P j ≤ b ↔ j ≤ capProf τ P b := by
  rw [stepKey_eq τ P j h1 h2]
  have hmem := Finset.min'_mem (stepKeySet τ P j) (stepKeySet_nonempty τ P j h1 h2)
  constructor
  · intro h
    exact (Finset.mem_filter.1 hmem).2.trans (capProf_mono τ P h)
  · intro h
    set F : Finset Key := (P.map key).toFinset.filter (fun k : Key => (k : WithBot Key) ≤ b)
      with hFdef
    by_cases hF : F.Nonempty
    · have hkF := Finset.mem_filter.1 (Finset.max'_mem F hF)
      have heq : winD P ⊥ ((F.max' hF : Key) : WithBot Key) = winD P ⊥ b := by
        unfold winD
        congr 2
        apply List.filter_congr
        intro x hx
        have : (key x : WithBot Key) ≤ (F.max' hF : Key) ↔ (key x : WithBot Key) ≤ b :=
          ⟨fun h' => h'.trans hkF.2, fun h' => WithBot.coe_le_coe.2 (Finset.le_max' F (key x)
            (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem hx), h'⟩))⟩
        simp only [inWin, WithBot.bot_lt_coe, true_and, this]
      have hkKS : F.max' hF ∈ stepKeySet τ P j :=
        Finset.mem_filter.2 ⟨hkF.1, by unfold capProf at h ⊢; rw [heq]; exact h⟩
      exact (WithBot.coe_le_coe.2 (Finset.min'_le _ _ hkKS)).trans hkF.2
    · exfalso
      have : winD P ⊥ b = 0 := by
        unfold winD
        rw [List.filter_eq_nil_iff.2]
        · rfl
        · intro x hx hw
          exact hF ⟨key x, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem hx),
            ((inWin_iff _ _ _).1 hw).2⟩⟩
      unfold capProf at h
      rw [this] at h
      omega

/-- **M1** Step keys exist, are point keys of `P`, and are the first keys at which the capped
profile reaches each level. No sortedness of `P` is needed. -/
theorem step_keys_exist (τ : ℕ) (P : List Pt) :
    ∃ (p : ℕ) (t : ℕ → WithBot Key), p = min (lis (P.map Prod.snd)) τ ∧ t 0 = ⊥ ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ p → t i < t j) ∧
      (∀ b, capProf τ P b = ((Finset.Icc 1 p).filter (fun j => t j ≤ b)).card) ∧
      (∀ j, 1 ≤ j → j ≤ p → ∃ q ∈ P, t j = (key q : WithBot Key)) ∧
      (∀ j, 1 ≤ j → j ≤ p → ∀ b, t j ≤ b ↔ j ≤ capProf τ P b) := by
  set p := min (lis (P.map Prod.snd)) τ with hp
  have hchar := stepKey_le_iff τ P
  refine ⟨p, stepKey τ P, rfl, by simp [stepKey], ?_, ?_, ?_, hchar⟩
  · intro i j hi hij hj
    have hle : stepKey τ P i ≤ stepKey τ P j :=
      (hchar i hi (by omega) _).2 (le_trans (by omega) ((hchar j (by omega) hj _).1 le_rfl))
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have htj := stepKey_eq τ P j (by omega) hj
      set k : Key := (stepKeySet τ P j).min' (stepKeySet_nonempty τ P j (by omega) hj)
      have hjk : j ≤ capProf τ P (k : WithBot Key) := htj ▸ (hchar j (by omega) hj _).1 le_rfl
      have hdrop := winD_le_predK P k
      have hi' : i ≤ capProf τ P (predK k : WithBot Key) := by
        unfold capProf at hjk ⊢; omega
      have := (hchar i hi (by omega) _).2 hi'
      rw [h, htj] at this
      exact absurd (WithBot.coe_le_coe.1 this) (not_le.2 ((le_predK _ _).1 le_rfl))
  · intro b
    have hcb : capProf τ P b ≤ p := capProf_le_top τ P b
    have : (Finset.Icc 1 p).filter (fun j => stepKey τ P j ≤ b) =
        Finset.Icc 1 (capProf τ P b) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h⟩
        exact ⟨h1, (hchar j h1 h2 b).1 h⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, (hchar j h1 (by omega) b).2 h2⟩
    rw [this, Nat.card_Icc]
    omega
  · intro j h1 h2
    have hmem := (Finset.mem_filter.1
      (Finset.min'_mem (stepKeySet τ P j) (stepKeySet_nonempty τ P j h1 h2))).1
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨q, hq, hqk⟩ := hmem
    exact ⟨q, hq, by rw [stepKey_eq τ P j h1 h2, hqk]⟩

/-- `t 0 = ⊥ < t 1 < … < t p` are step keys of the profile `f`: exactly Q1's `ht0`, `hmono`,
`hrep` for an abstract `f`. -/
def IsStepRep (f : WithBot Key → ℕ) (p : ℕ) (t : ℕ → WithBot Key) : Prop :=
  t 0 = ⊥ ∧ (∀ i j, 1 ≤ i → i < j → j ≤ p → t i < t j) ∧
    ∀ b, f b = ((Finset.Icc 1 p).filter (fun j => t j ≤ b)).card

/-- The right-hand side of identity (1) (as in Q1): fold the piece `D` into a profile with
step keys `t 0 … t p`. -/
def foldStep (τ : ℕ) (D : List Pt) (p : ℕ) (t : ℕ → WithBot Key) (b : WithBot Key) : ℕ :=
  min τ (((Finset.range (p + 1)).filter (fun j => t j ≤ b)).sup
    (fun j => j + capWin τ D (t j) b))

/-- **M2** Folding (1) over consecutive pieces `Ds` (positions increasing across the whole
concatenation), starting from the zero profile and using *any* step-key representation of
the current profile at each step, yields the capped profile of the concatenation. -/
theorem fold_pieces (τ : ℕ) (Ds : List (List Pt))
    (hD : Ds.flatten.Pairwise (fun x y => x.1 < y.1)) (F : ℕ → WithBot Key → ℕ)
    (h0 : ∀ b, F 0 b = 0)
    (hstep : ∀ i (hi : i < Ds.length), ∃ p t, IsStepRep (F i) p t ∧
      ∀ b, F (i + 1) b = foldStep τ Ds[i] p t b)
    (b : WithBot Key) : F Ds.length b = capProf τ Ds.flatten b := by
  have key_step : ∀ i, i ≤ Ds.length → ∀ b, F i b = capProf τ (Ds.take i).flatten b := by
    intro i
    induction i with
    | zero => intro _ b; simp [h0, capProf, winD, lis]
    | succ i ih =>
      intro hi b
      obtain ⟨p, t, ⟨ht0, hmono, hrep⟩, hF⟩ := hstep i (by omega)
      have htake : (Ds.take (i + 1)).flatten = (Ds.take i).flatten ++ Ds[i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega : i < Ds.length)]
        simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil]
      have hsub : ((Ds.take i).flatten ++ Ds[i]).Sublist Ds.flatten := by
        rw [← htake]
        conv_rhs => rw [← List.take_append_drop (i + 1) Ds, List.flatten_append]
        exact List.sublist_append_left _ _
      rw [hF b, htake, foldStep]
      exact (fold_step τ _ Ds[i] (hD.sublist hsub) p t ht0 hmono
        (fun b => by rw [← ih (by omega) b]; exact hrep b) b).symm
  rw [key_step Ds.length le_rfl b, List.take_length]

/-- Cut points `l ≤ m₁`, `m₁ + 1 ≤ m₂`, …, every cut `≤ r`. -/
def CutsOK : ℕ → List ℕ → ℕ → Prop
  | _, [], _ => True
  | l, m :: ms, r => l ≤ m ∧ m ≤ r ∧ CutsOK (m + 1) ms r

/-- The pieces `pts a l m₁, pts a (m₁+1) m₂, …, pts a (m_K + 1) r` of a range. -/
def pieces (a : Arr) : ℕ → List ℕ → ℕ → List (List Pt)
  | l, [], r => [pts a l r]
  | l, m :: ms, r => pts a l m :: pieces a (m + 1) ms r

/-- **M2′** The fold over the pieces of `A[l..r]`, read at a key above every point, is the
capped range LIS. -/
theorem fold_range (τ : ℕ) (a : Arr) (l : ℕ) (ms : List ℕ) (r : ℕ) (hc : CutsOK l ms r)
    (F : ℕ → WithBot Key → ℕ) (h0 : ∀ b, F 0 b = 0)
    (hstep : ∀ i (hi : i < (pieces a l ms r).length), ∃ p t, IsStepRep (F i) p t ∧
      ∀ b, F (i + 1) b = foldStep τ (pieces a l ms r)[i] p t b)
    (b : WithBot Key) (hb : ∀ q ∈ pts a l r, (key q : WithBot Key) ≤ b) :
    F (pieces a l ms r).length b = min (rangeLis a l r) τ := by
  have hflat : ∀ ms l, CutsOK l ms r → (pieces a l ms r).flatten = pts a l r := by
    intro ms
    induction ms with
    | nil => intro l _; simp [pieces]
    | cons m ms ih =>
      intro l hc
      obtain ⟨h1, h2, hc⟩ := hc
      rw [pieces, List.flatten_cons, ih (m + 1) hc, pts_append a l m r h1 h2]
  have hD : (pieces a l ms r).flatten.Pairwise (fun x y => x.1 < y.1) := by
    rw [hflat ms l hc]; exact pts_pairwise a l r
  rw [fold_pieces τ _ hD F h0 hstep b, hflat ms l hc, capProf, winD_bot_of_le _ b hb,
    rangeLis_eq_pts]

/-- **M2 non-vacuity** (review AGENT_REVIEW2): M1 and Q1 discharge `fold_pieces`' step
hypothesis for the canonical profiles `F i = capProf τ (pieces 0 … i-1)`. -/
theorem hstep_ok (τ : ℕ) (Ds : List (List Pt))
    (hD : Ds.flatten.Pairwise (fun x y => x.1 < y.1)) :
    ∀ i (hi : i < Ds.length), ∃ p t,
      IsStepRep (fun b => capProf τ (Ds.take i).flatten b) p t ∧
      ∀ b, capProf τ (Ds.take (i + 1)).flatten b = foldStep τ Ds[i] p t b := by
  intro i hi
  obtain ⟨p, t, _, ht0, hmono, hrep, _, _⟩ := step_keys_exist τ (Ds.take i).flatten
  refine ⟨p, t, ⟨ht0, hmono, hrep⟩, fun b => ?_⟩
  have htake : (Ds.take (i + 1)).flatten = (Ds.take i).flatten ++ Ds[i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]
    simp only [Option.toList_some, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil]
  have hsub : ((Ds.take i).flatten ++ Ds[i]).Sublist Ds.flatten := by
    rw [← htake]
    conv_rhs => rw [← List.take_append_drop (i + 1) Ds, List.flatten_append]
    exact List.sublist_append_left _ _
  rw [htake]
  exact fold_step τ _ _ (hD.sublist hsub) p t ht0 hmono hrep b

/-- **M2 end to end** (changed 2026-11-09, session 4, review AGENT_REVIEW3 SF-C: replaces
`fold_range_canonical`, which reduced to Q0b): *any* sequence of profiles that starts at
`0` and at every step applies identity (1) with *any* valid step-key representation of the
profile it currently holds ends, above every key, at the capped range LIS. Unlike
`fold_range` there is no existential hypothesis on the intermediate profiles; the proof
needs Q1 and M1 (through `hstep_ok`). Adapted from AGENT_REVIEW3's `FoldAny.lean`. -/
theorem fold_range_any (τ : ℕ) (a : Arr) (l : ℕ) (ms : List ℕ) (r : ℕ) (hc : CutsOK l ms r)
    (F : ℕ → WithBot Key → ℕ) (h0 : ∀ b, F 0 b = 0)
    (hF : ∀ i (hi : i < (pieces a l ms r).length), ∀ p t, IsStepRep (F i) p t →
      ∀ b, F (i + 1) b = foldStep τ (pieces a l ms r)[i] p t b)
    (b : WithBot Key) (hb : ∀ q ∈ pts a l r, (key q : WithBot Key) ≤ b) :
    F (pieces a l ms r).length b = min (rangeLis a l r) τ := by
  set Ds := pieces a l ms r with hDs
  have hflat : ∀ ms l, CutsOK l ms r → (pieces a l ms r).flatten = pts a l r := by
    intro ms
    induction ms with
    | nil => intro l _; simp [pieces]
    | cons m ms ih =>
      intro l hc
      obtain ⟨h1, h2, hc⟩ := hc
      rw [pieces, List.flatten_cons, ih (m + 1) hc, pts_append a l m r h1 h2]
  have hD : Ds.flatten.Pairwise (fun x y => x.1 < y.1) := by
    rw [hDs, hflat ms l hc]; exact pts_pairwise a l r
  have key : ∀ i, i ≤ Ds.length → ∀ b, F i b = capProf τ (Ds.take i).flatten b := by
    intro i
    induction i with
    | zero => intro _ b; simp [h0, capProf, winD, lis]
    | succ i ih =>
      intro hi b
      obtain ⟨p, t, hrep, hstep⟩ := hstep_ok τ Ds hD i (by omega)
      have hFi : F i = fun b => capProf τ (Ds.take i).flatten b := funext (ih (by omega))
      rw [hF i (by omega) p t (hFi ▸ hrep) b, hstep b]
  rw [key _ le_rfl b, List.take_length, hDs, hflat ms l hc, capProf, winD_bot_of_le _ b hb,
    rangeLis_eq_pts]

end RangeLIS
