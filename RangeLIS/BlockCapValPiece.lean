import RangeLIS.BlockCapValGrid
import Mathlib.Data.Finset.Order

/-!
# Folding a piece into the step keys

Definitions: `RangeLIS/BlockCapDefs.lean` (`gapS`, `backS`, `foldPiece`, `foldPieces`). Prose:
`solution/RESULT.md` §1.

`KeyRep τ P t`: `t` is the list of step keys of the `τ`-capped profile of the points `P`
(`t[j]` is the least key at which the profile reaches `j + 1`). `foldPiece_rep`: folding a node
with the points `D` turns the step keys of `P` into those of `P ++ D`. If the least grid index
where the new profile reaches `j + 1` is a key of `D`, this key is the new step key; if it is a
gap, the new step key belongs to `P`, every chain that ends there lies in `P` (`step_in_left`),
and it is the old step key number `j`.
-/

namespace RangeLIS

open Steps

/-- `t` is the list of step keys of the capped profile of `P`. -/
structure KeyRep (τ : ℕ) (P : List Pt) (t : List Key) : Prop where
  mem : ∀ k ∈ t, ∃ q ∈ P, key q = k
  iff : ∀ (j : ℕ) (b : WithBot Key),
    (∃ k, t[j]? = some k ∧ (k : WithBot Key) ≤ b) ↔ j + 1 ≤ capProf τ P b

/-- The step keys of the empty profile. -/
theorem KeyRep.nil (τ : ℕ) : KeyRep τ [] [] :=
  ⟨by simp, fun j b => by simp [capProf, winD, lis]⟩

/-- The step key number `j` exists for every level that is reached. -/
theorem exists_step (τ : ℕ) (P : List Pt) {j : ℕ}
    (hj : j + 1 ≤ min (lis (P.map Prod.snd)) τ) :
    ∃ q ∈ P, ∀ b : WithBot Key, (key q : WithBot Key) ≤ b ↔ j + 1 ≤ capProf τ P b := by
  obtain ⟨p, t, rfl, -, -, -, hmem, hiff⟩ := step_keys_exist τ P
  obtain ⟨q, hq, he⟩ := hmem (j + 1) (by omega) hj
  exact ⟨q, hq, fun b => by rw [← he]; exact hiff (j + 1) (by omega) hj b⟩

theorem KeyRep.length {τ : ℕ} {P : List Pt} {t : List Key} (h : KeyRep τ P t) :
    t.length = min (lis (P.map Prod.snd)) τ := by
  apply le_antisymm
  · by_contra hc
    have hlt : min (lis (P.map Prod.snd)) τ < t.length := by omega
    have := (h.iff _ (t[min (lis (P.map Prod.snd)) τ] : Key)).1
      ⟨_, List.getElem?_eq_getElem hlt, le_rfl⟩
    have := capProf_le_top τ P ((t[min (lis (P.map Prod.snd)) τ] : Key) : WithBot Key)
    omega
  · by_contra hc
    obtain ⟨q, -, hq⟩ := exists_step τ P (j := t.length) (by omega)
    obtain ⟨k, hk, -⟩ := (h.iff t.length (key q)).2 ((hq _).1 le_rfl)
    simp at hk

/-- A list of step keys given index by index. -/
theorem KeyRep.of_steps {τ : ℕ} {P : List Pt} {t : List Key}
    (hlen : t.length = min (lis (P.map Prod.snd)) τ)
    (h : ∀ j < t.length, ∃ q ∈ P, t[j]? = some (key q) ∧
      ∀ b : WithBot Key, (key q : WithBot Key) ≤ b ↔ j + 1 ≤ capProf τ P b) : KeyRep τ P t := by
  refine ⟨fun k hk => ?_, fun j b => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
    obtain ⟨q, hq, he, -⟩ := h j hj
    rw [List.getElem?_eq_getElem hj, Option.some_inj] at he
    exact ⟨q, hq, he.symm⟩
  · by_cases hj : j < t.length
    · obtain ⟨q, -, he, hb⟩ := h j hj
      rw [← hb b, he]
      simp
    · have := capProf_le_top τ P b
      rw [List.getElem?_eq_none (by omega)]
      constructor
      · rintro ⟨k, hk, -⟩; exact absurd hk (by simp)
      · intro hc; omega

/-! ### A step key of `P ++ D` that is not in `D` is a step key of `P` -/

/-- If the profile of `P ++ D` reaches `j + 1` first at the key of `q`, and no point of `D` has
this key, then the profile of `P` reaches `j + 1` there: a chain with a point in `D` would end
below the key. -/
theorem step_in_left {τ j : ℕ} {P D : List Pt} (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1))
    {k : Key} (hD : ∀ p ∈ D, key p ≠ k)
    (hk : ∀ b : WithBot Key, (k : WithBot Key) ≤ b ↔ j + 1 ≤ capProf τ (P ++ D) b) :
    j + 1 ≤ capProf τ P k := by
  have h0 := (hk k).1 le_rfl
  obtain ⟨C, hs, hv, hw, hl⟩ := exists_sublist_winD (P ++ D) ⊥ k
  obtain ⟨CP, CD, rfl, hsP, hsD⟩ := List.sublist_append_iff.1 hs
  rcases CD with _ | ⟨y, CD⟩
  · rw [List.append_nil] at hv hw hl
    have := sublist_le_winD hsP hv hw
    unfold capProf at h0 ⊢; omega
  · exfalso
    have hcross := (List.pairwise_append.1 hPD).2.2
    rw [List.map_append, List.pairwise_append] at hv
    have hltD : ∀ x ∈ y :: CD, key x < k := fun x hx =>
      lt_of_le_of_ne (WithBot.coe_le_coe.1
        ((inWin_iff _ _ _).1 (hw x (List.mem_append_right _ hx))).2) (hD x (hsD.subset hx))
    have hlt : ∀ x ∈ CP ++ y :: CD, key x < k := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · refine lt_trans ((key_lt_iff x y).2 (Or.inl (hv.2.2 x.2 (List.mem_map_of_mem hx) y.2
          (List.mem_map_of_mem List.mem_cons_self)))) (hltD y List.mem_cons_self)
      · exact hltD x hx
    have h1 := sublist_le_winD (a := ⊥) (b := ((predK k : Key) : WithBot Key)) hs
      (by rw [List.map_append, List.pairwise_append]; exact hv) fun x hx => by
        rw [inWin_iff]
        exact ⟨WithBot.bot_lt_coe _, WithBot.coe_le_coe.2 ((le_predK _ _).2 (hlt x hx))⟩
    have h2 := (hk (predK k : Key)).2 (by unfold capProf at h0 ⊢; omega)
    exact absurd (WithBot.coe_le_coe.1 h2) (not_le.2 (predK_lt k))

/-! ### The gap of a key -/

/-- The number of keys of the node that are `≤ x`. -/
def nodeRank (nd : BlockNode) (x : Key) : ℕ :=
  (bsearch (fun i => decide (x < nd.keys.getD i x)) 0 nd.keys.size).1

theorem gapS_val (nd : BlockNode) (x : Key) : (gapS nd x).val = 2 * nodeRank nd x + 1 := rfl

theorem nodeRank_spec {nd : BlockNode} {D : List Pt} (h : NodeHolds nd D) (x : Key) :
    nodeRank nd x ≤ (nodeKeys D).length ∧
      ∀ i ≤ (nodeKeys D).length, kAt (nodeKeys D) i ≤ (x : WithBot Key) ↔ i ≤ nodeRank nd x := by
  have hks := nodeKeys_pairwise h.pw
  have hsz : nd.keys.size = (nodeKeys D).length := by rw [h.keys_eq, List.size_toArray]
  have hget : ∀ i (hi : i < (nodeKeys D).length), nd.keys.getD i x = (nodeKeys D)[i] :=
    fun i hi => by rw [h.keys_eq]; simp [hi]
  obtain ⟨-, h2, h3, h4⟩ := bsearch_spec (fun i => decide (x < nd.keys.getD i x))
    (lo := 0) (hi := nd.keys.size) (Nat.zero_le _) (by
      intro a b _ hab hb ha
      rw [hsz] at hb
      rw [hget a (by omega)] at ha
      rw [hget b hb]
      simp only [decide_eq_true_eq] at ha ⊢
      rcases Nat.lt_or_ge a b with hlt | hge
      · exact lt_trans ha (List.pairwise_iff_getElem.1 hks a b _ _ hlt)
      · have : a = b := by omega
        subst this; exact ha)
  change nodeRank nd x ≤ _ at h2
  change nodeRank nd x < _ → decide (x < nd.keys.getD (nodeRank nd x) x) = true at h3
  change ∀ y, 0 ≤ y → y < nodeRank nd x → decide (x < nd.keys.getD y x) = false at h4
  rw [hsz] at h2 h3
  refine ⟨h2, fun i hi => ?_⟩
  rcases i with _ | i
  · simp [kAt]
  · rw [kAt_succ _ (by omega), WithBot.coe_le_coe]
    constructor
    · intro hle
      by_contra hc
      have hr : nodeRank nd x < (nodeKeys D).length := by omega
      have hx := h3 hr
      rw [hget _ hr, decide_eq_true_eq] at hx
      have hri := (kAt_le_iff hks (a := nodeRank nd x + 1) (b := i + 1) (by omega) hi).2 (by omega)
      rw [kAt_succ _ (by omega), kAt_succ _ (by omega), WithBot.coe_le_coe] at hri
      exact absurd (lt_of_lt_of_le hx hri) (not_lt.2 hle)
    · intro hlt
      have hx := h4 i (Nat.zero_le _) (by omega)
      rw [hget i (by omega), decide_eq_false_iff_not, not_lt] at hx
      exact hx

/-! ### One piece -/

theorem backS_val_length (nd : BlockNode) (old : Array Key) : ∀ (cs : List ℕ) (j : ℕ),
    (backS nd old j cs).val.length = cs.length
  | [], _ => rfl
  | c :: cs, j => by
    simp only [backS, val_bind, val_pure, List.length_cons, backS_val_length nd old cs (j + 1)]

theorem backS_get (nd : BlockNode) (old : Array Key) : ∀ (cs : List ℕ) (j i : ℕ),
    (backS nd old j cs).val[i]? = (cs[i]?).map fun c =>
      if c % 2 = 0 then nd.keys.getD (c / 2 - 1) (toLex (0, 0)) else old.getD (j + i) (toLex (0, 0))
  | [], _, _ => by simp [backS]
  | c :: cs, j, 0 => by
    simp only [backS, val_bind, val_pure, List.getElem?_cons_zero, Option.map_some, Nat.add_zero]
  | c :: cs, j, i + 1 => by
    simp only [backS, val_bind, val_pure, List.getElem?_cons_succ, backS_get nd old cs (j + 1) i,
      show j + 1 + i = j + (i + 1) by omega]

theorem foldPiece_val (τ : ℕ) (nd : BlockNode) (t : List Key) :
    (foldPiece τ nd t).val = (backS nd t.toArray 0 (sPiece τ (2 * nd.keys.size + 1) (winS τ nd)
      (t.map fun x => 2 * nodeRank nd x + 1).toArray).val).val := by
  simp only [foldPiece, val_bind, val_traverseL, val_toArrayL, gapS_val]

/-- **One piece.** Folding the node of `D` turns the step keys of `P` into those of `P ++ D`. -/
theorem foldPiece_rep {τ : ℕ} {P D : List Pt} {nd : BlockNode} {t : List Key}
    (hPD : (P ++ D).Pairwise (fun x y => x.1 < y.1)) (hnd : NodeHolds nd D) (h : KeyRep τ P t) :
    KeyRep τ (P ++ D) (foldPiece τ nd t).val := by
  obtain ⟨M, hM'⟩ := Finset.exists_le ((P ++ D).map key).toFinset
  have hM : ∀ p ∈ P ++ D, key p ≤ M := fun p hp =>
    hM' _ (List.mem_toFinset.2 (List.mem_map_of_mem hp))
  have hMD : ∀ k ∈ nodeKeys D, k ≤ M := fun k hk => by
    obtain ⟨p, hp, rfl⟩ := mem_nodeKeys.1 hk
    exact hM p (List.mem_append_right _ hp)
  have hks := nodeKeys_pairwise hnd.pw
  have hcross := (List.pairwise_append.1 hPD).2.2
  have hPnot : ∀ p ∈ P, key p ∉ nodeKeys D := fun p hp hk => by
    obtain ⟨q, hq, he⟩ := mem_nodeKeys.1 hk
    have := hcross p hp q hq
    rw [key_inj he] at this
    exact lt_irrefl _ this
  have hsz : nd.keys.size = (nodeKeys D).length := by rw [hnd.keys_eq, List.size_toArray]
  set N := 2 * (nodeKeys D).length + 1 with hN
  -- the old step keys, as gaps of the grid
  have hgap : ∀ q ∈ P, ∀ b ≤ N, (key q : WithBot Key) ≤ gridThr (nodeKeys D) M b ↔
      2 * nodeRank nd (key q) + 1 ≤ b := fun q hq b hb =>
    le_thr_iff_gap (hM q (List.mem_append_left _ hq)) (hPnot q hq) (nodeRank_spec hnd _).1
      (nodeRank_spec hnd _).2 hb
  have hold : StepRep N (fun b => capProf τ P (gridThr (nodeKeys D) M b))
      (t.map fun x => 2 * nodeRank nd x + 1) := by
    refine ⟨fun x hx => ?_, fun j b hb => ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      have := (nodeRank_spec hnd k).1
      omega
    · rw [← h.iff, List.length_map]
      by_cases hj : j < t.length
      · obtain ⟨q, hq, he⟩ := h.mem _ (List.getElem_mem hj)
        rw [kf_getD_eq (by rwa [List.length_map]), List.getElem_map,
          List.getElem?_eq_getElem hj, ← he, ← hgap q hq b hb]
        simp [hj]
      · rw [List.getElem?_eq_none (by omega)]
        simp [hj]
  -- the new profile on the grid
  set cs := (sPiece τ N (winS τ nd) (t.map fun x => 2 * nodeRank nd x + 1).toArray).val with hcs
  have hnew : StepRep N (fun b => capProf τ (P ++ D) (gridThr (nodeKeys D) M b)) cs := by
    refine (sPiece_spec (winS_kwin τ hnd) hold).congr fun b hb => ?_
    rw [capProf_thr hPD hM (nodeRank nd) (nodeRank_spec hnd) hPnot hb]
    unfold vecStep
    congr 1
    apply Finset.sup_congr rfl
    intro m hm
    rw [show oracleVal (winS τ nd) m b = _ from winS_val τ hnd (Finset.mem_Icc.1 hm).2 hb]
  have hcslen : cs.length = min (lis ((P ++ D).map Prod.snd)) τ := by
    rw [hnew.len, hN, thr_top, capProf, winD_bot_of_le _ _ fun q hq =>
      WithBot.coe_le_coe.2 (hM q hq)]
  rw [foldPiece_val, hsz, ← hN, ← hcs]
  refine KeyRep.of_steps (by rw [backS_val_length, hcslen]) fun j hj => ?_
  rw [backS_val_length] at hj
  obtain ⟨q, hq, hqs⟩ := exists_step τ (P ++ D) (j := j) (by omega)
  refine ⟨q, hq, ?_, hqs⟩
  have hc : ∀ b ≤ N, cs[j] ≤ b ↔ (key q : WithBot Key) ≤ gridThr (nodeKeys D) M b := fun b hb => by
    rw [hqs, ← hnew.2 j b hb, kf_getD_eq hj]
    exact ⟨fun h => ⟨hj, h⟩, fun h => h.2⟩
  have hcN : cs[j] ≤ N := hnew.1 _ (List.getElem_mem hj)
  rw [backS_get, List.getElem?_eq_getElem hj, Option.map_some, Nat.zero_add]
  congr 1
  by_cases hqD : key q ∈ nodeKeys D
  · -- the new step key is a key of the piece
    obtain ⟨i, hi1, him, hi⟩ := exists_kAt hqD
    have hc' : ∀ b ≤ N, cs[j] ≤ b ↔ i ≤ b / 2 := fun b hb => by
      rw [hc b hb, hi, kAt_le_thr_iff hks hMD hi1 him hb]
    have e1 := (hc' (2 * i) (by omega)).2 (by omega)
    have e2 := (hc' cs[j] hcN).1 le_rfl
    have e : cs[j] = 2 * i := by omega
    rw [ite_eq_left (by omega), e, show 2 * i / 2 - 1 = i - 1 by omega, hnd.keys_eq]
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [kAt_succ _ (by omega), WithBot.coe_inj] at hi
    rw [hi]
    simp [show i < (nodeKeys D).length by omega]
  · -- it lies in a gap: it is the old step key with the same number
    have hqP : q ∈ P := (List.mem_append.1 hq).resolve_right fun hD =>
      hqD (mem_nodeKeys.2 ⟨q, hD, rfl⟩)
    have hr := (nodeRank_spec hnd (key q)).1
    have hc' : ∀ b ≤ N, cs[j] ≤ b ↔ 2 * nodeRank nd (key q) + 1 ≤ b := fun b hb => by
      rw [hc b hb, hgap q hqP b hb]
    have e1 := (hc' (2 * nodeRank nd (key q) + 1) (by omega)).2 le_rfl
    have e2 := (hc' cs[j] hcN).1 le_rfl
    rw [ite_eq_right (by omega)]
    have hleft := step_in_left hPD (k := key q)
      (fun p hp he => hqD (mem_nodeKeys.2 ⟨p, hp, he⟩)) hqs
    obtain ⟨k, hk, hkq⟩ := (h.iff j (key q)).2 hleft
    have h1 := (h.iff j k).1 ⟨k, hk, le_rfl⟩
    have h2 : capProf τ P k ≤ capProf τ (P ++ D) k := by
      unfold capProf winD
      exact min_le_min_right _
        (lis_mono (((List.sublist_append_left P D).filter _).map _))
    have h3 := (hqs k).2 (le_trans h1 h2)
    have hkey : k = key q := le_antisymm (WithBot.coe_le_coe.1 hkq) (WithBot.coe_le_coe.1 h3)
    rw [← hkey]
    simp [Array.getD_eq_getD_getElem?, hk]

/-! ### All pieces -/

/-- **The fold over the pieces.** -/
theorem foldPieces_rep {τ : ℕ} {nds : List BlockNode} {Ds : List (List Pt)}
    (hF : List.Forall₂ NodeHolds nds Ds) : ∀ {P : List Pt} {t : List Key},
    (P ++ Ds.flatten).Pairwise (fun x y => x.1 < y.1) → KeyRep τ P t →
    KeyRep τ (P ++ Ds.flatten) (foldPieces τ nds t).val := by
  induction hF with
  | nil =>
    intro P t _ h
    simpa [foldPieces] using h
  | @cons nd D nds Ds hnd _ ih =>
    intro P t hpw h
    rw [List.flatten_cons, ← List.append_assoc] at hpw ⊢
    simp only [foldPieces, val_bind]
    exact ih hpw (foldPiece_rep (List.pairwise_append.1 hpw).1 hnd h)

end RangeLIS
