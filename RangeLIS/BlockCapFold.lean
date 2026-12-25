import RangeLIS.BlockCapDefs
import RangeLIS.KTreeFold
import RangeLIS.StaticSort

/-!
# The counted fold of one piece computes the fold of `KTreeFoldDefs.lean`

Definitions: `RangeLIS/BlockCapDefs.lean` (`sScan`, `sMaxima`, `sMids`, `sLookup`, `sHalve`,
`sRounds`, `sPiece`: arrays, binary search, a counted window oracle `Q`) and
`RangeLIS/KTreeFoldDefs.lean` (`fScan`, …, `fPiece`: the same procedure on lists, for an oracle
`C : ℕ → ℕ → ℕ`). Prose: `solution/RESULT.md` §1. Level by level the values are equal, for every
oracle and every input; `sPiece_val` is the result. With `fPiece_spec` it gives the meaning of
`sPiece` (`sPiece_spec`).
-/

namespace RangeLIS

open Steps

/-- The values of a counted window oracle. -/
abbrev oracleVal (Q : ℕ → ℕ → Steps ℕ) : ℕ → ℕ → ℕ := fun a b => (Q a b).val

/-! ### Scan and maxima -/

theorem sScan_val (Q : ℕ → ℕ → Steps ℕ) (t : List ℕ) (b : ℕ) : ∀ (k j : ℕ),
    (sScan Q t.toArray b k j).val = (fScan (oracleVal Q) t b (List.range' j k)).1
  | 0, _ => rfl
  | k + 1, j => by
    have ih := sScan_val Q t b k (j + 1)
    have hrk : (if j = 0 then 0 else t.toArray.getD (j - 1) 0) = rowKey t j := by
      unfold rowKey
      simp [List.getD_eq_getElem?_getD]
    rw [List.range'_succ]
    simp only [sScan, fScan, val_bind, hrk, val_ite, val_pure, ih]
    split_ifs
    · rfl
    · rfl

theorem sMaxima_val (τ : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : List ℕ) :
    ∀ (fuel : ℕ) (probes : List ℕ) (low high : ℕ), probes.length ≤ fuel →
      (sMaxima τ Q t.toArray fuel probes low high).val =
        (fMaxima τ (oracleVal Q) t probes low high).1
  | 0, probes, low, high, h => by
    have : probes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [fMaxima_nil]; rfl
  | fuel + 1, probes, low, high, h => by
    simp only [sMaxima, val_bind, val_lenL, val_takeL, val_dropL]
    rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
    · have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_nil] at hlen
      have : probes = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      rw [fMaxima_nil]; rfl
    · have hlen := congrArg List.length hd
      simp only [List.length_drop, List.length_cons] at hlen
      rw [fMaxima_eq τ (oracleVal Q) t probes low high hd]
      simp only [val_bind, val_appendL, sScan_val]
      rw [sMaxima_val τ Q t fuel _ _ _ (by rw [List.length_take]; omega),
        sMaxima_val τ Q t fuel _ _ _ (by omega)]

/-- The probes of an output of `fMaxima` are the probes it was given, in order. -/
theorem fMaxima_fst (τ : ℕ) (C : ℕ → ℕ → ℕ) (t : List ℕ) (probes : List ℕ) (low high : ℕ) :
    (fMaxima τ C t probes low high).1.map Prod.fst = probes := by
  induction hn : probes.length using Nat.strong_induction_on generalizing probes low high with
  | _ n ih =>
  rcases hd : probes.drop (probes.length / 2) with _ | ⟨b, R⟩
  · have hlen := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at hlen
    have : probes = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [fMaxima_nil]; rfl
  · have hlen := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at hlen
    rw [fMaxima_eq τ C t probes low high hd]
    simp only [List.map_append, List.map_cons]
    rw [ih _ (by rw [List.length_take]; omega) (probes.take (probes.length / 2)) _ _ rfl,
      ih R.length (by omega) R _ _ rfl, ← hd, List.take_append_drop]

/-! ### Midpoints -/

theorem msort_le_pairwise (fuel : ℕ) (L : List ℕ) (hf : L.length ≤ fuel) :
    (msort (fun x y => decide (x ≤ y)) fuel L).1.Pairwise (· ≤ ·) := by
  suffices h : (msort (fun x y => decide (x ≤ y)) fuel L).1.Pairwise
      (fun x y => decide (x ≤ y) = true) from h.imp (fun h' => by simpa using h')
  induction fuel generalizing L with
  | zero =>
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [msort]
  | succ f ih =>
    unfold msort
    dsimp only
    split_ifs with h1
    · match L, h1 with
      | [], _ => simp
      | [_], _ => simp
    · apply List.pairwise_merge
      · intro a b c hab hbc
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega
      · intro a b
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      · exact ih _ (by rw [List.length_take]; omega)
      · exact ih _ (by rw [List.length_drop]; omega)

theorem sDedup_spec : ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) →
    (sDedup l).val.Pairwise (· < ·) ∧ ∀ z, z ∈ (sDedup l).val ↔ z ∈ l
  | [], _ => by simp [sDedup]
  | x :: l, h => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    obtain ⟨h1, h2⟩ := sDedup_spec hl
    simp only [sDedup, val_bind, val_pure]
    rcases hr : (sDedup l).val with _ | ⟨y, r⟩
    · rw [hr] at h2
      refine ⟨by simp, fun z => ?_⟩
      have : z ∉ l := fun hz => by simpa using (h2 z).2 hz
      simp [this]
    · rw [hr] at h1 h2
      have hyl : y ∈ l := (h2 y).1 List.mem_cons_self
      simp only
      split_ifs with hxy
      · subst hxy
        refine ⟨h1, fun z => ?_⟩
        rw [h2 z, List.mem_cons]
        exact ⟨Or.inr, fun hz => hz.elim (fun e => e ▸ hyl) id⟩
      · refine ⟨List.pairwise_cons.2 ⟨fun z hz => ?_, h1⟩, fun z => ?_⟩
        · have hxy' : x < y := lt_of_le_of_ne (hx y hyl) hxy
          rcases List.mem_cons.1 hz with rfl | hz
          · exact hxy'
          · exact lt_trans hxy' ((List.pairwise_cons.1 h1).1 z hz)
        · rw [List.mem_cons, h2 z, List.mem_cons]

theorem fMids_pairwise (ivs : List (ℕ × ℕ)) : (fMids ivs).Pairwise (· < ·) := by
  unfold fMids
  exact (Finset.sortedLT_sort _).pairwise

theorem sMids_val (ivs : List (ℕ × ℕ)) : (sMids ivs).val = fMids ivs := by
  simp only [sMids, val_bind, val_filterL, val_mapL, val_lenL, val_ofPair]
  set ms := (ivs.filter (fun iv => decide (iv.1 < iv.2))).map (fun iv => (iv.1 + iv.2) / 2)
    with hms
  obtain ⟨h1, h2⟩ := sDedup_spec (msort_le_pairwise ms.length ms le_rfl)
  refine List.Pairwise.eq_of_mem_iff h1 (fMids_pairwise ivs) fun z => ?_
  rw [h2, (msort_perm _ _ _).mem_iff]
  unfold fMids
  rw [Finset.mem_sort, List.mem_toFinset]

/-! ### Lookup by binary search -/

theorem sLookup_val {out : List (ℕ × ℕ)} (hs : (out.map Prod.fst).Pairwise (· < ·)) (m : ℕ) :
    (sLookup out.toArray m).val = fLookup out m := by
  have hget : ∀ i (hi : i < out.length), out.toArray.getD i (0, 0) = out[i] := fun i hi => by
    simp [hi]
  have hlt : ∀ i j (hi : i < out.length) (hj : j < out.length), i < j → out[i].1 < out[j].1 :=
    fun i j hi hj hij => List.pairwise_iff_getElem.1 (List.pairwise_map.1 hs) i j hi hj hij
  obtain ⟨-, -, h3, h4⟩ := bsearch_spec (fun i => decide (m ≤ (out.toArray.getD i (0, 0)).1))
    (lo := 0) (hi := out.length) (Nat.zero_le _) (by
      intro x y _ hxy hy hx
      rw [hget x (by omega)] at hx
      rw [hget y hy]
      simp only [decide_eq_true_eq] at hx ⊢
      rcases Nat.lt_or_ge x y with h | h
      · have := hlt x y (by omega) hy h; omega
      · have : x = y := by omega
        subst this; exact hx)
  set i := (bsearch (fun i => decide (m ≤ (out.toArray.getD i (0, 0)).1)) 0 out.length).1
  have hval : (sLookup out.toArray m).val = if i < out.length ∧ (out.toArray.getD i (0, 0)).1 = m
      then (out.toArray.getD i (0, 0)).2 else 0 := rfl
  rw [hval]
  change _ = ((out.find? (fun x => decide (x.1 = m))).map Prod.snd).getD 0
  rcases hf : out.find? (fun x => decide (x.1 = m)) with _ | y
  · rw [hf, Option.map_none, Option.getD_none]
    split_ifs with hc
    · obtain ⟨hi, he⟩ := hc
      rw [hget i hi] at he
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using he) (hf out[i] (List.getElem_mem hi))
    · rfl
  · have hym : y.1 = m := by simpa using List.find?_some hf
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some hf)
    have hij : i ≤ j := by
      by_contra hc
      have := h4 j (Nat.zero_le _) (by omega)
      rw [hget j hj, hjy] at this
      simp only [decide_eq_false_iff_not] at this
      omega
    have hi : i < out.length := by omega
    have hPi := h3 hi
    rw [hget i hi] at hPi
    simp only [decide_eq_true_eq] at hPi
    have hije : i = j := by
      by_contra hne
      have := hlt i j hi hj (by omega)
      rw [hjy] at this
      omega
    have hiy : out[i] = y := by rw [← hjy]; congr 1
    have hiy' : out.toArray.getD i (0, 0) = y := by rw [hget i hi, hiy]
    rw [ite_eq_left ⟨hi, by rw [hiy']; exact hym⟩, hiy', hf]
    rfl

/-! ### Rounds -/

theorem sHalve_val (out : Array (ℕ × ℕ)) : ∀ (ivs : List (ℕ × ℕ)) (i : ℕ),
    (sHalve out i ivs).val = ivs.mapIdx (fun j iv =>
      if iv.1 < iv.2 then
        (if j + i + 1 ≤ (sLookup out ((iv.1 + iv.2) / 2)).val then (iv.1, (iv.1 + iv.2) / 2)
         else ((iv.1 + iv.2) / 2 + 1, iv.2))
      else iv)
  | [], _ => rfl
  | iv :: ivs, i => by
    have hj : ∀ j, j + 1 + i + 1 = j + (i + 1) + 1 := fun j => by omega
    simp only [sHalve, val_bind, val_pure, sHalve_val out ivs (i + 1), List.mapIdx_cons, hj,
      Nat.zero_add]

theorem sRounds_val (τ : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : List ℕ) :
    ∀ (k : ℕ) (ivs : List (ℕ × ℕ)),
      (sRounds τ Q t.toArray k ivs).val = (fRounds τ (oracleVal Q) t k ivs).1
  | 0, _ => rfl
  | k + 1, ivs => by
    simp only [sRounds, fRounds, val_bind, val_lenL, val_toArrayL, sMids_val, List.size_toArray]
    rw [sRounds_val τ Q t k, sMaxima_val τ Q t _ _ _ _ le_rfl, sHalve_val]
    congr 2
    unfold fRound
    have hs : ((fMaxima τ (oracleVal Q) t (fMids ivs) 0 t.length).1.map Prod.fst).Pairwise
        (· < ·) := by rw [fMaxima_fst]; exact fMids_pairwise ivs
    simp only [sLookup_val hs, Nat.add_zero]

/-! ### One piece -/

/-- **The counted fold of one piece computes `fPiece`**, for every oracle and every list `t`. -/
theorem sPiece_val (τ N : ℕ) (Q : ℕ → ℕ → Steps ℕ) (t : List ℕ) :
    (sPiece τ N Q t.toArray).val = (fPiece τ N (oracleVal Q) t).1 := by
  simp only [sPiece, val_bind, val_replicateL, val_mapL, val_filterL, sRounds_val]
  rfl

/-- **The meaning of `sPiece`.** For a window matrix and the step keys `t` of a profile `f`, the
result is the list of step keys of the folded profile. -/
theorem sPiece_spec {τ N : ℕ} {f : ℕ → ℕ} {t : List ℕ} {Q : ℕ → ℕ → Steps ℕ}
    (hQ : KWin N (oracleVal Q)) (hf : StepRep N f t) :
    StepRep N (vecStep τ f (oracleVal Q)) (sPiece τ N Q t.toArray).val := by
  rw [sPiece_val]
  exact fPiece_spec hQ hf

end RangeLIS
