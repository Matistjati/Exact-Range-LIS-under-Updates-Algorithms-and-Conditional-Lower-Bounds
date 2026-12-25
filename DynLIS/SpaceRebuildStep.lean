import DynLIS.SpaceRebuildInv
import DynLIS.SpaceRebuildGhost
import DynLIS.CostC

/-!
# Proof machinery for Lemma G (part 2): one phase and one assignment on the versions

Not trusted. The structure with versions (`VState`, no tails set) is tracked by a **ghost**
`TState` `ts` that exists only in these proofs: `VQ v ts` says `v` has `ts`'s block size,
array and probe trees and its versions hold `ts`'s stored tails sets. `phaseV_spec` moves the
pair along one phase (through `phaseV_eq_phaseC` and the reviewed `phaseC_rs`), the rest
assembles Lemma P.0's assignment with the key tree's bookkeeping.
-/

namespace DynLIS

open _root_.Ordnode

/-- `v` is tracked by the ghost state `ts` (what queries need). -/
structure VQ (v : VState) (ts : TState) : Prop where
  b : v.b = ts.s.b
  arr : v.arr = ts.s.arr
  trees : v.trees = ts.trees
  inv : Inv ts.s
  tree : TreeInv ts
  tt : TTRel v.vers ts.s.tails

/-- What a step does to the counters: `period`, `since`, `rework` unchanged, at most `c` more
nodes allocated. -/
structure VStep (v v' : VState) (c : ℕ) : Prop where
  period : v'.period = v.period
  since : v'.since = v.since
  rework : v'.rework = v.rework
  alloc_le : v'.alloc ≤ v.alloc + c
  peak_le : v'.peak ≤ max v.peak (v.alloc + c)
  alloc_peak : v.alloc ≤ v.peak → v'.alloc ≤ v'.peak

theorem vStep_refl (v : VState) (c : ℕ) : VStep v v c :=
  ⟨rfl, rfl, rfl, Nat.le_add_right _ _, le_max_left _ _, fun h => h⟩

theorem vStep_trans {v v' v'' : VState} {c c' : ℕ} (h : VStep v v' c) (h' : VStep v' v'' c') :
    VStep v v'' (c + c') := by
  refine ⟨h'.period.trans h.period, h'.since.trans h.since, h'.rework.trans h.rework, ?_, ?_,
    fun hp => h'.alloc_peak (h.alloc_peak hp)⟩
  · have := h.alloc_le; have := h'.alloc_le; omega
  · have h1 := h.alloc_le
    have h2 := h.peak_le
    have h3 := h'.peak_le
    simp only [le_max_iff] at h2 h3 ⊢
    omega

theorem vStep_mono {v v' : VState} {c c' : ℕ} (h : VStep v v' c) (hc : c ≤ c') : VStep v v' c' := by
  refine ⟨h.period, h.since, h.rework, h.alloc_le.trans (by omega), ?_, h.alloc_peak⟩
  have h2 := h.peak_le
  simp only [le_max_iff] at h2 ⊢
  omega

/-! ### One phase -/

theorem phaseV_spec (cM cPi : ℕ) (v : VState) (ts : TState) (x : ℕ) (new : Option ℤ) (y : ℤ)
    (del : Bool) (hq : VQ v ts) (hbt : BTRel v.bt ts.s)
    (hW : WKRel (ts.s.arr.length : ℤ) v.wk ts.s.W) (hx : x < ts.s.arr.length)
    (hdel : new.isNone = del)
    (hnew : ts.s.arr.set x new = if del then ts.s.arr.set x none else ts.s.arr.set x (some y))
    (hold : ∀ n, patience (vals (ts.s.arr.take n)) = oldT del ts.s.arr x y n)
    (hWhi : ∀ u ∈ vals (ts.s.arr.set x (some y)), u ∈ ts.s.W)
    (hWlo : ∀ u ∈ vals (ts.s.arr.set x none), u ∈ ts.s.W) :
    VQ (phaseV cM cPi v x new).1 (phaseT ts x new).1 ∧
      BTRel (phaseV cM cPi v x new).1.bt (phaseT ts x new).1.s ∧
      (phaseV cM cPi v x new).1.wk = v.wk ∧
      (phaseT ts x new).1.s.arr = ts.s.arr.set x new ∧
      (phaseT ts x new).1.s.W = ts.s.W ∧
      VStep v (phaseV cM cPi v x new).1 (perPhase ts.s.arr.length (numBlocks ts.s)) ∧
      (size v.wk ≤ ts.s.arr.length + 1 →
        (phaseV cM cPi v x new).2 ≤ phaseBound cM cPi ts.s.arr.length ts.s.b) := by
  obtain ⟨cs, hcs⟩ : ∃ cs : CState, cs = ⟨⟨ts, v.vers⟩, v.wk, v.bt⟩ := ⟨_, rfl⟩
  have hts : cs.rs.ts = ts := by rw [hcs]
  have hc : Carries v cs := by
    rw [hcs]; exact ⟨hq.b, hq.arr, hq.trees, rfl, rfl, rfl⟩
  have hinv : Inv cs.rs.ts.s := hts ▸ hq.inv
  have htree : TreeInv cs.rs.ts := hts ▸ hq.tree
  have htt : TTRel cs.rs.tt cs.rs.ts.s.tails := by rw [hcs]; exact hq.tt
  have hW0 : WKRel (cs.rs.ts.s.arr.length : ℤ) cs.wk cs.rs.ts.s.W := by rw [hcs]; exact hW
  have hbt0 : BTRel cs.bt cs.rs.ts.s := by rw [hcs]; exact hbt
  have hx0 : x < cs.rs.ts.s.arr.length := by rw [hts]; exact hx
  obtain ⟨hcar, hcost⟩ := phaseV_eq_phaseC cM cPi v cs hc x new
  obtain ⟨hal, hpk, hper, hsi, hrw⟩ := phaseV_counters cM cPi v cs hc x new
  obtain ⟨e1, hwk, hbt'⟩ := phaseC_rs cM cPi cs x new hinv htree hx0 htt hW0 hbt0
  have hok : OKState cs.rs := ⟨hinv, htree, htt⟩
  obtain ⟨hok', harr, hW'⟩ := phaseR_ok cs.rs x new y del hok hx0 hdel (by rw [hts]; exact hnew)
    (by rw [hts]; exact hold) (by rw [hts]; exact hWhi) (by rw [hts]; exact hWlo)
  have ets : (phaseR cs.rs x new).1.ts = (phaseT ts x new).1 := by
    rw [phaseR_ts' hok x new hx0, hts]
  have hb1 := hcar.b
  have ha1 := hcar.arr
  have ht1 := hcar.trees
  have hv1 := hcar.vers
  have hbt1 := hcar.bt
  rw [e1, ets] at hb1 ha1 ht1
  rw [e1] at hv1
  refine ⟨⟨hb1, ha1, ht1, ets ▸ hok'.inv, ets ▸ hok'.tree, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv1, ← ets]; exact hok'.tt
  · rw [hbt1, ← ets]; exact hbt'
  · rw [hcar.wk, hwk, hcs]
  · rw [← ets, harr, hts]
  · rw [← ets, hW', hts]
  · -- the counters
    have hWe := waveC_phase cM cs x new hinv htree htt hW0
    obtain ⟨hpw, -⟩ := waveT_recs cs.rs.ts.trees
      (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1
    rw [← hWe] at hpw
    have hlen := length_waveT_recs cs.rs.ts.trees
      (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1
    rw [← hWe] at hlen
    have hK : numBlocks (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil)
        x new).1.s = numBlocks ts.s := by
      rw [← hts]; exact numBlocks_setArr cs.rs.ts.s x new
    rw [hK] at hlen
    have hc' := foldl_gStep_cost
      (replayR cs.rs.ts.s (cs.rs.tt.getD (x / cs.rs.ts.s.b) Ordnode.nil) x new).1.del
      cs.rs.ts.s.arr.length _ cs.rs.tt 0 hpw
      (fun r _ => ⟨(htt.2 r.1).1, tt_size_le hinv htt r.1⟩)
    have hN : cs.rs.ts.s.arr.length = ts.s.arr.length := by rw [hts]
    rw [hN] at hc'
    have hmul := Nat.mul_le_mul_right (2 * (3 * Nat.log 2 (ts.s.arr.length + 1) + 9)) hlen
    have hle : (phaseV cM cPi v x new).1.alloc ≤
        v.alloc + perPhase ts.s.arr.length (numBlocks ts.s) := by
      rw [hal]
      unfold perPhase
      omega
    refine ⟨hper, hsi, hrw, hle, ?_, fun _ => ?_⟩
    · rw [hpk]
      exact max_le_max le_rfl hle
    · rw [hpk]
      exact le_max_right _ _
  · intro hws
    rw [hcost]
    have := phaseC_cost cM cPi cs x new hinv htree htt hW0 (by rw [hcs]; rw [hts] at *; exact hws)
      hbt0
    rw [hts] at this
    exact this

/-! ### The key tree -/

/-- The key of the value in slot `x` (nothing for an absent slot), `n` = array length. -/
def yKey (n x : ℕ) (y : Option ℤ) : Finset ℤ :=
  match y with
  | some w => {w * (n : ℤ) + (x : ℤ)}
  | none => ∅

theorem getD_set_gen (arr : Arr) (x i : ℕ) (y : Option ℤ) (hx : x < arr.length) :
    (arr.set x y).getD i none = if i = x then y else arr.getD i none := by
  by_cases h : i = x
  · subst h; simp [List.getD_eq_getElem?_getD, hx]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h), h, ↓reduceIte]

/-- The keys after any assignment: the old key of the slot leaves, the new one joins. -/
theorem keysOf_set_gen (arr : Arr) (x : ℕ) (y : Option ℤ) (hx : x < arr.length) :
    keysOf (arr.set x y) =
      (keysOf arr \ yKey arr.length x (arr.getD x none)) ∪ yKey arr.length x y := by
  ext k
  simp only [mem_keysOf_iff, List.length_set, getD_set_gen _ _ _ _ hx, Finset.mem_union,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, v, hv, rfl⟩
    split_ifs at hv with h
    · subst h
      right
      rw [hv]
      simp [yKey]
    · left
      refine ⟨⟨i, hi, v, hv, rfl⟩, ?_⟩
      cases ho : arr.getD x none with
      | none => simp [yKey]
      | some z =>
        simp only [yKey, Finset.mem_singleton]
        intro he
        exact h (key_inj hi hx he).2
  · rintro (⟨⟨i, hi, v, hv, rfl⟩, hnot⟩ | hk)
    · have hix : i ≠ x := by
        rintro rfl
        rw [hv] at hnot
        simp [yKey] at hnot
      exact ⟨i, hi, v, by simpa [hix] using hv, rfl⟩
    · cases y with
      | none => simp [yKey] at hk
      | some w =>
        simp only [yKey, Finset.mem_singleton] at hk
        subst hk
        exact ⟨x, hx, w, by simp, rfl⟩

theorem card_yKey_le (n x : ℕ) (y : Option ℤ) : (yKey n x y).card ≤ 1 := by
  cases y <;> simp [yKey]

theorem image_yKey (n x : ℕ) (hx : x < n) (y : Option ℤ) :
    (yKey n x y).image (· / (n : ℤ)) = (match y with
      | some w => {w}
      | none => ∅) := by
  cases y with
  | none => rfl
  | some w =>
    simp only [yKey, Finset.image_singleton]
    rw [key_div n w x hx]

/-- The displaced key leaves: from `keys ∪ yKey y`, erasing `old`'s key unless it is `y`'s. -/
theorem keyLeave_tset {n x : ℕ} (hx : x < n) (K : Finset ℤ) (old y : Option ℤ) :
    (match old with
      | some z => if y = some z then K ∪ yKey n x y else (K ∪ yKey n x y).erase (z * (n : ℤ) + x)
      | none => K ∪ yKey n x y) = (K \ yKey n x old) ∪ yKey n x y := by
  cases old with
  | none => simp [yKey]
  | some z =>
    simp only
    split_ifs with hy
    · subst hy
      ext k
      simp only [yKey, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff]
      tauto
    · have hne : z * (n : ℤ) + x ∉ yKey n x y := by
        cases y with
        | none => simp [yKey]
        | some w =>
          simp only [yKey, Finset.mem_singleton]
          intro he
          exact hy (by rw [(key_inj hx hx he).1])
      ext k
      simp only [yKey, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨hk, h | h⟩
        · exact Or.inl ⟨h, hk⟩
        · exact Or.inr h
      · rintro (⟨h, hk⟩ | h)
        · exact ⟨hk, Or.inl h⟩
        · exact ⟨fun he => hne (he ▸ h), Or.inr h⟩

end DynLIS
