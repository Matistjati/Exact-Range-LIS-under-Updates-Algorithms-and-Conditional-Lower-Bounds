import DynLIS.Algorithm

/-!
# End-to-end correctness (Theorem 10.1)

P18 of PLAN.md for the model in `Algorithm.lean`. **Trusted:** the statements of
`alg_correct` and `phase_phiCalls`. Everything else here is proof.
-/

namespace DynLIS

/-! ### Rule 1a(b), mechanically (AGENT_REVIEW3.md S1) -/

/-- `replay` writes only `arr`. -/
theorem replay_s (s : State) (x : ℕ) (new : Option ℤ) :
    (replay s x new).s = { s with arr := s.arr.set x new } := rfl

/-- `wave` changes no state. -/
theorem wave_s (r : Replayed) : (wave r).s = r.s := rfl

/-- `apply` writes only `tails` and `count`. -/
theorem apply_fields (w : Waved) :
    (apply w).1.b = w.s.b ∧ (apply w).1.arr = w.s.arr ∧ (apply w).1.W = w.s.W :=
  ⟨rfl, rfl, rfl⟩

/-! ### Bookkeeping -/

theorem blk_length_le (s : State) (k : ℕ) : (blk s k).length ≤ s.b := by
  unfold blk vals
  exact (List.length_filterMap_le _ _).trans (List.length_take_le _ _)

theorem phiFold_eq_aux (l : List ℤ) : ∀ (T : Finset ℤ) (c : ℕ),
    l.foldl (fun p z => (phi z p.1, p.2 + 1)) (T, c) =
      (l.foldl (fun T z => phi z T) T, c + l.length) := by
  induction l with
  | nil => intro T c; rfl
  | cons z l ih =>
    intro T c
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [Prod.mk.injEq, true_and]
    omega

theorem phiFold_eq (l : List ℤ) (T : Finset ℤ) :
    phiFold l T = (l.foldl (fun T z => phi z T) T, l.length) := by
  rw [phiFold, phiFold_eq_aux]
  simp

theorem le_numBlocks_mul (n b : ℕ) (hb : 0 < b) : n ≤ (n + b - 1) / b * b := by
  have h1 := Nat.div_add_mod (n + b - 1) b
  have h2 := Nat.mod_lt (n + b - 1) hb
  have : b * ((n + b - 1) / b) = (n + b - 1) / b * b := Nat.mul_comm _ _
  omega

theorem div_add_one_le_numBlocks {n b x : ℕ} (hb : 0 < b) (hx : x < n) :
    x / b + 1 ≤ (n + b - 1) / b := by
  have : x / b + 1 = (x + b) / b := by rw [Nat.add_div_right x hb]
  rw [this]
  exact Nat.div_le_div_right (by omega)

theorem lt_div_add_one_mul (x b : ℕ) (hb : 0 < b) : x < (x / b + 1) * b := by
  have h1 := Nat.div_add_mod x b
  have h2 := Nat.mod_lt x hb
  have : (x / b + 1) * b = b * (x / b) + b := by ring
  omega

theorem patience_append (L M : List ℤ) :
    patience (L ++ M) = M.foldl (fun T z => phi z T) (patience L) := by
  simp [patience, List.foldl_append]

theorem vals_map_some (l : List ℤ) : vals (l.map some) = l := by
  simp [vals, List.filterMap_map]

/-! ### The invariant -/

/-- The invariant between updates and between the two phases of an update. -/
structure Inv (s : State) : Prop where
  hb : 0 < s.b
  len : s.tails.length = numBlocks s + 1
  tails : ∀ k ≤ numBlocks s, s.tails.getD k ∅ = patience (vals (s.arr.take (k * s.b)))
  hW : ∀ v ∈ vals s.arr, v ∈ s.W
  count : s.count = (s.tails.getD (numBlocks s) ∅).card

theorem report_eq_lis {s : State} (h : Inv s) : report s = lis (vals s.arr) := by
  unfold report
  rw [h.count, h.tails _ le_rfl, lis_eq_card_patience, List.take_of_length_le]
  exact le_numBlocks_mul _ _ h.hb

theorem inv_init (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) : Inv (init A₀ b) := by
  refine ⟨hb, by simp [init, numBlocks], ?_, ?_, rfl⟩
  · intro k hk
    simp only [init, numBlocks, List.length_map] at hk ⊢
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
    simp
  · intro v hv
    simp only [init, vals_map_some] at hv ⊢
    exact List.mem_toFinset.2 hv

theorem phase_phiCalls' (s : State) (x : ℕ) (o : Option ℤ) : (phase s x o).2 ≤ s.b := by
  simp only [phase, apply, wave, replay, phiFold_eq]
  exact blk_length_le _ _

/-! ### The two arrays of a phase -/

/-- Tails set of prefix `n` of the array with position `x` present (`= y`). -/
def tHi (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) : Finset ℤ := patience (vals ((a.set x (some y)).take n))

/-- Tails set of prefix `n` of the array with position `x` absent. -/
def tLo (a : Arr) (x : ℕ) (n : ℕ) : Finset ℤ := patience (vals ((a.set x none).take n))

theorem loOf_lt {s : State} {w : ℤ} (hw : w ∈ s.W) : loOf s < w := by
  unfold loOf
  simp only [show s.W.Nonempty from ⟨w, hw⟩, ↓reduceDIte]
  have := Finset.min'_le s.W w hw
  omega

theorem lt_vtopOf {s : State} {w : ℤ} (hw : w ∈ s.W) : w < vtopOf s := by
  unfold vtopOf
  simp only [show s.W.Nonempty from ⟨w, hw⟩, ↓reduceDIte]
  have := Finset.le_max' s.W w hw
  omega

theorem mem_vals_set_none {a : Arr} {x : ℕ} {v : ℤ} (h : v ∈ vals (a.set x none)) :
    v ∈ vals a := by
  simp only [vals, List.mem_filterMap, id_eq, exists_eq_right] at h ⊢
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact h
  · cases h

theorem profile_tHi (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) (v : ℤ) :
    profile (vals ((a.set x (some y)).take n)) v = ((tHi a x y n).filter (· ≤ v)).card :=
  profile_eq_card_patience _ _

theorem profile_tLo (a : Arr) (x : ℕ) (n : ℕ) (v : ℤ) :
    profile (vals ((a.set x none).take n)) v = ((tLo a x n).filter (· ≤ v)).card :=
  profile_eq_card_patience _ _

/-- Cor 7.6 for tails sets: once the two prefixes agree after the touched block, they
agree at every later block boundary. -/
theorem tHi_eq_tLo_of_le (a : Arr) (x : ℕ) (y : ℤ) (b k j : ℕ) (hx : x < k * b) (hkj : k ≤ j)
    (h : tHi a x y (k * b) = tLo a x (k * b)) : tHi a x y (j * b) = tLo a x (j * b) := by
  apply patience_eq_of_profile_eq
  apply early_exit a x y b k j hx hkj
  intro v
  rw [profile_tHi, profile_tLo, h]

/-! ### One step of the wave is one `search` -/

theorem search_step (s1 : State) (a : Arr) (x : ℕ) (y : ℤ) (del : Bool) (k : ℕ)
    (hx : x < (k - 1) * s1.b) (hk : 1 ≤ k)
    (harr : s1.arr = if del then a.set x none else a.set x (some y))
    (htails : s1.tails.getD (k - 1) ∅ =
      if del then tHi a x y ((k - 1) * s1.b) else tLo a x ((k - 1) * s1.b))
    (hWhi : ∀ v ∈ vals (a.set x (some y)), v ∈ s1.W)
    (hWlo : ∀ v ∈ vals (a.set x none), v ∈ s1.W)
    (α : ℤ) (β : WithTop ℤ)
    (hpair : RelPair (tHi a x y ((k - 1) * s1.b)) (tLo a x ((k - 1) * s1.b)) α β) :
    (tHi a x y (k * s1.b) = tLo a x (k * s1.b) ∧
      search (predL (waveProfile s1 del k α β) (winZ (blk s1 k)) (loOf s1) α)
        (predR (waveProfile s1 del k α β) (winZ (blk s1 k)) (loOf s1) β)
        (loOf s1) (vtopOf s1) s1.W = none) ∨
    (∃ α' β', RelPair (tHi a x y (k * s1.b)) (tLo a x (k * s1.b)) α' β' ∧
      search (predL (waveProfile s1 del k α β) (winZ (blk s1 k)) (loOf s1) α)
        (predR (waveProfile s1 del k α β) (winZ (blk s1 k)) (loOf s1) β)
        (loOf s1) (vtopOf s1) s1.W = some (α', β')) := by
  set b := s1.b with hbdef
  set n := (k - 1) * b with hn
  set preHi := vals ((a.set x (some y)).take n) with hpreHi
  set preLo := vals ((a.set x none).take n) with hpreLo
  set B := blk s1 k with hB
  set lo := loOf s1 with hlo
  -- the block is the same in both arrays
  have hdrop : ∀ o : Option ℤ, (a.set x o).drop n = a.drop n := fun o => drop_set_of_lt a x n o hx
  have hBeq : ∀ o : Option ℤ, B = vals (((a.set x o).drop n).take b) := by
    intro o
    rw [hB, blk, harr, hdrop]
    split_ifs <;> rw [hdrop]
  have hk1 : k * b = (k - 1 + 1) * b := by rw [Nat.sub_add_cancel hk]
  have hHiK : vals ((a.set x (some y)).take (k * b)) = preHi ++ B := by
    rw [hk1, vals_take_succ_mul, hBeq (some y)]
  have hLoK : vals ((a.set x none).take (k * b)) = preLo ++ B := by
    rw [hk1, vals_take_succ_mul, hBeq none]
  -- the profiles before block `k` differ by `1_{[α,β)}`
  have hD : ∀ u, (profile preHi u : ℤ) = profile preLo u + ind α β u := by
    intro u
    rw [profile_tHi, profile_tLo, card_filter_of_relPair hpair u]
    simp only [ind]
    push_cast
    split_ifs <;> simp
  -- the model's profile is `g_hi`
  have hprof : waveProfile s1 del k α β = fun u => (profile preHi u : ℤ) := by
    funext u
    unfold waveProfile stored
    rw [htails]
    cases del with
    | true =>
      simp only [↓reduceIte]
      rw [hpreHi, profile_tHi]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hD u, hpreLo, profile_tLo]
  rw [hprof]
  -- values are above `lo`
  have hloHi : ∀ v ∈ vals (a.set x (some y)), lo < v := fun v hv => loOf_lt (hWhi v hv)
  have hloLo : ∀ v ∈ vals (a.set x none), lo < v := fun v hv => loOf_lt (hWlo v hv)
  have hvalsB : ∀ v ∈ B, v ∈ vals (a.set x none) := by
    intro v hv
    rw [hBeq none] at hv
    exact ((List.take_sublist _ _).trans (List.drop_sublist _ _) |>.filterMap id).subset hv
  have hlo3 : ∀ v ∈ preHi ++ preLo ++ B, lo < v := by
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hloHi v (mem_vals_of_mem_take hv)
    · exact hloLo v (mem_vals_of_mem_take hv)
    · exact hloLo v (hvalsB v hv)
  have hmono := mongeTri_winZ B
  have hP : ∀ v v', lo ≤ v → v ≤ v' → predL (fun u => (profile preHi u : ℤ)) (winZ B) lo α v →
      predL (fun u => (profile preHi u : ℤ)) (winZ B) lo α v' :=
    fun v v' hv hvv' h => predL_mono _ _ hmono lo α v v' hv hvv' h
  have hQ : ∀ v v', lo ≤ v → v ≤ v' → predR (fun u => (profile preHi u : ℤ)) (winZ B) lo β v' →
      predR (fun u => (profile preHi u : ℤ)) (winZ B) lo β v :=
    fun v v' hv hvv' h => predR_anti _ _ hmono lo β v v' hv hvv' h
  have hloc := fun v hv => locate_preds preHi preLo B lo hlo3 α β hD v hv
  have hW : ∀ w ∈ s1.W, w < vtopOf s1 := fun w hw => lt_vtopOf hw
  rcases (interval_lemma a x y (k * b) : Rel1 (tHi a x y (k * b)) (tLo a x (k * b))) with
    heq | ⟨α', β', hrel⟩
  · -- `D_k = ∅`
    left
    refine ⟨heq, ?_⟩
    have := search_spec _ _ lo (vtopOf s1) hP hQ s1.W hW lo (lo : WithTop ℤ) le_rfl
      (fun v hv => by
        rw [← hloc v hv, ← hHiK, ← hLoK, profile_tHi, profile_tLo]
        change ¬ _ ↔ _
        rw [show tHi a x y (k * b) = tLo a x (k * b) from heq]
        simp only [not_true_eq_false, false_iff, not_and, not_lt, WithTop.coe_le_coe]
        intro _
        exact hv)
      (fun h => absurd h (lt_irrefl _)) (fun t ht hlt => by
        rw [WithTop.coe_inj] at ht
        omega)
    rw [this]
    simp
  · -- `D_k = [α', β')`
    right
    refine ⟨α', β', hrel, ?_⟩
    have hrel' : RelPair (tHi a x y (k * b)) (tLo a x (k * b)) α' β' := hrel
    obtain ⟨hcα, hcβ⟩ := candidate_values a x y (k * b) α' β' hrel
    have hαW : α' ∈ s1.W := hcα.elim (hWhi α') (hWlo α')
    have := search_spec _ _ lo (vtopOf s1) hP hQ s1.W hW α' β' (loOf_lt hαW).le
      (fun v hv => by
        rw [← hloc v hv, ← hHiK, ← hLoK, profile_tHi, profile_tLo,
          card_filter_of_relPair hrel' v]
        split_ifs with h
        · simp [h]
        · simp [h])
      (fun _ => hαW)
      (fun t ht _ => by
        rcases hcβ with h | ⟨t', ht', h⟩
        · rw [h] at ht
          exact absurd ht WithTop.top_ne_coe
        · rw [ht', WithTop.coe_inj] at ht
          subst ht
          exact h.elim (hWhi t') (hWlo t'))
    rw [this]
    simp only [hrel.2.1, ↓reduceIte]

/-! ### Applying the recorded changes -/

def applyRecs (del : Bool) (recs : List (ℕ × ℤ × WithTop ℤ)) (ts : List (Finset ℤ)) :
    List (Finset ℤ) :=
  recs.foldl (fun ts r => ts.modify r.1 (changeSet del r.2.1 r.2.2)) ts

theorem getD_modify (l : List (Finset ℤ)) (i j : ℕ) (f : Finset ℤ → Finset ℤ)
    (hj : j < l.length) :
    (l.modify i f).getD j ∅ = if i = j then f (l.getD j ∅) else l.getD j ∅ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  split_ifs <;> simp

/-- `changeSet` turns the stored side of a pair into the other side. -/
theorem changeSet_spec (del : Bool) {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ}
    (h : RelPair Th T α β) :
    changeSet del α β (if del then Th else T) = if del then T else Th := by
  have e := eq_of_relPair h
  cases del with
  | true =>
    induction β using WithTop.recTopCoe with
    | top => exact (e.1 rfl).symm
    | coe t => exact (e.2 t rfl).symm
  | false =>
    obtain ⟨-, -, -, hTh⟩ := h
    induction β using WithTop.recTopCoe with
    | top =>
      simp only [changeSet, Bool.false_eq_true, ↓reduceIte, hTh, filter_ne_top]
    | coe t =>
      simp only [changeSet, Bool.false_eq_true, ↓reduceIte, hTh, filter_ne_coe]

/-- The stored side (`old`) and the written side (`new`) of a phase. -/
def oldT (del : Bool) (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) : Finset ℤ :=
  if del then tHi a x y n else tLo a x n

def newT (del : Bool) (a : Arr) (x : ℕ) (y : ℤ) (n : ℕ) : Finset ℤ :=
  if del then tLo a x n else tHi a x y n

theorem oldT_eq_newT {del : Bool} {a : Arr} {x : ℕ} {y : ℤ} {n : ℕ}
    (h : tHi a x y n = tLo a x n) : oldT del a x y n = newT del a x y n := by
  cases del <;> simp [oldT, newT, h]

/-- The wave from block `k` on, followed by `apply`, writes the new tails sets of blocks
`k..K` and leaves blocks `< k` alone (induction along the wave). -/
theorem wave_apply (s1 : State) (a : Arr) (x : ℕ) (y : ℤ) (del : Bool)
    (harr : s1.arr = if del then a.set x none else a.set x (some y))
    (hWhi : ∀ v ∈ vals (a.set x (some y)), v ∈ s1.W)
    (hWlo : ∀ v ∈ vals (a.set x none), v ∈ s1.W)
    (hstored : ∀ j ≤ numBlocks s1, s1.tails.getD j ∅ = oldT del a x y (j * s1.b)) :
    ∀ (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ) (ts : List (Finset ℤ)),
      x < (k - 1) * s1.b → 1 ≤ k → numBlocks s1 + 1 ≤ fuel + k →
      RelPair (tHi a x y ((k - 1) * s1.b)) (tLo a x ((k - 1) * s1.b)) α β →
      ts.length = numBlocks s1 + 1 →
      (∀ j, k ≤ j → j ≤ numBlocks s1 → ts.getD j ∅ = oldT del a x y (j * s1.b)) →
      (applyRecs del (waveFrom s1 del fuel k α β) ts).length = numBlocks s1 + 1 ∧
      (∀ j < k, (applyRecs del (waveFrom s1 del fuel k α β) ts).getD j ∅ = ts.getD j ∅) ∧
      (∀ j, k ≤ j → j ≤ numBlocks s1 →
        (applyRecs del (waveFrom s1 del fuel k α β) ts).getD j ∅ = newT del a x y (j * s1.b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k α β ts _ _ hfuel _ hlen _
    simp only [waveFrom, applyRecs, List.foldl_nil]
    exact ⟨hlen, fun _ _ => trivial, fun j hj hjK => by omega⟩
  | succ fuel ih =>
    intro k α β ts hx hk hfuel hpair hlen hts
    by_cases hK : numBlocks s1 < k
    · simp only [waveFrom, hK, ↓reduceIte, applyRecs, List.foldl_nil]
      exact ⟨hlen, fun _ _ => trivial, fun j hj hjK => by omega⟩
    · have htails : s1.tails.getD (k - 1) ∅ = if del then tHi a x y ((k - 1) * s1.b)
          else tLo a x ((k - 1) * s1.b) := hstored (k - 1) (by omega)
      rcases search_step s1 a x y del k hx hk harr htails hWhi hWlo α β hpair with
        ⟨heq, hnone⟩ | ⟨α', β', hrel, hsome⟩
      · simp only [waveFrom, hK, ↓reduceIte, hnone, applyRecs, List.foldl_nil]
        refine ⟨hlen, fun _ _ => trivial, fun j hj hjK => ?_⟩
        rw [hts j hj hjK]
        apply oldT_eq_newT
        exact tHi_eq_tLo_of_le a x y s1.b k j
          (lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by omega))) hj heq
      · simp only [waveFrom, hK, ↓reduceIte, hsome]
        set ts1 := ts.modify k (changeSet del α' β') with hts1
        have hlen1 : ts1.length = numBlocks s1 + 1 := by rw [hts1, List.length_modify, hlen]
        have hts1k : ts1.getD k ∅ = newT del a x y (k * s1.b) := by
          rw [hts1, getD_modify _ _ _ _ (by omega)]
          split_ifs with h
          · rw [hts k le_rfl (by omega)]
            exact changeSet_spec del hrel
          · exact absurd rfl h
        have hts1j : ∀ j, j ≠ k → j < ts.length → ts1.getD j ∅ = ts.getD j ∅ := by
          intro j hj hjl
          rw [hts1, getD_modify _ _ _ _ hjl]
          split_ifs with h
          · exact absurd h.symm hj
          · rfl
        have hx' : x < (k + 1 - 1) * s1.b := by
          have := lt_of_lt_of_le hx (Nat.mul_le_mul_right s1.b (show k - 1 ≤ k by omega))
          simpa using this
        have hrel'' : RelPair (tHi a x y ((k + 1 - 1) * s1.b)) (tLo a x ((k + 1 - 1) * s1.b))
            α' β' := by simpa using hrel
        have key := ih (k + 1) α' β' ts1 hx' (by omega) (by omega) hrel'' hlen1
          (fun j hj hjK => by rw [hts1j j (by omega) (by omega), hts j (by omega) hjK])
        have e : applyRecs del ((k, α', β') :: waveFrom s1 del fuel (k + 1) α' β') ts =
            applyRecs del (waveFrom s1 del fuel (k + 1) α' β') ts1 := rfl
        rw [e]
        refine ⟨key.1, fun j hj => ?_, fun j hj hjK => ?_⟩
        · rw [key.2.1 j (by omega), hts1j j (by omega) (by omega)]
        · rcases eq_or_lt_of_le hj with hjk | hj'
          · rw [← hjk, key.2.1 k (by omega), hts1k]
          · exact key.2.2 j hj' hjK

/-! ### One phase preserves the invariant -/

theorem mem_vals_set_some {a : Arr} {x : ℕ} {y v : ℤ} (h : v ∈ vals (a.set x (some y))) :
    v ∈ vals a ∨ v = y := by
  simp only [vals, List.mem_filterMap, id_eq, exists_eq_right] at h ⊢
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr (Option.some_inj.1 h)

theorem tHi_eq_tLo_of_le_x (a : Arr) (x : ℕ) (y : ℤ) {n : ℕ} (hn : n ≤ x) :
    tHi a x y n = tLo a x n := by
  unfold tHi tLo
  rw [List.take_set_of_le hn, List.take_set_of_le hn]

theorem sdiff_min_of_relPair {Th T : Finset ℤ} {α : ℤ} {β : WithTop ℤ} (h : RelPair Th T α β) :
    (Th \ T).min = (α : WithTop ℤ) ∧ (T \ Th).min = β := by
  obtain ⟨hα, hαβ, hβ, hTh⟩ := h
  constructor
  · have : Th \ T = {α} := by
      ext t
      simp only [Finset.mem_sdiff, Finset.mem_singleton, hTh, Finset.mem_insert,
        Finset.mem_filter]
      constructor
      · rintro ⟨h1 | ⟨h1, -⟩, h2⟩
        · exact h1
        · exact absurd h1 h2
      · rintro rfl
        exact ⟨Or.inl rfl, hα⟩
    rw [this, Finset.min_singleton]
  · induction β using WithTop.recTopCoe with
    | top =>
      have : T \ Th = ∅ := by
        rw [hTh, filter_ne_top]
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and,
          not_or, not_not]
        tauto
      rw [this, Finset.min_empty]
    | coe t =>
      have htT := hβ t rfl
      have : T \ Th = {t} := by
        rw [hTh, filter_ne_coe]
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hn⟩
          by_contra hut
          exact hn (Or.inr ⟨hut, hu⟩)
        · rintro rfl
          refine ⟨htT, ?_⟩
          rintro (h | ⟨h, -⟩)
          · exact hα (h ▸ htT)
          · exact h rfl
      rw [this, Finset.min_singleton]

/-- The state with position `x` already written (as `replay` produces it). -/
abbrev setArr (s : State) (x : ℕ) (new : Option ℤ) : State := { s with arr := s.arr.set x new }

/-- One phase, with the direction `del` as a variable: the stored tails sets are those of
`old` (`a.set x (some y)` if `del`, else `a.set x none`) and the phase writes those of
`new`. -/
theorem phase_spec_aux (s : State) (x : ℕ) (new : Option ℤ) (y : ℤ) (del : Bool)
    (hinv : Inv s) (hx : x < s.arr.length) (hdel : new.isNone = del)
    (hnew : s.arr.set x new = if del then s.arr.set x none else s.arr.set x (some y))
    (hold : ∀ n, patience (vals (s.arr.take n)) = oldT del s.arr x y n)
    (hWhi : ∀ v ∈ vals (s.arr.set x (some y)), v ∈ s.W)
    (hWlo : ∀ v ∈ vals (s.arr.set x none), v ∈ s.W) :
    Inv (phase s x new).1 ∧ (phase s x new).1.arr = s.arr.set x new ∧
      (phase s x new).1.W = s.W := by
  have hb := hinv.hb
  have hq0 := Nat.zero_le (x / s.b)
  have hstored : ∀ j ≤ numBlocks s, s.tails.getD j ∅ = oldT del s.arr x y (j * s.b) :=
    fun j hj => by rw [hinv.tails j hj, hold]
  -- block arithmetic
  have hk₀K : x / s.b + 1 ≤ numBlocks s := div_add_one_le_numBlocks hb hx
  have hxk₀ : x < (x / s.b + 1) * s.b := lt_div_add_one_mul x s.b hb
  have hprev : (x / s.b + 1 - 1) * s.b ≤ x := by
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_le_self x s.b
  -- the replayed and the stored `T_{k₀}`
  have hTnew : (blk (setArr s x new) (x / s.b + 1)).foldl (fun T z => phi z T)
      (s.tails.getD (x / s.b + 1 - 1) ∅) = newT del s.arr x y ((x / s.b + 1) * s.b) := by
    rw [hinv.tails _ (le_trans (Nat.sub_le _ 1) hk₀K), ← List.take_set_of_le (a := new) hprev,
      ← patience_append]
    have h2 : vals ((s.arr.set x new).take ((x / s.b + 1 - 1) * s.b)) ++
        blk (setArr s x new) (x / s.b + 1) =
        vals ((s.arr.set x new).take ((x / s.b + 1 - 1 + 1) * s.b)) := by
      rw [vals_take_succ_mul]
      rfl
    rw [h2, Nat.sub_add_cancel (Nat.le_add_left 1 _), hnew]
    cases del <;> rfl
  have hTold : s.tails.getD (x / s.b + 1) ∅ = oldT del s.arr x y ((x / s.b + 1) * s.b) :=
    hstored _ hk₀K
  -- blocks before `k₀` are unchanged and already correct
  have hbefore : ∀ j < x / s.b + 1, oldT del s.arr x y (j * s.b) = newT del s.arr x y (j * s.b) :=
    fun j hj => oldT_eq_newT (tHi_eq_tLo_of_le_x s.arr x y
      ((Nat.mul_le_mul_right s.b (show j ≤ x / s.b + 1 - 1 by omega)).trans hprev))
  have hK1 : numBlocks (setArr s x new) = numBlocks s := by
    simp [numBlocks]
  have hstored1 : ∀ j ≤ numBlocks (setArr s x new),
      (setArr s x new).tails.getD j ∅ =
        oldT del s.arr x y (j * (setArr s x new).b) := by
    rw [hK1]
    exact hstored
  -- the final state is good as soon as its tails sets are the new ones
  have hfinal : ∀ ts : List (Finset ℤ), ts.length = numBlocks s + 1 →
      (∀ j ≤ numBlocks s, ts.getD j ∅ = newT del s.arr x y (j * s.b)) →
      Inv ({ setArr s x new with
        tails := ts, count := (ts.getD (numBlocks (setArr s x new)) ∅).card }) := by
    intro ts hlen hts
    refine ⟨hb, ?_, ?_, ?_, rfl⟩
    · change ts.length = numBlocks (setArr s x new) + 1
      rw [hK1]
      exact hlen
    · intro j hj
      change j ≤ numBlocks (setArr s x new) at hj
      rw [hK1] at hj
      change ts.getD j ∅ = patience (vals ((s.arr.set x new).take (j * s.b)))
      rw [hts j hj, hnew]
      cases del <;> rfl
    · intro v hv
      change v ∈ vals (s.arr.set x new) at hv
      rw [hnew] at hv
      cases del
      · exact hWhi v hv
      · exact hWlo v hv
  have hphase : phase s x new = apply (wave (replay s x new)) := rfl
  rw [hphase]
  rcases (interval_lemma s.arr x y ((x / s.b + 1) * s.b)) with heq | ⟨α, β, hrel⟩
  · -- `T_{k₀}` unchanged: nothing to write
    have heq' : tHi s.arr x y ((x / s.b + 1) * s.b) = tLo s.arr x ((x / s.b + 1) * s.b) := heq
    have hpair : (replay s x new).pair = none := by
      simp only [replay, hdel, phiFold_eq]
      rw [hTold, hTnew]
      cases del <;> simp [oldT, newT, heq']
    simp only [wave, hpair]
    refine ⟨?_, rfl, rfl⟩
    apply hfinal s.tails hinv.len
    intro j hj
    rw [hstored j hj]
    by_cases hjk : j < x / s.b + 1
    · exact hbefore j hjk
    · exact oldT_eq_newT (tHi_eq_tLo_of_le s.arr x y s.b _ j hxk₀ (by omega) heq')
  · -- the pair at `k₀`, then the wave
    have hrel' : RelPair (tHi s.arr x y ((x / s.b + 1) * s.b)) (tLo s.arr x ((x / s.b + 1) * s.b))
      α β := hrel
    obtain ⟨hmin1, hmin2⟩ := sdiff_min_of_relPair hrel'
    have hpair : (replay s x new).pair = some (α, β) := by
      simp only [replay, hdel, phiFold_eq]
      rw [hTold, hTnew]
      cases del
      · simp only [newT, oldT, Bool.false_eq_true, ↓reduceIte, hmin1, hmin2]
      · simp only [newT, oldT, ↓reduceIte, hmin1, hmin2]
    simp only [wave, hpair]
    set ts1 := s.tails.modify (x / s.b + 1) (changeSet del α β) with hts1
    have hlen1 : ts1.length = numBlocks s + 1 := by rw [hts1, List.length_modify, hinv.len]
    have hts1k : ts1.getD (x / s.b + 1) ∅ = newT del s.arr x y ((x / s.b + 1) * s.b) := by
      rw [hts1, getD_modify _ _ _ _ (by rw [hinv.len]; omega)]
      split_ifs with h
      · rw [hTold]
        exact changeSet_spec del hrel'
      · exact absurd rfl h
    have hts1j : ∀ j, j ≠ x / s.b + 1 → j ≤ numBlocks s → ts1.getD j ∅ = s.tails.getD j ∅ := by
      intro j hj hjK
      rw [hts1, getD_modify _ _ _ _ (by rw [hinv.len]; omega)]
      split_ifs with h
      · exact absurd h.symm hj
      · rfl
    have harr1 : (setArr s x new).arr =
        if del then s.arr.set x none else s.arr.set x (some y) := hnew
    have key := wave_apply (setArr s x new) s.arr x y del harr1 hWhi hWlo
      hstored1 (numBlocks (setArr s x new)) (x / s.b + 1 + 1) α β ts1
      (by simpa using hxk₀) (Nat.le_add_left 1 _) (by omega) (by simpa using hrel')
      (by rw [hK1]; exact hlen1)
      (fun j hj hjK => by
        rw [hK1] at hjK
        rw [hts1j j (by omega) hjK, hstored j hjK])
    have hrd : (replay s x new).del = del := hdel
    rw [hrd]
    refine ⟨?_, rfl, rfl⟩
    refine hfinal (applyRecs del (waveFrom (setArr s x new) del (numBlocks (setArr s x new))
      (x / s.b + 1 + 1) α β) ts1) (by rw [← hK1]; exact key.1) ?_
    intro j hj
    by_cases hjk : j < x / s.b + 1
    · rw [key.2.1 j (by omega), hts1j j (by omega) hj, hstored j hj]
      exact hbefore j hjk
    · rcases eq_or_lt_of_le (not_lt.1 hjk) with hjk' | hjk'
      · rw [← hjk', key.2.1 _ (by omega), hts1k]
      · exact key.2.2 j hjk' (by rw [hK1]; exact hj)

/-! ### Updates and runs -/

theorem inv_insertW {s : State} (h : Inv s) (y : ℤ) : Inv { s with W := insert y s.W } :=
  ⟨h.hb, h.len, h.tails, fun v hv => Finset.mem_insert_of_mem (h.hW v hv), h.count⟩

theorem update_spec (s : State) (x : ℕ) (y : ℤ) (hinv : Inv s) (hpres : ∀ o ∈ s.arr, o ≠ none) :
    Inv (update s x y) ∧ (update s x y).arr = assign s.arr x y ∧
      ∀ o ∈ (update s x y).arr, o ≠ none := by
  unfold update
  split_ifs with hx
  · set s0 : State := { s with W := insert y s.W } with hs0
    have hinv0 : Inv s0 := inv_insertW hinv y
    obtain ⟨y0, hy0⟩ : ∃ y0, s.arr[x]? = some (some y0) := by
      rw [List.getElem?_eq_getElem hx]
      have := hpres _ (List.getElem_mem hx)
      obtain ⟨y0, h⟩ := Option.ne_none_iff_exists'.1 this
      exact ⟨y0, by rw [h]⟩
    have hself : s.arr.set x (some y0) = s.arr := by
      have : s.arr[x] = some y0 := by
        rw [List.getElem?_eq_getElem hx] at hy0
        exact Option.some_inj.1 hy0
      rw [← this, List.set_getElem_self]
    -- phase (i): position `x` becomes absent
    obtain ⟨hinv1, harr1, hW1⟩ := phase_spec_aux s0 x none y0 true hinv0 hx rfl (by simp)
      (fun n => by simp [oldT, tHi, hs0, hself])
      (fun v hv => by
        rw [hs0, hself] at hv
        exact hinv0.hW v hv)
      (fun v hv => hinv0.hW v (mem_vals_set_none hv))
    set s1 := (phase s0 x none).1 with hs1
    have hx1 : x < s1.arr.length := by rw [harr1]; simpa using hx
    -- phase (ii): position `x` becomes `y`
    obtain ⟨hinv2, harr2, -⟩ := phase_spec_aux s1 x (some y) y false hinv1 hx1 rfl (by simp)
      (fun n => by simp [oldT, tLo, harr1, List.set_set])
      (fun v hv => by
        rcases mem_vals_set_some hv with h | rfl
        · exact hinv1.hW v h
        · rw [hW1]
          exact Finset.mem_insert_self _ _)
      (fun v hv => by
        rw [harr1, List.set_set] at hv
        rw [← harr1] at hv
        exact hinv1.hW v hv)
    refine ⟨⟨hinv2.hb, hinv2.len, hinv2.tails, fun v hv => List.mem_toFinset.2 hv,
      hinv2.count⟩, ?_, ?_⟩
    · change (phase s1 x (some y)).1.arr = _
      rw [harr2, harr1, List.set_set]
      rfl
    · change ∀ o ∈ (phase s1 x (some y)).1.arr, o ≠ none
      rw [harr2, harr1, List.set_set]
      intro o ho
      rcases List.mem_or_eq_of_mem_set ho with h | rfl
      · exact hpres o h
      · simp
  · refine ⟨hinv, ?_, hpres⟩
    simp [assign, List.set_eq_of_length_le (Nat.le_of_not_lt hx)]

theorem run_spec (ops : List (ℕ × ℤ)) : ∀ s : State, Inv s → (∀ o ∈ s.arr, o ≠ none) →
    Inv (run s ops) ∧ (run s ops).arr = applyOps s.arr ops := by
  induction ops with
  | nil => exact fun s h _ => ⟨h, rfl⟩
  | cons o ops ih =>
    intro s h hp
    obtain ⟨h1, h2, h3⟩ := update_spec s o.1 o.2 h hp
    obtain ⟨h4, h5⟩ := ih (update s o.1 o.2) h1 h3
    exact ⟨h4, by rw [show run s (o :: ops) = run (update s o.1 o.2) ops from rfl, h5, h2]; rfl⟩

/-! ### P18 -/

/-- **P18** (Theorem 10.1). After any sequence of point assignments the model reports the
LIS of the current array. -/
theorem alg_correct (A₀ : List ℤ) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × ℤ)) :
    report (run (init A₀ b) ops) = lis (vals (applyOps (A₀.map some) ops)) := by
  obtain ⟨h1, h2⟩ := run_spec ops (init A₀ b) (inv_init A₀ b hb) (fun o ho => by
    simp only [init, List.mem_map] at ho
    obtain ⟨_, _, rfl⟩ := ho
    simp)
  rw [report_eq_lis h1, h2]
  rfl

/-- Backstop for model honesty (CLAUDE.md rule 1a(c)): one phase replays one block. -/
theorem phase_phiCalls (s : State) (x : ℕ) (o : Option ℤ) : (phase s x o).2 ≤ 2 * s.b :=
  (phase_phiCalls' s x o).trans (by omega)

end DynLIS
