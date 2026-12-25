import RangeLIS.TreeAlgStore
import RangeLIS.NodeTree
import RangeLIS.BulkStoreNode
import RangeLIS.ProductIndexCost

/-!
# One node of a phase: LOCATE and the index of one side

Proofs about `locate` and `mkSide` (`TreeAlgDefs.lean`). `Q` is a counted oracle for the windows of the matrix `Cu`.
* `locate_val`: on the columns `zcols Cc n K`, `locate` returns the thresholds `zoneDs Cc Cu n K` of Theorem Z. The tree
  `seen` holds the numbers of the thresholds found so far (`Seen`); the rank of `b` in it is the number of them `≤ b`.
* `mkSide_val`: from the reported columns with their matches in any order (`IsCols`), `mkSide` returns the index
  `zIdx Cc Cu n K` of `ProductIndexDefs.lean`.
* `locate_cost`, `mkSide_cost`: the steps, for an oracle of cost `cWin · lgn n ^ 2`.
-/

namespace RangeLIS.TreeAlg.Node

open Steps SqrtAlg DynLIS

variable {n K : ℕ} {Cc Cu : ℕ → ℕ → ℕ}

/-! ### Numbers -/

theorem two_le_lgn (n : ℕ) : 2 ≤ lgn n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
  unfold lgn; omega

theorem log_lt_lgn {m n : ℕ} (h : m ≤ n + 2) : Nat.log 2 m + 1 ≤ lgn n :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Lower powers of `lgn n` against the third. -/
theorem lgn_cube (n : ℕ) : 8 ≤ lgn n ^ 3 ∧ 4 * lgn n ≤ lgn n ^ 3 ∧ 2 * lgn n ^ 2 ≤ lgn n ^ 3 := by
  have h := two_le_lgn n
  have h2 : 2 * lgn n ≤ lgn n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ h
  have h3 : 2 * lgn n ^ 2 ≤ lgn n ^ 3 := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ h
  omega

theorem hgt_le_lgn {t : Ordnode ℤ} (h : Ordnode.Valid t) (hs : (tset t).card ≤ n) : hgt t + 1 ≤ 6 * lgn n := by
  have h1 := hgt_le_log h
  rw [size_eq_card h] at h1
  have h2 := log_lt_lgn (m := (tset t).card + 1) (n := n) (by omega)
  have := two_le_lgn n
  omega

theorem searchS_val (P : ℕ → Steps Bool) (lo hi : ℕ) :
    (searchS P lo hi).val = (bsearch (fun i => (P i).val) lo hi).1 :=
  (searchS_spec P lo hi ((Finset.range hi).sup fun i => (P i).cost) (hi - lo)
    (fun _ _ h => Finset.le_sup (f := fun i => (P i).cost) (Finset.mem_range.2 h)) le_rfl).1

/-- A search that ends at `n + 1`. -/
theorem searchS_cost_le (P : ℕ → Steps Bool) (lo c : ℕ) (hc : ∀ i, lo ≤ i → i < n + 1 → (P i).cost ≤ c) :
    (searchS P lo (n + 1)).cost ≤ lgn n * (c + 1) + 1 :=
  (searchS_spec P lo (n + 1) c (n + 1) hc (by omega)).2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (log_lt_lgn (by omega))) 1)

theorem code_le_iff {d i b : ℕ} (hi : i ≤ n + 1) : code (n + 2) d i ≤ code (n + 2) b (n + 1) ↔ d ≤ b := by
  unfold code
  rw [Nat.cast_le]
  constructor
  · intro h
    by_contra hc
    have : (b + 1) * (n + 2) ≤ d * (n + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  · intro h
    have : d * (n + 2) ≤ b * (n + 2) := Nat.mul_le_mul_right _ h
    omega

theorem code_row {M y y' i j : ℕ} (hi : i < M) (hj : j < M) (h : code M y i = code M y' j) : i = j := by
  unfold code at h
  have h1 := congrArg (· % M) (Int.ofNat.inj h)
  simpa [Nat.mul_add_mod', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h1

/-! ### The tree of the thresholds found so far -/

/-- `t` holds the numbers of the thresholds in the list `L`, the `i`-th one as row `i`. -/
structure Seen (n : ℕ) (L : List ℕ) (t : Ordnode ℤ) : Prop where
  valid : Ordnode.Valid t
  card : (tset t).card = L.length
  small : ∀ z ∈ tset t, ∃ y i, i < L.length ∧ z = code (n + 2) y i
  count : ∀ b, ((tset t).filter (· ≤ code (n + 2) b (n + 1))).card = (L.filter (fun d => d ≤ b)).length

theorem Seen.nil (n : ℕ) : Seen n [] .nil :=
  ⟨Ordnode.valid_nil, rfl, by simp [tset_nil], by simp [tset_nil]⟩

theorem Seen.insert {L : List ℕ} {t : Ordnode ℤ} (h : Seen n L t) (hL : L.length ≤ n + 1) (d : ℕ) :
    Seen n (L ++ [d]) (insertS (code (n + 2) d L.length) t).val := by
  have hv : (insertS (code (n + 2) d L.length) t).val = Ordnode.insert (code (n + 2) d L.length) t := by
    rw [insertS_eq, val_ofPair, insertC_fst]
  have hn : code (n + 2) d L.length ∉ tset t := fun hc => by
    obtain ⟨y, i, hi, e⟩ := h.small _ hc
    have := code_row (by omega) (by omega) e
    omega
  rw [hv]
  refine ⟨Ordnode.insert.valid _ h.valid, ?_, ?_, ?_⟩
  · rw [tset_insert h.valid, Finset.card_insert_of_notMem hn, h.card, List.length_append]; rfl
  · intro z hz
    rw [tset_insert h.valid, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact ⟨d, L.length, by simp, rfl⟩
    · obtain ⟨y, i, hi, e⟩ := h.small _ hz
      exact ⟨y, i, by simp; omega, e⟩
  · intro b
    rw [tset_insert h.valid, Finset.filter_insert, List.filter_append, List.length_append, ← h.count b]
    by_cases hd : d ≤ b
    · rw [ite_eq_left ((code_le_iff hL).2 hd),
        Finset.card_insert_of_notMem fun hc => hn (Finset.mem_filter.1 hc).1]
      simp [hd]
    · rw [ite_eq_right fun hc => hd ((code_le_iff hL).1 hc)]
      simp [hd]

/-! ### LOCATE -/

/-- The test of the search in `locate`. -/
def locP (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) (j r : ℕ) (seen : Ordnode ℤ) (b : ℕ) : Steps Bool := do
  let x ← Q K b
  let c ← rankS (code (n + 2) b (n + 1)) seen
  let y ← Q r b
  return decide (x + c < j + 1 + y)

theorem locate_cons (Q : ℕ → ℕ → Steps ℕ) (j r : ℕ) (rs : List ℕ) (seen : Ordnode ℤ) :
    locate n K Q j (r :: rs) seen = (do
      tick
      let d ← searchS (locP n K Q j r seen) r (n + 1)
      let seen' ← insertS (code (n + 2) d j) seen
      let ds ← locate n K Q (j + 1) rs seen'
      return d :: ds) := rfl

theorem zcols_length_le (C : ℕ → ℕ → ℕ) (n K : ℕ) : (zcols C n K).length ≤ n := by
  rw [zcols, Finset.length_sort]
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- One threshold. -/
theorem locP_search {Q : ℕ → ℕ → Steps ℕ} (hQ : ∀ a b, a ≤ b → b ≤ n → (Q a b).val = Cu a b) {j : ℕ}
    {seen : Ordnode ℤ} (hj : j < (zcols Cc n K).length) (h : Seen n (zacc Cc Cu n K j).1 seen) :
    (searchS (locP n K Q j (zr Cc n K (j + 1)) seen) (zr Cc n K (j + 1)) (n + 1)).val = zx Cc Cu n K j := by
  have hr := (zr_mem (C := Cc) (N := n) (K := K) (i := j + 1) (by omega) hj).1
  rw [searchS_val, zx]
  congr 1
  refine bsearch_congr _ _ _ rfl fun b h1 h2 => ?_
  simp only [locP, val_bind, val_pure, hQ K b (by omega) (by omega), hQ _ b h1 (by omega), rankS_eq, val_ofPair,
    rankC_fst h.valid, h.count b]

/-- **LOCATE returns the thresholds of Theorem Z.** -/
theorem locate_val {Q : ℕ → ℕ → Steps ℕ} (hQ : ∀ a b, a ≤ b → b ≤ n → (Q a b).val = Cu a b) :
    ∀ (m j : ℕ) (seen : Ordnode ℤ), j + m = (zcols Cc n K).length → Seen n (zacc Cc Cu n K j).1 seen →
      (zacc Cc Cu n K j).1 ++ (locate n K Q j ((zcols Cc n K).drop j) seen).val = (zoneDs Cc Cu n K).1
  | 0, j, seen, hj, _ => by
    rw [List.drop_eq_nil_of_le (by omega), zoneDs_eq, ← hj]
    simp [locate]
  | m + 1, j, seen, hj, h => by
    have hlt : j < (zcols Cc n K).length := by omega
    have hr : (zcols Cc n K)[j] = zr Cc n K (j + 1) := by
      rw [zr_eq_getElem (i := j + 1) (by omega) (by simpa using hlt)]; rfl
    have hn := zcols_length_le Cc n K
    have h' := h.insert (by rw [zacc_length]; omega) (zx Cc Cu n K j)
    rw [zacc_length, ← zacc_succ] at h'
    have ih := locate_val hQ m (j + 1) _ (by omega) h'
    rw [zacc_succ, List.append_assoc] at ih
    rw [List.drop_eq_getElem_cons hlt, hr, locate_cons]
    simp only [val_bind, val_pure, locP_search hQ hlt h]
    exact ih

/-- The steps of `locate`. -/
theorem locate_cost {Q : ℕ → ℕ → Steps ℕ} {w : ℕ} (hQ : ∀ a b, b ≤ n → (Q a b).cost ≤ w) :
    ∀ (rs : List ℕ) (j : ℕ) (seen : Ordnode ℤ), Ordnode.Valid seen → (tset seen).card + rs.length ≤ n →
      (locate n K Q j rs seen).cost ≤ rs.length * (lgn n * (2 * w + 6 * lgn n + 1) + 6 * lgn n + 2) + 1
  | [], j, seen, _, _ => by simp [locate]
  | r :: rs, j, seen, hv, hn => by
    rw [List.length_cons] at hn
    have hh := hgt_le_lgn (n := n) hv (by omega)
    have h1 : (searchS (locP n K Q j r seen) r (n + 1)).cost ≤ lgn n * (2 * w + 6 * lgn n + 1) + 1 := by
      refine searchS_cost_le _ _ _ fun b _ h2 => ?_
      have a1 := hQ K b (by omega)
      have a2 := hQ r b (by omega)
      have a3 := rankC_cost (code (n + 2) b (n + 1)) seen
      simp only [locP, cost_bind, cost_pure, rankS_eq, cost_ofPair]
      omega
    rw [locate_cons]
    simp only [cost_bind, cost_tick, cost_pure]
    rw [List.length_cons, Nat.add_one_mul]
    generalize (searchS (locP n K Q j r seen) r (n + 1)).val = d
    have hi : (insertS (code (n + 2) d j) seen).val = Ordnode.insert (code (n + 2) d j) seen := by
      rw [insertS_eq, val_ofPair, insertC_fst]
    have h2 : (insertS (code (n + 2) d j) seen).cost ≤ 6 * lgn n := by
      rw [insertS_eq, cost_ofPair]; exact (insertC_cost _ _).trans hh
    have h3 := locate_cost hQ rs (j + 1) (Ordnode.insert (code (n + 2) d j) seen) (Ordnode.insert.valid _ hv) (by
      rw [tset_insert hv]
      have := Finset.card_insert_le (code (n + 2) d j) (tset seen)
      omega)
    rw [hi]
    omega

/-! ### The index of one side -/

/-- `cols` lists the columns `zcols C n K`, each once, in any order, with their matches. -/
structure IsCols (C : ℕ → ℕ → ℕ) (n K : ℕ) (cols : List (ℕ × ℕ)) : Prop where
  snd : ∀ p ∈ cols, p.2 = kLam C p.1
  mem : ∀ r, r ∈ cols.map Prod.fst ↔ r ∈ zcols C n K
  nodup : cols.Nodup

theorem IsCols.length {C : ℕ → ℕ → ℕ} {cols : List (ℕ × ℕ)} (h : IsCols C n K cols) :
    cols.length = (zcols C n K).length := by
  have h1 : (cols.map Prod.fst).Nodup := h.nodup.map_on fun p hp q hq e =>
    Prod.ext e (by rw [h.snd p hp, h.snd q hq, e])
  have h2 : (zcols C n K).Nodup := (zcols_pairwise C n K).imp ne_of_lt
  rw [← ((List.perm_ext_iff_of_nodup h1 h2).2 h.mem).length_eq, List.length_map]

/-- Sorted by column, the list is `zcols C n K` with the matches `zLs C n K`. -/
theorem IsCols.sorted {C : ℕ → ℕ → ℕ} {cols srt : List (ℕ × ℕ)} (h : IsCols C n K cols) (hp : srt.Perm cols)
    (hs : srt.Pairwise (fun p q => p.1 ≤ q.1)) :
    srt.map Prod.fst = zcols C n K ∧ srt.map Prod.snd = zLs C n K := by
  have h1 : (srt.map Prod.fst).Nodup := (hp.nodup_iff.2 h.nodup).map_on fun p h1 q h2 e =>
    Prod.ext e (by rw [h.snd p (hp.mem_iff.1 h1), h.snd q (hp.mem_iff.1 h2), e])
  have h2 : (srt.map Prod.fst).Pairwise (· < ·) := by
    have : (srt.map Prod.fst).Pairwise (· ≤ ·) := List.pairwise_map.2 hs
    exact (this.and h1).imp fun h => lt_of_le_of_ne h.1 h.2
  have e1 : srt.map Prod.fst = zcols C n K :=
    List.Pairwise.eq_of_mem_iff h2 (zcols_pairwise C n K) fun r => by
      rw [← h.mem r]; exact (hp.map Prod.fst).mem_iff
  refine ⟨e1, ?_⟩
  rw [zLs, ← e1, List.map_map]
  exact List.map_congr_left fun p h1 => h.snd p (hp.mem_iff.1 h1)

theorem mkSide_srt {C : ℕ → ℕ → ℕ} {cols : List (ℕ × ℕ)} (h : IsCols C n K cols) :
    ((msort fstLe cols.length cols).1).map Prod.fst = zcols C n K ∧
      ((msort fstLe cols.length cols).1).map Prod.snd = zLs C n K :=
  h.sorted (msort_perm _ _ _) (BS.msort_fstLe_pairwise _ _ le_rfl)

theorem locate_all {Q : ℕ → ℕ → Steps ℕ} (hQ : ∀ a b, a ≤ b → b ≤ n → (Q a b).val = Cu a b) :
    (locate n K Q 0 (zcols Cc n K) .nil).val = (zoneDs Cc Cu n K).1 :=
  locate_val (Cc := Cc) hQ (zcols Cc n K).length 0 .nil (by omega) (Seen.nil n)

/-- **One side**: the index of Theorem Z. -/
theorem mkSide_val {Q : ℕ → ℕ → Steps ℕ} (hQ : ∀ a b, a ≤ b → b ≤ n → (Q a b).val = Cu a b)
    {cols : List (ℕ × ℕ)} (h : IsCols Cc n K cols) : (mkSide n K Q cols).val = (zIdx Cc Cu n K).1 := by
  simp only [mkSide, val_bind, val_lenL, val_mapL, val_ofPair, (mkSide_srt h).1, (mkSide_srt h).2, locate_all hQ, zIdx]

theorem mkSide_cost {Q : ℕ → ℕ → Steps ℕ} (hQ : ∀ a b, a ≤ b → b ≤ n → (Q a b).val = Cu a b)
    (hc : ∀ a b, b ≤ n → (Q a b).cost ≤ cWin * lgn n ^ 2) {cols : List (ℕ × ℕ)} (h : IsCols Cc n K cols) {q : ℕ}
    (hq : cols.length ≤ q) : (mkSide n K Q cols).cost ≤ (2 * cWin + 24) * (q + 1) * lgn n ^ 3 := by
  have hl := h.length
  have hn := zcols_length_le Cc n K
  have hlog := log_lt_lgn (m := cols.length) (n := n) (by omega)
  have c1 := msort_cost fstLe cols.length (Nat.log 2 cols.length + 1) cols
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have c2 := locate_cost (K := K) hc (zcols Cc n K) 0 .nil Ordnode.valid_nil (by simpa [tset_nil] using hn)
  have c3 := KP.pBuild_cost (zLs Cc n K) (zoneDs Cc Cu n K).1 (zIdx_len Cc Cu n K)
  have e3 : (zLs Cc n K).length = cols.length := by rw [zLs, List.length_map, hl]
  simp only [mkSide, cost_bind, cost_tick, val_lenL, cost_lenL, val_mapL, cost_mapL, val_ofPair, cost_ofPair,
    (mkSide_srt h).1, (mkSide_srt h).2, locate_all hQ, msort_length]
  rw [e3] at c3
  rw [← hl] at c2
  generalize cols.length = m at *
  have c1' : 4 * m * (Nat.log 2 m + 1) ≤ m * (4 * lgn n) := by
    rw [Nat.mul_comm 4 m, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)
  have c3' : 41 * m * (Nat.log 2 m + 2) ≤ m * (41 * lgn n + 41) := by
    rw [Nat.mul_comm 41 m, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p1, p2, p3⟩ := lgn_cube n
  have e : lgn n * (2 * (cWin * lgn n ^ 2) + 6 * lgn n + 1) + 6 * lgn n + 2 =
      2 * (cWin * lgn n ^ 3) + 6 * lgn n ^ 2 + 7 * lgn n + 2 := by ring
  rw [e] at c2
  have key : m * (4 * lgn n) + m * (41 * lgn n + 41) + 3 * m +
      m * (2 * (cWin * lgn n ^ 3) + 6 * lgn n ^ 2 + 7 * lgn n + 2) ≤ m * ((2 * cWin + 22) * lgn n ^ 3) := by
    rw [Nat.mul_comm 3 m, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hm : m * ((2 * cWin + 22) * lgn n ^ 3) + 2 * lgn n ^ 3 ≤ (2 * cWin + 24) * (q + 1) * lgn n ^ 3 := by
    have : m * ((2 * cWin + 22) * lgn n ^ 3) + 2 * lgn n ^ 3 = (m * (2 * cWin + 22) + 2) * lgn n ^ 3 := by ring
    rw [this]
    refine Nat.mul_le_mul_right _ ?_
    have a1 : m * (2 * cWin + 22) ≤ q * (2 * cWin + 24) := Nat.mul_le_mul hq (by omega)
    have a2 : (2 * cWin + 24) * (q + 1) = q * (2 * cWin + 24) + (2 * cWin + 24) := by ring
    omega
  omega

end RangeLIS.TreeAlg.Node
