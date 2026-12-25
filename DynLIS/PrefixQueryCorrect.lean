import DynLIS.PrefixQuery
import DynLIS.PrefixQueryInv

/-!
# Theorem P, Corollary S and Lemma P.0: statements (registry id `range-lis:P`)

Prose: `results/range-lis/solution/sqrt_prefix/PREFIX.md` §1 (statements) and §2 (proofs).
Model and definitions: `PrefixQuery.lean`. Proof machinery: `PrefixQueryInv.lean`.

**Trusted (NEEDS REVIEW, added 2026-11-09):** the statements of `algO_correct`, `runO_tails`,
`runO_tt`, `prefixQ_correct`, `prefixQ_oneSided`, `prefixQ_correct_mid`, `prefixQ_net`,
`prefixQ_block_end`,
`prefixQ_cost`, `prefixQ_cost_sqrt`, `suffixQ_correct`, and the sanity links
`initO_map_some`, `updateO_eq_updateR`.

What each clause of the prose became:

* Lemma P.0 (assignments to and from absent, preprocessing with absent slots):
  `algO_correct`, `runO_tails`, `runO_tt`, for every `ops : List (ℕ × Option ℤ)` and every
  `a : Arr`.
* Theorem P, `PREFIX(r) = LIS(A[1..r])` between any two updates: `prefixQ_correct`.
* … "and also between the two phases of one update": `prefixQ_correct_mid`.
* `PREFIX(r) = |T_k| + #insertions − #deletions`: `prefixQ_net`.
* "If `r` is a block end `kb` or `r = N`, the answer is `|T_k|` …, `O(1)`":
  `prefixQ_block_end`, and the first branch of `prefixQ`.
* `O(b log N)` worst case, `O(√N log N)`: `prefixQ_cost`, `prefixQ_cost_sqrt`, in the counted
  units of `PathCopy.lean`.
* "Does not modify the structure", arena reset, interleaving: by construction (`prefixQ`
  returns no state). Not a theorem.
* Corollary S: `suffixQ_correct`.
* Lemma P.0 "at the cost of Theorem 11.1": **not stated** (`updateO` is not in the cost model
  `AlgorithmC.lean`).
* Corollary S "doubles the update cost, preprocessing and space": **not stated**.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### Sanity links to the reviewed model -/

/-- On an all-present array `initO` is `initR`. -/
theorem initO_map_some (A₀ : List ℤ) (b : ℕ) : initO (A₀.map some) b = initR A₀ b := by
  simp only [initO, initSO, initR, initT, init, vals_map_some]

/-- On a present slot and a value `y`, `updateO` is `updateR`. -/
theorem updateO_eq_updateR (rs : RState) (x : ℕ) (y : ℤ)
    (hx : (rs.ts.s.arr.getD x none).isSome) : updateO rs x (some y) = updateR rs x y := by
  unfold updateO updateR
  split_ifs with h
  · simp only [phase2O, phase1O, withW, hx, ite_true, Option.isSome_some]
  · rfl

/-! ### Lemma P.0 -/

/-- **Lemma P.0** (correctness; Theorem 10.1 with absent slots). From any array, absent slots
included, and after any sequence of assignments to values or to *absent*, the structure
reports the LIS of the present elements. -/
theorem algO_correct (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) :
    reportR (runO (initO a b) ops) = lis (vals (applyOpsO a ops)) := by
  obtain ⟨h, harr⟩ := runO_spec ops (initO a b) (ok_initO a b hb)
  rw [reportR, report_eq_lis' h.inv, harr]
  rfl

/-- Invariant (I) of PREFIX.md §2 in every reachable state: the stored `T_k` is the tails set
of the present elements of blocks `1..k`. -/
theorem runO_tails (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (k : ℕ)
    (hk : k ≤ numBlocks (runO (initO a b) ops).ts.s) :
    (runO (initO a b) ops).ts.s.tails.getD k ∅ =
      patience (vals ((applyOpsO a ops).take (k * b))) := by
  obtain ⟨h, harr⟩ := runO_spec ops (initO a b) (ok_initO a b hb)
  rw [h.inv.tails k hk, harr, runO_b]
  rfl

/-- … and the tree `tt[k]` is a valid weight-balanced tree holding it. -/
theorem runO_tt (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (k : ℕ) :
    Valid ((runO (initO a b) ops).tt.getD k Ordnode.nil) ∧
      tset ((runO (initO a b) ops).tt.getD k Ordnode.nil) =
        (runO (initO a b) ops).ts.s.tails.getD k ∅ :=
  (runO_spec ops (initO a b) (ok_initO a b hb)).1.tt.2 k

/-! ### Theorem P -/

/-- **Theorem P** (correctness, between updates). After any sequence of assignments (absent
included, Lemma P.0), for **every** `r` the query returns the LIS of the present elements at
the first `r` positions. (`r ≥ N` is allowed and gives the LIS of the whole array; PREFIX.md
states `0 ≤ r ≤ N`.) -/
theorem prefixQ_correct (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixQ (runO (initO a b) ops) r).1 = lis (vals ((applyOpsO a ops).take r)) := by
  obtain ⟨h, harr⟩ := runO_spec ops (initO a b) (ok_initO a b hb)
  rw [prefixQ_ok h, harr]
  rfl

/-- **Theorem P in the shape of the range-LIS interface.** `RangeLIS.OneSided.Exact`
(`results/range-lis/verification/lean/RangeLIS/TradeoffSided.lean`) asks for
`ans (run a₀ ops) r = rangeLis (opsApply a₀ ops) 0 r`, and `RangeLIS.rangeLis a 0 r` unfolds to
`lis (vals ((a.take (r + 1)).drop 0))`. With `ans s r := (prefixQ s (r + 1)).1` this is that
equation, for every block size `b > 0`. -/
theorem prefixQ_oneSided (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixQ (runO (initO a b) ops) (r + 1)).1 =
      lis (vals (((applyOpsO a ops).take (r + 1)).drop 0)) := by
  rw [List.drop_zero]
  exact prefixQ_correct a b hb ops (r + 1)

/-- **Theorem P** (correctness, between the two phases of an update). In the state between the
phases of an assignment at an in-range position `x` (any right-hand side `y`), where slot `x`
is absent, the query is exact for that intermediate array. -/
theorem prefixQ_correct_mid (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ))
    (x : ℕ) (y : Option ℤ) (r : ℕ) :
    (prefixQ (phase1O (runO (initO a b) ops) x y) r).1 =
      lis (vals (((applyOpsO a ops).set x none).take r)) := by
  obtain ⟨h, harr⟩ := runO_spec ops (initO a b) (ok_initO a b hb)
  obtain ⟨h1, harr1, -⟩ := phase1O_spec _ x y h
  rw [prefixQ_ok h1, harr1, harr]
  rfl

/-- **`PREFIX(r) = |T_k| + #insertions − #deletions`** (PREFIX.md §2, *Computation*), with
the insertions and deletions Lemma 8.1 returns (`cancel` of the replay's change list), for a
mid-array query on any state whose tree `tt[⌊r/b⌋]` is valid. -/
theorem prefixQ_net (rs : RState) (r : ℕ) (hr : r < rs.ts.s.arr.length)
    (hT : Valid (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil)) :
    let ev := (treeReplay (vals ((rs.ts.s.arr.drop (r / rs.ts.s.b * rs.ts.s.b)).take
      (r - r / rs.ts.s.b * rs.ts.s.b))) (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil)).ev
    (prefixQ rs r).1 + (cancel ev).2.card =
      size (rs.tt.getD (r / rs.ts.s.b) Ordnode.nil) + (cancel ev).1.card := by
  set T := rs.tt.getD (r / rs.ts.s.b) Ordnode.nil
  set l := vals ((rs.ts.s.arr.drop (r / rs.ts.s.b * rs.ts.s.b)).take
    (r - r / rs.ts.s.b * rs.ts.s.b))
  obtain ⟨h1, -, h3, h4, h5, -⟩ := lemma81 l T hT
  have e : (prefixQ rs r).1 = size (treeReplay l T).t := by
    unfold prefixQ
    simp only [ite_eq_right (Nat.not_le_of_lt hr)]
    rfl
  have hd : ((tset T \ (cancel (treeReplay l T).ev).2) ∪ (cancel (treeReplay l T).ev).1).card =
      (tset T \ (cancel (treeReplay l T).ev).2).card + (cancel (treeReplay l T).ev).1.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.sdiff_subset h5.symm)
  have hs := Finset.card_sdiff_add_card_eq_card h4
  change (prefixQ rs r).1 + (cancel (treeReplay l T).ev).2.card =
    size T + (cancel (treeReplay l T).ev).1.card
  rw [e, size_eq_card h1, size_eq_card hT, h3, hd]
  omega

/-- **Block ends cost `O(1)`**: at `r = k·b` (inside the array) nothing is replayed; the
answer is the size of the tree of `T_k` and the cost is one unit. -/
theorem prefixQ_block_end (rs : RState) (k : ℕ) (hb : 0 < rs.ts.s.b)
    (hr : k * rs.ts.s.b < rs.ts.s.arr.length) :
    prefixQ rs (k * rs.ts.s.b) = (size (rs.tt.getD k Ordnode.nil), 1) := by
  unfold prefixQ
  simp only [ite_eq_right (Nat.not_le_of_lt hr), Nat.mul_div_cancel _ hb, Nat.sub_self,
    List.take_zero]
  rfl

/-- **Theorem P** (cost, any block size). In every reachable state a query costs at most
`b + b·3(3 log₂(N + b + 1) + 9) + 1` counted units (`N` = array length): at most `b` slots
read, and Lemma 8.1's bound on the nodes the replay visits. `O(b log N)`, worst case, as long
as `b` is at most polynomial in `N` (the logarithm is of `N + b + 1`; AGENT_REVIEW11 D3.2). -/
theorem prefixQ_cost (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixQ (runO (initO a b) ops) r).2 ≤
      b + b * (3 * (3 * Nat.log 2 (a.length + b + 1) + 9)) + 1 := by
  obtain ⟨h, harr⟩ := runO_spec ops (initO a b) (ok_initO a b hb)
  have := prefixQ_cost_ok h r
  rw [runO_b, harr, length_applyOpsO] at this
  exact this

/-- The arithmetic of the `√N` form: with `b = ⌊√N⌋ + 1`, `prefixQ_cost`'s bound is at most
`38 b (log₂(N + 2) + 1)`. -/
theorem prefix_cost_sqrt_arith (N : ℕ) :
    (Nat.sqrt N + 1) + (Nat.sqrt N + 1) * (3 * (3 * Nat.log 2 (N + (Nat.sqrt N + 1) + 1) + 9)) + 1 ≤
      38 * (Nat.sqrt N + 1) * (Nat.log 2 (N + 2) + 1) := by
  set b := Nat.sqrt N + 1 with hb
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hbN : b ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  have h1 : Nat.log 2 (N + b + 1) ≤ L := by
    have e : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show N + b + 1 ≤ (N + 2) * 2 by omega)
    omega
  have hb1 : 1 ≤ b := by omega
  have hL1 : 1 ≤ L := by omega
  have hbL : b ≤ b * L := Nat.le_mul_of_pos_right _ hL1
  have h2 : b * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) ≤ b * (3 * (3 * L + 9)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : b * (3 * (3 * L + 9)) = 9 * (b * L) + 27 * b := by ring
  have h4 : 38 * b * L = 38 * (b * L) := by ring
  omega

/-- **Theorem P** (cost, `b = ⌊√N⌋ + 1`): every query costs at most
`38 (⌊√N⌋ + 1)(log₂(N + 2) + 1)` counted units, `O(√N log N)` worst case. The block size is
`⌊√N⌋ + 1`, the convention of `runC_cost_sqrt`, not PREFIX.md's `⌈√N⌉`: the two differ exactly
when `N` is a perfect square or `0` (AGENT_REVIEW11 D3.1); `prefixQ_cost` covers every `b`. -/
theorem prefixQ_cost_sqrt (a : Arr) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixQ (runO (initO a (Nat.sqrt a.length + 1)) ops) r).2 ≤
      38 * (Nat.sqrt a.length + 1) * (Nat.log 2 (a.length + 2) + 1) :=
  (prefixQ_cost a (Nat.sqrt a.length + 1) (by omega) ops r).trans (prefix_cost_sqrt_arith a.length)

/-! ### Corollary S -/

theorem vals_map_neg (L : Arr) : vals (L.map (Option.map Neg.neg)) = (vals L).map Neg.neg := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    cases o <;> simp_all [vals]

theorem lis_le_revNeg (L : List ℤ) : lis L ≤ lis (L.reverse.map Neg.neg) := by
  obtain ⟨s, hs, hinc, hlen⟩ := exists_lis L
  rw [← hlen]
  have := le_lis (s := s.reverse.map Neg.neg) (hs.reverse.map _) (by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hinc.imp fun h => by omega)
  simpa using this

theorem lis_revNeg (L : List ℤ) : lis (L.reverse.map Neg.neg) = lis L := by
  apply le_antisymm
  · have := lis_le_revNeg (L.reverse.map Neg.neg)
    simpa [List.map_reverse, List.map_map] using this
  · exact lis_le_revNeg L

theorem mirrorArr_set (c : Arr) (x : ℕ) (o : Option ℤ) (hx : x < c.length) :
    mirrorArr (c.set x o) = (mirrorArr c).set (c.length - 1 - x) (o.map Neg.neg) := by
  unfold mirrorArr
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_set, List.length_set,
      List.length_reverse, List.length_map] at h₁ h₂ ⊢
    by_cases hi : c.length - 1 - x = i
    · rw [ite_eq_left hi, ite_eq_left (by omega)]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- The mirrored instance holds the mirror of the current array. -/
theorem mirrorArr_applyOpsO (ops : List (ℕ × Option ℤ)) : ∀ c : Arr,
    applyOpsO (mirrorArr c) (mirrorOps c.length ops) = mirrorArr (applyOpsO c ops) := by
  induction ops with
  | nil => intro c; rfl
  | cons o ops ih =>
    intro c
    obtain ⟨p, y⟩ := o
    have hstep : applyOpsO c ((p, y) :: ops) = applyOpsO (c.set p y) ops := rfl
    by_cases hp : p < c.length
    · have e : mirrorOps c.length ((p, y) :: ops) =
          (c.length - 1 - p, y.map Neg.neg) :: mirrorOps c.length ops := by
        simp [mirrorOps, hp]
      rw [e, hstep, ← ih (c.set p y), List.length_set, mirrorArr_set c p y hp]
      rfl
    · have e : mirrorOps c.length ((p, y) :: ops) = mirrorOps c.length ops := by
        simp [mirrorOps, hp]
      rw [e, hstep, List.set_eq_of_length_le (Nat.le_of_not_lt hp)]
      exact ih c

/-- A prefix of the mirrored array is the mirror of a suffix. -/
theorem lis_mirror_take (c : Arr) (l : ℕ) :
    lis (vals ((mirrorArr c).take (c.length - l))) = lis (vals (c.drop l)) := by
  unfold mirrorArr
  rw [← List.map_take, List.take_reverse, vals_map_neg]
  have e : c.length - (c.length - l) = min l c.length := by omega
  rw [e]
  have e2 : c.drop (min l c.length) = c.drop l := by
    rcases Nat.le_total l c.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
  rw [e2]
  unfold vals
  rw [List.filterMap_reverse, lis_revNeg]

/-- **Corollary S** (suffix queries). The mirrored instance, fed the mirrored assignments,
answers `SUFFIX(l) = LIS(A[l..])` (positions `l, l+1, …`, 0-based) as its prefix query on
`N − l` positions. -/
theorem suffixQ_correct (a : Arr) (b : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) (l : ℕ) :
    (prefixQ (runO (initO (mirrorArr a) b) (mirrorOps a.length ops)) (a.length - l)).1 =
      lis (vals ((applyOpsO a ops).drop l)) := by
  rw [prefixQ_correct (mirrorArr a) b hb, mirrorArr_applyOpsO, ← lis_mirror_take,
    length_applyOpsO]

end DynLIS
