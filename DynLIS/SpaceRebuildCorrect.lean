import DynLIS.SpaceRebuildRun
import DynLIS.PrefixQueryCorrect
import DynLIS.CostAsym

/-!
# Lemma G: statements (registry id `range-lis:G`)

Prose: `results/range-lis/solution/IMPROVEMENT_2.md` §1, Lemma G (a)–(d). Model and
definitions: `SpaceRebuild.lean`. Proof machinery: `SpaceRebuildInv.lean`,
`SpaceRebuildGhost.lean`, `SpaceRebuildStep.lean`, `SpaceRebuildAssign.lean`,
`SpaceRebuildRun.lean`. **Rewritten 2026-11-10 (NEEDS REVIEW) after AGENT_REVIEW11 S1**: the
structure is `VState`, which holds no tails set.

**Trusted:** the statements of `phaseV_eq_phaseC`, `phaseC_ghost_free` (both in
`SpaceRebuildGhost.lean`) and, here, `buildVersions_spec`, `buildVersions_work`, `runV_ts`,
`runV_vers`, `runV_tails`, `algV_correct`, `prefixV_correct`, `prefixV_oneSided`,
`prefixV_correct_mid`, `prefixV_cost`, `prefixV_cost_sqrt`, `runV_alloc`, `allocBound_sqrt`,
`runV_since`, `runV_rework`, `runV_rework_sqrt`, `runV_cost`, `runV_cost_sqrt`.

What each clause of Lemma G became:

* "Store `T_0..T_K` as `K+1` roots of one path-copying balanced search tree": the state type
  `VState` has the versions and **no** stored set; `runV_tails` says root `k` holds the tails
  set of the present elements of blocks `1..k` of the current array.
* "Build by a single patience pass that records the current root at each block boundary":
  `buildVersions`; `buildVersions_spec`.
* (a) "all of SOLUTION §9–§10 goes through verbatim":
  - the phase run on the versions is the reviewed counted phase `phaseC` outside the ghost
    fields, whatever those hold (`phaseV_eq_phaseC`), and `phaseC` itself does not read them
    (`phaseC_ghost_free`);
  - the structure computes the array and the probe trees of the model with explicit tails
    sets, and its versions hold that model's stored sets (`runV_ts`, `runV_vers`), for every
    period, `R = 0` included; hence `algV_correct`, `prefixV_correct`, `prefixV_correct_mid`.
* (b) "at most `O(N log N)` tree nodes are allocated at any time": `runV_alloc`
  (`peak ≤ allocBound N b R`, `R > 0`), `allocBound_sqrt` (`R = b = ⌊√N⌋ + 1`). Asymptotic
  reading only (`SpaceRebuild.lean`, "Counters").
* (c) "the rebuild costs `O(N log N)`, i.e. `O((N/b) log N)` amortized per update":
  `buildVersions_work` (one pass: tree nodes and scan), `runV_rework` (all rebuilds of a run of
  `m` assignments cost at most `⌊m/R⌋ · (passBound N b + scanBound N b)`), `runV_since`,
  `runV_rework_sqrt`.
* Not in the lemma, proved here because the structure runs the counted code: every assignment,
  to a value or to *absent*, costs at most `updateBound` counted units (`runV_cost`), i.e.
  `O(√N log³ N)` for `b = ⌊√N⌋ + 1` (`runV_cost_sqrt`, the bound of `runC_cost_sqrt`); a query
  costs what Theorem P says (`prefixV_cost`, `prefixV_cost_sqrt`). Rebuilds are not in these
  costs; they are `rework`.
* (d) "preprocessing is `O(N log² N)`": **not stated** (`initV` is not counted).
* *Worst case* (background rebuilding): **not stated** (not written out in the prose either).
* The size of the rest of the state (probe trees, key tree, breakpoint trees): **not stated**.
-/

namespace DynLIS

open _root_.Ordnode

/-! ### The patience pass -/

/-- **The patience pass is exact.** The pass returns `K + 1` roots, and root `k` is a valid
tree holding the tails set of the present elements of blocks `1..k`. -/
theorem buildVersions_spec (s : State) :
    (buildVersions s).roots.length = numBlocks s + 1 ∧
      ∀ k ≤ numBlocks s, Valid ((buildVersions s).roots.getD k Ordnode.nil) ∧
        tset ((buildVersions s).roots.getD k Ordnode.nil) =
          patience (vals (s.arr.take (k * s.b))) :=
  ⟨(buildVersions_ok s).1, (buildVersions_ok s).2.1⟩

/-- **Lemma G(c), one pass.** A pass visits at most `N · 3(3 log₂(N + b + 1) + 9)` tree nodes
and scans at most `N` slots and `K` blocks. -/
theorem buildVersions_work (s : State) :
    (buildVersions s).work ≤ passBound s.arr.length s.b ∧
      (buildVersions s).scan ≤ scanBound s.arr.length s.b :=
  (buildVersions_ok s).2.2

/-! ### Lemma G(a) -/

/-- **Lemma G(a), refinement.** The structure with versions (no stored set) has, after every
sequence of assignments and for every period, the array, the block size and the probe trees of
the model with explicitly stored tails sets. -/
theorem runV_ts (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a b R) ops).1.arr = (runO (initO a b) ops).ts.s.arr ∧
      (runV cM cPi (initV a b R) ops).1.b = (runO (initO a b) ops).ts.s.b ∧
      (runV cM cPi (initV a b R) ops).1.trees = (runO (initO a b) ops).ts.trees := by
  obtain ⟨h, -, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  rw [runO_ts ops (initO a b) (ok_initO a b hb)]
  exact ⟨h.q.arr, h.q.b, h.q.trees⟩

/-- **Lemma G(a), the versions replace the stored sets.** Version `k` is a valid
weight-balanced tree holding exactly the set that the explicit model stores as `T_k`. -/
theorem runV_vers (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ))
    (k : ℕ) :
    Valid ((runV cM cPi (initV a b R) ops).1.vers.getD k Ordnode.nil) ∧
      tset ((runV cM cPi (initV a b R) ops).1.vers.getD k Ordnode.nil) =
        (runO (initO a b) ops).ts.s.tails.getD k ∅ := by
  obtain ⟨h, -, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  rw [runO_ts ops (initO a b) (ok_initO a b hb)]
  exact h.q.tt.2 k

/-- **Lemma G(a) against the specification.** The array is the current array, and version `k`
holds the tails set of the present elements of its first `k` blocks. -/
theorem runV_tails (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a b R) ops).1.arr = applyOpsO a ops ∧
      ∀ k ≤ (a.length + b - 1) / b,
        tset ((runV cM cPi (initV a b R) ops).1.vers.getD k Ordnode.nil) =
          patience (vals ((applyOpsO a ops).take (k * b))) := by
  obtain ⟨h, harr, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  have hb' : (runTO (initO a b).ts ops).s.b = b := by
    rw [← runO_ts ops (initO a b) (ok_initO a b hb)]
    exact runO_b ops (initO a b)
  have harr' : (runTO (initO a b).ts ops).s.arr = applyOpsO a ops := harr
  refine ⟨by rw [h.q.arr, harr'], fun k hk => ?_⟩
  rw [(h.q.tt.2 k).2, h.q.inv.tails k (by
    unfold numBlocks
    rw [harr', hb', length_applyOpsO]
    exact hk), harr', hb']

/-- Lemma G(a): the reported value, read at the root for `T_K`, is the LIS. -/
theorem algV_correct (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b)
    (ops : List (ℕ × Option ℤ)) :
    reportV (runV cM cPi (initV a b R) ops).1 = lis (vals (applyOpsO a ops)) := by
  obtain ⟨h, harr, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  have hK : numBlocks (coreS (runV cM cPi (initV a b R) ops).1) =
      numBlocks (runTO (initO a b).ts ops).s :=
    numBlocks_congr (congrArg List.length h.q.arr) h.q.b
  unfold reportV
  rw [hK, size_eq_card (h.q.tt.2 _).1, (h.q.tt.2 _).2, ← h.q.inv.count,
    report_eq_lis' h.q.inv, harr]
  rfl

/-- The query on the versions is the query on any state with the same block size, array and
tails trees. -/
theorem prefixV_eq {v : VState} {ts : TState} (h : VQ v ts) (r : ℕ) :
    prefixV v r = prefixQ ⟨ts, v.vers⟩ r :=
  prefixQ_congr _ _ r h.b h.arr rfl

/-- Lemma G(a): Theorem P's query on the versions is exact, for every `r`. -/
theorem prefixV_correct (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b)
    (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixV (runV cM cPi (initV a b R) ops).1 r).1 = lis (vals ((applyOpsO a ops).take r)) := by
  obtain ⟨h, harr, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  rw [prefixV_eq h.q, prefixQ_ok ⟨h.q.inv, h.q.tree, h.q.tt⟩]
  change lis (vals ((runTO (initO a b).ts ops).s.arr.take r)) = _
  rw [harr]
  rfl

/-- Lemma G(a) in the shape of the range-LIS interface (see `prefixQ_oneSided`): the
structure with versions and rebuilds, with `ans v r := (prefixV v (r + 1)).1`, satisfies
`RangeLIS.OneSided.Exact` for every block size `b > 0` and every period. -/
theorem prefixV_oneSided (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b)
    (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixV (runV cM cPi (initV a b R) ops).1 (r + 1)).1 =
      lis (vals (((applyOpsO a ops).take (r + 1)).drop 0)) := by
  rw [List.drop_zero]
  exact prefixV_correct cM cPi a b R hb ops (r + 1)

/-- Lemma G(a), between the two phases of an assignment at `x` (any right-hand side `y`): the
query on the versions is exact for the intermediate array, in which slot `x` is absent
(AGENT_REVIEW11 D2). -/
theorem prefixV_correct_mid (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b)
    (ops : List (ℕ × Option ℤ)) (x : ℕ) (y : Option ℤ) (r : ℕ) :
    (prefixV (phase1V cM cPi (runV cM cPi (initV a b R) ops).1 x y).1 r).1 =
      lis (vals (((applyOpsO a ops).set x none).take r)) := by
  obtain ⟨h, harr, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  have harr' : (runTO (initO a b).ts ops).s.arr = applyOpsO a ops := harr
  by_cases hx : x < (runTO (initO a b).ts ops).s.arr.length
  · obtain ⟨hm, -, -⟩ := phase1V_spec cM cPi _ _ x y h hx
    rw [prefixV_eq hm.q, prefixQ_ok ⟨hm.q.inv, hm.q.tree, hm.q.tt⟩]
    change lis (vals ((phase1T (runTO (initO a b).ts ops) x y).s.arr.take r)) = _
    rw [hm.arr, harr']
  · have hxv : ¬ x < (runV cM cPi (initV a b R) ops).1.arr.length := by rw [h.q.arr]; exact hx
    have e : phase1V cM cPi (runV cM cPi (initV a b R) ops).1 x y =
        ((runV cM cPi (initV a b R) ops).1, 1) := by
      unfold phase1V
      rw [ite_eq_right hxv]
    rw [e, prefixV_eq h.q, prefixQ_ok ⟨h.q.inv, h.q.tree, h.q.tt⟩]
    change lis (vals ((runTO (initO a b).ts ops).s.arr.take r)) = _
    rw [harr', List.set_eq_of_length_le (by rw [← harr']; exact Nat.le_of_not_lt hx)]

/-- **Theorem P's cost on the versions** (AGENT_REVIEW11 D2): in every reachable state a query
costs at most `b + b·3(3 log₂(N + b + 1) + 9) + 1` counted units. -/
theorem prefixV_cost (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ))
    (r : ℕ) :
    (prefixV (runV cM cPi (initV a b R) ops).1 r).2 ≤
      b + b * (3 * (3 * Nat.log 2 (a.length + b + 1) + 9)) + 1 := by
  obtain ⟨h, harr, -⟩ := vok_run cM cPi ops (ok_initV a b R hb)
  have hb' : (runTO (initO a b).ts ops).s.b = b := by
    rw [← runO_ts ops (initO a b) (ok_initO a b hb)]
    exact runO_b ops (initO a b)
  have harr' : (runTO (initO a b).ts ops).s.arr = applyOpsO a ops := harr
  have := prefixQ_cost_ok (rs := ⟨runTO (initO a b).ts ops, (runV cM cPi (initV a b R) ops).1.vers⟩)
    ⟨h.q.inv, h.q.tree, h.q.tt⟩ r
  rw [← prefixV_eq h.q] at this
  simp only [hb', harr', length_applyOpsO] at this
  exact this

/-- … and `38 (⌊√N⌋ + 1)(log₂(N + 2) + 1)` for `b = ⌊√N⌋ + 1`, any period. -/
theorem prefixV_cost_sqrt (cM cPi : ℕ) (a : Arr) (R : ℕ) (ops : List (ℕ × Option ℤ)) (r : ℕ) :
    (prefixV (runV cM cPi (initV a (Nat.sqrt a.length + 1) R) ops).1 r).2 ≤
      38 * (Nat.sqrt a.length + 1) * (Nat.log 2 (a.length + 2) + 1) :=
  (prefixV_cost cM cPi a (Nat.sqrt a.length + 1) R (by omega) ops r).trans
    (prefix_cost_sqrt_arith a.length)

/-! ### Lemma G(b) -/

/-- **Lemma G(b).** At every time of every run (between the phases included, `peak`), the
number of nodes allocated for the versions since the last rebuild is at most
`allocBound N b R`, for every positive period `R`. (`R = 0`, a rebuild after every assignment,
is not a setting of the lemma: `allocBound N b 0` has no term for the assignment in
progress.) The structure this is about holds no tails set (`VState`). -/
theorem runV_alloc (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (hR : 0 < R)
    (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a b R) ops).1.alloc ≤ (runV cM cPi (initV a b R) ops).1.peak ∧
      (runV cM cPi (initV a b R) ops).1.peak ≤ allocBound a.length b R := by
  have h := vCount_run cM cPi hR ops (ok_initV a b R hb) rfl rfl (vCount_init a b R)
  exact ⟨h.ap, h.peak⟩

/-- **Lemma G(b) for the √N structure**: with `R = b = ⌊√N⌋ + 1` the bound is
`684 (N + 1)(log₂(N + 2) + 1)`, i.e. `O(N log N)`. -/
theorem allocBound_sqrt (N : ℕ) :
    allocBound N (Nat.sqrt N + 1) (Nat.sqrt N + 1) ≤ 684 * (N + 1) * (Nat.log 2 (N + 2) + 1) := by
  set b := Nat.sqrt N + 1 with hb
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hbN : b ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  have hNb : N < b * b := Nat.lt_succ_sqrt N
  have hK : (N + b - 1) / b ≤ b := by
    have e : (b + 1) * b = b * b + b := by ring
    have : N + b - 1 < (b + 1) * b := by rw [e]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 this
    omega
  have h1 : Nat.log 2 (N + b + 1) ≤ L := by
    have e : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show N + b + 1 ≤ (N + 2) * 2 by omega)
    omega
  have h2 : Nat.log 2 (N + 1) ≤ L := by
    have := Nat.log_mono_right (b := 2) (show N + 1 ≤ N + 2 by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  have hss : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hs : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have hP : b * (b + 1) ≤ 4 * (N + 1) := by
    have e : b * (b + 1) = Nat.sqrt N * Nat.sqrt N + 3 * Nat.sqrt N + 2 := by rw [hb]; ring
    omega
  have e1 : N * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) ≤ N * (36 * L) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : b * (2 * (((N + b - 1) / b + 1) * (2 * (3 * Nat.log 2 (N + 1) + 9)))) ≤
      b * (2 * ((b + 1) * (24 * L))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
  have e3 : b * (2 * ((b + 1) * (24 * L))) = 48 * (b * (b + 1)) * L := by ring
  have e4 : 48 * (b * (b + 1)) * L ≤ 48 * (4 * (N + 1)) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
  have e5 : N * (36 * L) = 36 * (N * L) := by ring
  have e6 : 48 * (4 * (N + 1)) * L = 192 * (N * L) + 192 * L := by ring
  have e7 : 684 * (N + 1) * L = 684 * (N * L) + 684 * L := by ring
  unfold allocBound
  rw [e7]
  omega

/-! ### Lemma G(c) -/

/-- A rebuild happens exactly every `R` assignments. -/
theorem runV_since (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hR : 0 < R) (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a b R) ops).1.since = ops.length % R := by
  have := runV_since_aux cM cPi hR ops (initV a b R) 0 rfl (Nat.zero_mod R).symm
  rwa [Nat.zero_add] at this

/-- **Lemma G(c).** All rebuilds of a run of `m` assignments together cost at most
`⌊m/R⌋ · (passBound N b + scanBound N b)`: tree nodes visited plus slots and blocks scanned;
`O(N log N)` per rebuild, one rebuild per `R` assignments. -/
theorem runV_rework (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (hR : 0 < R)
    (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a b R) ops).1.rework ≤
      ops.length / R * (passBound a.length b + scanBound a.length b) := by
  have := (vCount_run cM cPi hR ops (ok_initV a b R hb) rfl rfl (vCount_init a b R)).rework
  rwa [Nat.zero_add] at this

/-- **Lemma G(c) for the √N structure**: with `R = b = ⌊√N⌋ + 1`, the rebuilds of a run of
`m` assignments cost at most `m · 38 (⌊√N⌋ + 1)(log₂(N + 2) + 1)` in total, i.e.
`O(√N log N)` amortized per assignment. -/
theorem runV_rework_sqrt (cM cPi : ℕ) (a : Arr) (ops : List (ℕ × Option ℤ)) :
    (runV cM cPi (initV a (Nat.sqrt a.length + 1) (Nat.sqrt a.length + 1)) ops).1.rework ≤
      ops.length * (38 * (Nat.sqrt a.length + 1) * (Nat.log 2 (a.length + 2) + 1)) := by
  have h := runV_rework cM cPi a (Nat.sqrt a.length + 1) (Nat.sqrt a.length + 1) (by omega)
    (by omega) ops
  set N := a.length
  set b := Nat.sqrt N + 1 with hb
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hbN : b ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  have hNb : N < b * b := Nat.lt_succ_sqrt N
  have hL1 : 1 ≤ L := by omega
  have h1 : Nat.log 2 (N + b + 1) ≤ L := by
    have e : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show N + b + 1 ≤ (N + 2) * 2 by omega)
    omega
  have hK : (N + b - 1) / b ≤ b := by
    have e : (b + 1) * b = b * b + b := by ring
    have : N + b - 1 < (b + 1) * b := by rw [e]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 this
    omega
  have hP : passBound N b ≤ b * (36 * b * L) := by
    unfold passBound
    calc N * (3 * (3 * Nat.log 2 (N + b + 1) + 9)) ≤ b * b * (36 * L) :=
          Nat.mul_le_mul (Nat.le_of_lt hNb) (by omega)
      _ = b * (36 * b * L) := by ring
  have hS : scanBound N b ≤ b * (2 * b * L) := by
    unfold scanBound
    have hbb : b ≤ b * b := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : b * b ≤ b * b * L := Nat.le_mul_of_pos_right _ hL1
    have e : b * (2 * b * L) = 2 * (b * b * L) := by ring
    rw [e]
    omega
  have hPS : passBound N b + scanBound N b ≤ b * (38 * b * L) := by
    have e : b * (38 * b * L) = b * (36 * b * L) + b * (2 * b * L) := by ring
    rw [e]
    omega
  calc (runV cM cPi (initV a b b) ops).1.rework
      ≤ ops.length / b * (passBound N b + scanBound N b) := h
    _ ≤ ops.length / b * (b * (38 * b * L)) := Nat.mul_le_mul_left _ hPS
    _ = ops.length / b * b * (38 * b * L) := by ring
    _ ≤ ops.length * (38 * b * L) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-! ### Time of an assignment -/

/-- **Every assignment on the versions, to a value or to absent, costs at most `updateBound`**
(the bound of `runC_cost`; the rebuild is not included, it is `rework`). For every block size
and every period. -/
theorem runV_cost (cM cPi : ℕ) (a : Arr) (b R : ℕ) (hb : 0 < b) (ops : List (ℕ × Option ℤ)) :
    ∀ c ∈ (runV cM cPi (initV a b R) ops).2, c ≤ updateBound cM cPi a.length b :=
  (vok_run cM cPi ops (ok_initV a b R hb)).2.2

/-- **Theorem 11.1's update bound for the structure with versions and absent slots.** With
`b = ⌊√N⌋ + 1`, `cM ≤ c₁ (log₂ b + 1)` and `cPi ≤ c₂ b (log₂ b + 1)²` (the two parameters of
`runC_cost_sqrt`), every assignment of every run costs at most
`(4900 c₁³ + 2 c₂)(⌊√N⌋ + 1)(log₂(N + 2) + 1)³` counted units, whatever the period. -/
theorem runV_cost_sqrt (a : Arr) (R : ℕ) (ops : List (ℕ × Option ℤ)) (cM cPi c₁ c₂ : ℕ)
    (hc₁ : 1 ≤ c₁) (hcM : cM ≤ c₁ * (Nat.log 2 (Nat.sqrt a.length + 1) + 1))
    (hcPi : cPi ≤ c₂ * (Nat.sqrt a.length + 1) * (Nat.log 2 (Nat.sqrt a.length + 1) + 1) ^ 2) :
    ∀ c ∈ (runV cM cPi (initV a (Nat.sqrt a.length + 1) R) ops).2,
      c ≤ (4900 * c₁ ^ 3 + 2 * c₂) * (Nat.sqrt a.length + 1) *
        (Nat.log 2 (a.length + 2) + 1) ^ 3 := by
  intro c hc
  set N := a.length with hN
  set b := Nat.sqrt N + 1 with hb
  set L := Nat.log 2 (N + 2) + 1 with hL
  have hcU := runV_cost cM cPi a b R (by omega) ops c hc
  have hb1 : 1 ≤ b := by omega
  have hL1 : 1 ≤ L := by omega
  have hbN : b ≤ N + 1 := by have := Nat.sqrt_le_self N; omega
  have hNb : N < b * b := Nat.lt_succ_sqrt N
  have hK : (N + b - 1) / b ≤ b := by
    have e : (b + 1) * b = b * b + b := by ring
    have : N + b - 1 < (b + 1) * b := by rw [e]; omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).2 this
    omega
  have hlog : ∀ m, m ≤ N + 2 → Nat.log 2 m ≤ Nat.log 2 (N + 2) := fun m hm =>
    Nat.log_mono_right hm
  have h1 : Nat.log 2 (N + b + 1) ≤ L := by
    have e : Nat.log 2 ((N + 2) * 2) = Nat.log 2 (N + 2) + 1 :=
      Nat.log_mul_base (by norm_num) (by omega)
    have := Nat.log_mono_right (b := 2) (show N + b + 1 ≤ (N + 2) * 2 by omega)
    omega
  have h5 : Nat.clog 2 b ≤ L := by
    apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (N + 2)
    rw [Nat.succ_eq_add_one, ← hL] at this
    omega
  have hlb : Nat.log 2 b + 1 ≤ L := by have := hlog b (by omega); omega
  have hlL : ∀ m, m ≤ N + 2 → Nat.log 2 m ≤ L := fun m hm => by have := hlog m hm; omega
  set M := c₁ * L with hM
  have hLM : L ≤ M := Nat.le_mul_of_pos_left _ hc₁
  have hU := updateBound_le cM cPi N b M hb1 (hL1.trans hLM) hK (h1.trans hLM)
    ((hlL _ le_rfl).trans hLM) ((hlL _ (by omega)).trans hLM) ((hlL _ (by omega)).trans hLM)
    (h5.trans hLM) (hcM.trans (Nat.mul_le_mul_left _ hlb))
  have hPi : cPi ≤ c₂ * b * L ^ 3 := by
    refine hcPi.trans ?_
    calc c₂ * b * (Nat.log 2 b + 1) ^ 2 ≤ c₂ * b * L ^ 2 := by gcongr
      _ ≤ c₂ * b * L ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 (by norm_num))
  have hM3 : M ^ 3 = c₁ ^ 3 * L ^ 3 := by rw [hM]; ring
  calc c ≤ 4900 * (b * M ^ 3) + 2 * cPi := hcU.trans hU
    _ ≤ 4900 * (b * (c₁ ^ 3 * L ^ 3)) + 2 * (c₂ * b * L ^ 3) := by rw [hM3]; omega
    _ = (4900 * c₁ ^ 3 + 2 * c₂) * b * L ^ 3 := by ring

end DynLIS
