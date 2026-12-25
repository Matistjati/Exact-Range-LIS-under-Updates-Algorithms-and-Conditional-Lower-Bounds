import RangeLIS.Basic
import Mathlib.Tactic.Linarith

/-!
# OuMv through a range-LIS gadget: the reduction shared by L1 and L2

Formalises the reduction paragraph that the three reports share
(`research/2026-11-01-tradeoff/REPORT.md` §2 "Theorem ... Proof",
`research/2026-11-01-tradeoff/agentA/REPORT.md` §1 "Reduction",
`research/2026-11-01-tradeoff/orchestrator/VERIFY.md` §3):

> Solve γ-OuMv on `M` (`C × R`). For each pair `(u, v)`: assign the `b_i` to match `v` (at
> most `R` updates), query every `j` with `u_j = 1` (at most `C` queries), and answer 1 iff
> some query reached `K(j) + 2`.

A *gadget* for `M` (`Gadget`) is a family of arrays `arr v`, one per vector `v`, with query
ranges and constants such that the range LIS of query `j` is `K j + max_i (M j i + v i)`, and
such that changing one coordinate of `v` is one point assignment. The three gadget lemmas
(`lemma-gj-rect-embedding`, `lemma-gadget-a-band`, `lemma-gadget-b-min`) each provide one.

What is stated here, for any gadget:
* `round_correct`, `oumv_correct`: running the transcript of the reduction against the
  **specification** (`runOps`: an assignment is `List.set`, a query answers `rangeLis`)
  decodes to the bits `uᵀMv`, online (pair `t` is answered from the transcript up to `t`).
* `round_numAssign_le`, `round_numQuery_le`, `round_cost_le`, `oumv_cost_le`: at most `R`
  assignments and `C` queries per pair, hence total cost at most `n₃ · (R·U + C·Q)` when an
  assignment costs at most `U` and a query at most `Q`. (These count operations of the
  transcript and hold for any gadget data; they do not use the gadget formula.)

* `oumv_transcript`, `oumvRun_prefix`, `oumvOps_prefix` (added after AGENT_REVIEW6): the
  transcript whose cost is bounded is the one whose answers decode to the outputs, and both
  the operations and the outputs for a prefix of the pairs do not depend on later pairs.

Deliberately **not** stated (these are `lean_gaps` of L1 and L2): the model of computation,
amortisation, randomisation and error 1/3, polynomial preprocessing, HKNS15 Theorem 2.7 and
the OMv conjecture, and so the final inference "therefore `2a + b ≥ 1`". (The deterministic
inference in a light model of computation is in `InferDefs.lean` and `InferMain.lean`.) The exponent
bookkeeping of that inference is the linear arithmetic in `L1.lean` / `L2.lean`.

Conventions: rows and vector entries are 0-based; a matrix is `M : ℕ → ℕ → Bool` (row `j`,
column `i`), read only at `j < C`, `i < R`; a vector is `ℕ → Bool`, read only below its length.
-/

namespace RangeLIS.Lower

/-- `max_{i < R} (row i + v i)` over Booleans read as 0/1 (`0` when `R = 0`). -/
def maxPlus (R : ℕ) (row v : ℕ → Bool) : ℕ :=
  ((List.range R).map (fun i => (row i).toNat + (v i).toNat)).foldr max 0

/-- The OuMv bit `uᵀ M v` for a `C × R` Boolean matrix. -/
def uMv (C R : ℕ) (M : ℕ → ℕ → Bool) (u v : ℕ → Bool) : Bool :=
  (List.range C).any (fun j => u j && (List.range R).any (fun i => M j i && v i))

/-- An operation of the dynamic problem: a point assignment `A[p] := y`, or a range query
`LIS(A[l..r])` (both ends inclusive, as `rangeLis`). -/
inductive Op where
  | assign (p : ℕ) (y : ℤ)
  | query (l r : ℕ)
  deriving Repr, DecidableEq

/-- Run a transcript against the specification: the final array and the answers, in order. -/
def runOps : Arr → List Op → Arr × List ℕ
  | a, [] => (a, [])
  | a, Op.assign p y :: ops => runOps (a.set p (some y)) ops
  | a, Op.query l r :: ops => ((runOps a ops).1, rangeLis a l r :: (runOps a ops).2)

/-- Number of assignments in a transcript. -/
def numAssign (ops : List Op) : ℕ :=
  ops.countP (fun o => match o with | Op.assign _ _ => true | Op.query _ _ => false)

/-- Number of queries in a transcript. -/
def numQuery (ops : List Op) : ℕ :=
  ops.countP (fun o => match o with | Op.assign _ _ => false | Op.query _ _ => true)

/-- Cost of a transcript when an assignment costs `U` and a query costs `Q`. -/
def opsCost (U Q : ℕ) (ops : List Op) : ℕ := U * numAssign ops + Q * numQuery ops

/-- The data of a gadget (no proofs, so that the reduction can be executed): arrays
`arr v`, query ranges `[ql j, qr j]`, constants `K j`, and for every vector coordinate one
array position `tpos i` with the two values `tval i false`, `tval i true` it takes. -/
structure GadgetData where
  arr : (ℕ → Bool) → Arr
  ql : ℕ → ℕ
  qr : ℕ → ℕ
  K : ℕ → ℕ
  tpos : ℕ → ℕ
  tval : ℕ → Bool → ℤ

/-- A range-LIS gadget for the `C × R` matrix `M`: gadget data with the three properties
the reduction uses. -/
structure Gadget (C R : ℕ) (M : ℕ → ℕ → Bool) extends GadgetData where
  /-- the gadget formula: query `j` answers `K j + max_i (M j i + v i)` -/
  formula : ∀ v j, j < C → rangeLis (arr v) (ql j) (qr j) = K j + maxPlus R (M j) v
  /-- changing coordinate `i` of the vector is one point assignment -/
  toggle : ∀ v i b, i < R →
    arr (Function.update v i b) = (arr v).set (tpos i) (some (tval i b))
  /-- the assigned position is a position of the array, so the assignment is a real point
  assignment and not a no-op of `List.set` (added 2026-11-10, AGENT_REVIEW6 F3) -/
  tpos_lt : ∀ v i, i < R → tpos i < (arr v).length
  /-- the array depends on `v` only through its first `R` coordinates -/
  ext : ∀ v v', (∀ i, i < R → v i = v' i) → arr v = arr v'

/-- The assignments that turn the array of `vOld` into the array of `vNew`: one per
coordinate (below `R`) that differs. -/
def assignOps (R : ℕ) (G : GadgetData) (vOld vNew : ℕ → Bool) : List Op :=
  ((List.range R).filter (fun i => vOld i != vNew i)).map
    (fun i => Op.assign (G.tpos i) (G.tval i (vNew i)))

/-- The rows selected by `u`. -/
def queryIdx (C : ℕ) (u : ℕ → Bool) : List ℕ := (List.range C).filter (fun j => u j)

/-- One query per selected row. -/
def queryOps (C : ℕ) (G : GadgetData) (u : ℕ → Bool) : List Op :=
  (queryIdx C u).map (fun j => Op.query (G.ql j) (G.qr j))

/-- The transcript for one pair `(u, vNew)` when the array currently encodes `vOld`. -/
def roundOps (C R : ℕ) (G : GadgetData) (vOld u vNew : ℕ → Bool) : List Op :=
  assignOps R G vOld vNew ++ queryOps C G u

/-- The output bit: 1 iff some query reached its constant plus 2. -/
def decode (C : ℕ) (G : GadgetData) (u : ℕ → Bool) (answers : List ℕ) : Bool :=
  ((queryIdx C u).zip answers).any (fun p => decide (G.K p.1 + 2 ≤ p.2))

/-- The reduction, online: the array is threaded through the rounds, and the bit of each
pair is decoded from the answers of its own round. `a` is the current array, `vOld` the
vector it encodes. -/
def oumvRun (C R : ℕ) (G : GadgetData) :
    Arr → (ℕ → Bool) → List ((ℕ → Bool) × (ℕ → Bool)) → List Bool
  | _, _, [] => []
  | a, vOld, (u, v) :: ps =>
    decode C G u (runOps a (roundOps C R G vOld u v)).2 ::
      oumvRun C R G (runOps a (roundOps C R G vOld u v)).1 v ps

/-- The whole transcript of the reduction. -/
def oumvOps (C R : ℕ) (G : GadgetData) :
    (ℕ → Bool) → List ((ℕ → Bool) × (ℕ → Bool)) → List Op
  | _, [] => []
  | vOld, (u, v) :: ps => roundOps C R G vOld u v ++ oumvOps C R G v ps

variable {C R : ℕ} {M : ℕ → ℕ → Bool}

/-! ### `maxPlus` -/

theorem le_maxPlus {R : ℕ} (row v : ℕ → Bool) {i : ℕ} (hi : i < R) :
    (row i).toNat + (v i).toNat ≤ maxPlus R row v :=
  le_foldr_max_nat (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

theorem maxPlus_le {R B : ℕ} (row v : ℕ → Bool)
    (h : ∀ i, i < R → (row i).toNat + (v i).toNat ≤ B) : maxPlus R row v ≤ B :=
  foldr_max_le (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (List.mem_range.1 hi))

theorem exists_maxPlus {R : ℕ} (hR : 0 < R) (row v : ℕ → Bool) :
    ∃ i, i < R ∧ maxPlus R row v = (row i).toNat + (v i).toNat := by
  rcases foldr_max_nat_mem_or_zero
      ((List.range R).map (fun i => (row i).toNat + (v i).toNat)) with h | h
  · refine ⟨0, hR, ?_⟩
    have := le_maxPlus row v hR
    unfold maxPlus at this ⊢
    omega
  · obtain ⟨i, hi, hi'⟩ := List.mem_map.1 h
    exact ⟨i, List.mem_range.1 hi, hi'.symm⟩

/-- `max_i (row i + v i) = 2` iff some coordinate has both bits set. -/
theorem maxPlus_eq_two_iff (R : ℕ) (row v : ℕ → Bool) :
    2 ≤ maxPlus R row v ↔ ∃ i, i < R ∧ row i = true ∧ v i = true := by
  constructor
  · intro h
    by_contra hc
    have : maxPlus R row v ≤ 1 := maxPlus_le row v (fun i hi => by
      cases hr : row i <;> cases hv : v i <;> simp
      exact hc ⟨i, hi, hr, hv⟩)
    omega
  · rintro ⟨i, hi, hr, hv⟩
    have := le_maxPlus row v hi
    simpa [hr, hv] using this

/-! ### Running the transcript -/

/-- Apply the changes of the listed coordinates. -/
def applyV (vNew : ℕ → Bool) (is : List ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  is.foldl (fun w i => Function.update w i (vNew i)) w

theorem applyV_apply (vNew : ℕ → Bool) (is : List ℕ) (w : ℕ → Bool) (i : ℕ) :
    applyV vNew is w i = if i ∈ is then vNew i else w i := by
  induction is generalizing w with
  | nil => simp [applyV]
  | cons k is ih =>
    change applyV vNew is (Function.update w k (vNew k)) i = _
    rw [ih]
    by_cases h1 : i ∈ is
    · simp [h1]
    · by_cases h2 : i = k
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem runOps_assigns (G : Gadget C R M) (vNew : ℕ → Bool) (rest : List Op) :
    ∀ (is : List ℕ) (w : ℕ → Bool), (∀ i ∈ is, i < R) →
      runOps (G.arr w) (is.map (fun i => Op.assign (G.tpos i) (G.tval i (vNew i))) ++ rest) =
        runOps (G.arr (applyV vNew is w)) rest := by
  intro is
  induction is with
  | nil => intro w _; rfl
  | cons k is ih =>
    intro w h
    simp only [List.map_cons, List.cons_append, runOps]
    rw [← G.toggle w k (vNew k) (h k (by simp)), ih _ (fun i hi => h i (by simp [hi]))]
    rfl

theorem runOps_queries (ql qr : ℕ → ℕ) (a : Arr) :
    ∀ js : List ℕ, runOps a (js.map (fun j => Op.query (ql j) (qr j))) =
      (a, js.map (fun j => rangeLis a (ql j) (qr j))) := by
  intro js
  induction js with
  | nil => rfl
  | cons j js ih =>
    change ((runOps a _).1, rangeLis a (ql j) (qr j) :: (runOps a _).2) = _
    rw [ih]; rfl

theorem zip_map_self {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map (fun x => (x, f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- One round: starting from the array of `vOld`, the transcript leaves the array of `vNew`
and its answers decode to `uᵀ M vNew`. -/
theorem round_correct (G : Gadget C R M) (vOld u vNew : ℕ → Bool) :
    (runOps (G.arr vOld) (roundOps C R G.toGadgetData vOld u vNew)).1 = G.arr vNew ∧
      decode C G.toGadgetData u (runOps (G.arr vOld) (roundOps C R G.toGadgetData vOld u vNew)).2 =
        uMv C R M u vNew := by
  have harr : G.arr (applyV vNew ((List.range R).filter (fun i => vOld i != vNew i)) vOld) =
      G.arr vNew := by
    refine G.ext _ _ (fun i hi => ?_)
    rw [applyV_apply]
    by_cases h : vOld i = vNew i
    · simp [h]
    · simp [h, hi]
  have hrun : runOps (G.arr vOld) (roundOps C R G.toGadgetData vOld u vNew) =
      (G.arr vNew, (queryIdx C u).map (fun j => rangeLis (G.arr vNew) (G.ql j) (G.qr j))) := by
    unfold roundOps assignOps
    rw [runOps_assigns G vNew _ _ _ (fun i hi => List.mem_range.1 (List.mem_filter.1 hi).1),
      harr]
    exact runOps_queries _ _ _ _
  rw [hrun]
  refine ⟨rfl, ?_⟩
  simp only [decode, zip_map_self, List.any_map, queryIdx, List.any_filter, uMv]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Function.comp, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hu, hK⟩
    rw [G.formula vNew j hj] at hK
    obtain ⟨i, hi, hm, hv⟩ := (maxPlus_eq_two_iff R (M j) vNew).1 (by omega)
    exact ⟨j, hj, hu, i, hi, hm, hv⟩
  · rintro ⟨j, hj, hu, i, hi, hm, hv⟩
    refine ⟨j, hj, hu, ?_⟩
    rw [G.formula vNew j hj]
    have := (maxPlus_eq_two_iff R (M j) vNew).2 ⟨i, hi, hm, hv⟩
    omega

/-- **Correctness of the reduction.** Run against the specification from the array of `v₀`,
the reduction outputs `uᵀ M v` for every pair, in order. -/
theorem oumv_correct (G : Gadget C R M) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvRun C R G.toGadgetData (G.arr v₀) v₀ ps = ps.map (fun p => uMv C R M p.1 p.2) := by
  induction ps generalizing v₀ with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    have h := round_correct G v₀ u v
    change decode C G.toGadgetData u (runOps (G.arr v₀) (roundOps C R G.toGadgetData v₀ u v)).2 ::
      oumvRun C R G.toGadgetData (runOps (G.arr v₀) (roundOps C R G.toGadgetData v₀ u v)).1 v ps = _
    rw [h.1, h.2, ih v]
    rfl

/-- The assigned position holds the value of the current coordinate: `A[tpos i] = tval i (v i)`
(AGENT_REVIEW6 F3; from `toggle` at `b = v i` and `tpos_lt`). -/
theorem gadget_get_tpos (G : Gadget C R M) (v : ℕ → Bool) (i : ℕ) (hi : i < R) :
    get (G.arr v) (G.tpos i) = some (G.tval i (v i)) := by
  have h := G.toggle v i (v i) hi
  rw [Function.update_eq_self] at h
  have hlt := G.tpos_lt v i hi
  rw [h, get, List.getElem?_set_self hlt]
  rfl

/-! ### One transcript: correctness, cost and online-ness are about the same run

Added 2026-11-10 in answer to AGENT_REVIEW6 F2. `runOps_append`, `roundAnswers`,
`oumvOps_answers`, `oumvRun_eq_decode` and `oumvRun_prefix` are the reviewer's, copied from
`review6_witnesses/RedLink.lean` (statements and proofs unchanged). `oumvOps_prefix` and
`oumv_transcript` are new. -/

theorem runOps_append (a : Arr) (o₁ o₂ : List Op) :
    runOps a (o₁ ++ o₂) =
      ((runOps (runOps a o₁).1 o₂).1, (runOps a o₁).2 ++ (runOps (runOps a o₁).1 o₂).2) := by
  induction o₁ generalizing a with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | assign p y => simpa [runOps] using ih (a.set p (some y))
    | query l r => simp [runOps, ih a]

/-- The answers of each round when the rounds are run one after the other from array `a`
(which encodes `vOld`). -/
def roundAnswers (C R : ℕ) (G : GadgetData) :
    Arr → (ℕ → Bool) → List ((ℕ → Bool) × (ℕ → Bool)) → List (List ℕ)
  | _, _, [] => []
  | a, vOld, (u, v) :: ps =>
    (runOps a (roundOps C R G vOld u v)).2 ::
      roundAnswers C R G (runOps a (roundOps C R G vOld u v)).1 v ps

/-- The flat transcript `oumvOps` (the one `oumv_cost_le` counts) produces exactly the
per-round answers, in order. Holds for any gadget data. -/
theorem oumvOps_answers (C R : ℕ) (G : GadgetData) (a : Arr) (vOld : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    (runOps a (oumvOps C R G vOld ps)).2 = (roundAnswers C R G a vOld ps).flatten := by
  induction ps generalizing a vOld with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    simp only [oumvOps, roundAnswers, List.flatten_cons, runOps_append, ih]

/-- `oumvRun` (the one `oumv_correct` is about) decodes round `t` from the answers of round
`t` only, using `u_t` and the constants `K`. -/
theorem oumvRun_eq_decode (C R : ℕ) (G : GadgetData) (a : Arr) (vOld : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvRun C R G a vOld ps =
      List.zipWith (fun p ans => decode C G p.1 ans) ps (roundAnswers C R G a vOld ps) := by
  induction ps generalizing a vOld with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    simp only [oumvRun, roundAnswers, List.zipWith_cons_cons, ih]

/-- **Online, outputs**: the output for the first pairs does not depend on the later pairs. -/
theorem oumvRun_prefix (C R : ℕ) (G : GadgetData) (a : Arr) (vOld : ℕ → Bool)
    (ps qs : List ((ℕ → Bool) × (ℕ → Bool))) :
    (oumvRun C R G a vOld (ps ++ qs)).take ps.length = oumvRun C R G a vOld ps := by
  induction ps generalizing a vOld with
  | nil => simp [oumvRun]
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    simp only [List.cons_append, oumvRun, List.length_cons, List.take_succ_cons, ih]

/-- **Online, operations**: the transcript for the first pairs is a prefix of the transcript
for all pairs (the operations issued for pair `t` do not depend on later pairs; they never
depend on an answer, since `oumvOps` does not take answers). -/
theorem oumvOps_prefix (C R : ℕ) (G : GadgetData) (vOld : ℕ → Bool)
    (ps qs : List ((ℕ → Bool) × (ℕ → Bool))) :
    oumvOps C R G vOld ps <+: oumvOps C R G vOld (ps ++ qs) := by
  induction ps generalizing vOld with
  | nil => exact List.nil_prefix
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    simp only [List.cons_append, oumvOps]
    exact (List.prefix_append_right_inj _).2 (ih v)

/-! ### Accounting -/

theorem numAssign_append (l₁ l₂ : List Op) :
    numAssign (l₁ ++ l₂) = numAssign l₁ + numAssign l₂ := by
  simp [numAssign, List.countP_append]

theorem numQuery_append (l₁ l₂ : List Op) :
    numQuery (l₁ ++ l₂) = numQuery l₁ + numQuery l₂ := by
  simp [numQuery, List.countP_append]

theorem count_assignOps (G : GadgetData) (vOld vNew : ℕ → Bool) :
    numAssign (assignOps R G vOld vNew) =
        ((List.range R).filter (fun i => vOld i != vNew i)).length ∧
      numQuery (assignOps R G vOld vNew) = 0 := by
  unfold assignOps numAssign numQuery
  generalize (List.range R).filter (fun i => vOld i != vNew i) = l
  induction l with
  | nil => simp
  | cons x l ih => simp [ih.1, ih.2]

theorem count_queryOps (G : GadgetData) (u : ℕ → Bool) :
    numAssign (queryOps C G u) = 0 ∧ numQuery (queryOps C G u) = (queryIdx C u).length := by
  unfold queryOps numAssign numQuery
  generalize queryIdx C u = l
  induction l with
  | nil => simp
  | cons x l ih => simp [ih.1, ih.2]

/-- Exactly one assignment per changed coordinate. -/
theorem round_numAssign_eq (C R : ℕ) (G : GadgetData) (vOld u vNew : ℕ → Bool) :
    numAssign (roundOps C R G vOld u vNew) =
      ((List.range R).filter (fun i => vOld i != vNew i)).length := by
  rw [roundOps, numAssign_append, (count_assignOps _ _ _).1, (count_queryOps _ _).1]; rfl

/-- At most `R` assignments per pair. -/
theorem round_numAssign_le (C R : ℕ) (G : GadgetData) (vOld u vNew : ℕ → Bool) :
    numAssign (roundOps C R G vOld u vNew) ≤ R := by
  rw [round_numAssign_eq]
  exact (List.length_filter_le _ _).trans (by simp)

/-- At most `C` queries per pair (exactly one per selected row). -/
theorem round_numQuery_le (C R : ℕ) (G : GadgetData) (vOld u vNew : ℕ → Bool) :
    numQuery (roundOps C R G vOld u vNew) ≤ C := by
  rw [roundOps, numQuery_append, (count_assignOps _ _ _).2, (count_queryOps _ _).2, queryIdx]
  exact (Nat.zero_add _).le.trans ((List.length_filter_le _ _).trans (by simp))

/-- Per pair the reduction costs at most `R·U + C·Q`. -/
theorem round_cost_le (C R : ℕ) (G : GadgetData) (U Q : ℕ) (vOld u vNew : ℕ → Bool) :
    opsCost U Q (roundOps C R G vOld u vNew) ≤ R * U + C * Q := by
  unfold opsCost
  have h1 := Nat.mul_le_mul_left U (round_numAssign_le C R G vOld u vNew)
  have h2 := Nat.mul_le_mul_left Q (round_numQuery_le C R G vOld u vNew)
  rw [Nat.mul_comm R U, Nat.mul_comm C Q]
  exact Nat.add_le_add h1 h2

/-- **Accounting.** Over `n₃` pairs the reduction costs at most `n₃ · (R·U + C·Q)`. -/
theorem oumv_cost_le (C R : ℕ) (G : GadgetData) (U Q : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    opsCost U Q (oumvOps C R G v₀ ps) ≤ ps.length * (R * U + C * Q) := by
  induction ps generalizing v₀ with
  | nil => simp [oumvOps, opsCost, numAssign, numQuery]
  | cons p ps ih =>
    obtain ⟨u, v⟩ := p
    have h1 := round_cost_le C R G U Q v₀ u v
    have h2 := ih v
    change opsCost U Q (roundOps C R G v₀ u v ++ oumvOps C R G v ps) ≤ _
    unfold opsCost at *
    rw [numAssign_append, numQuery_append, List.length_cons, Nat.add_mul, Nat.one_mul,
      Nat.mul_add, Nat.mul_add]
    omega

/-- **One transcript.** For the flat transcript `oumvOps` run against the specification
from the array of `v₀`: (1) its answers are the per-round answers in order; (2) decoding
round `t` from the answers of round `t` gives `u_tᵀ M v_t` for every pair; (3) it costs at
most `n₃ · (R·U + C·Q)`. So the transcript whose cost is bounded is the one whose answers
decode to the OuMv outputs (AGENT_REVIEW6 F2). -/
theorem oumv_transcript (G : Gadget C R M) (U Q : ℕ) (v₀ : ℕ → Bool)
    (ps : List ((ℕ → Bool) × (ℕ → Bool))) :
    (runOps (G.arr v₀) (oumvOps C R G.toGadgetData v₀ ps)).2 =
        (roundAnswers C R G.toGadgetData (G.arr v₀) v₀ ps).flatten ∧
      List.zipWith (fun p ans => decode C G.toGadgetData p.1 ans) ps
          (roundAnswers C R G.toGadgetData (G.arr v₀) v₀ ps) =
        ps.map (fun p => uMv C R M p.1 p.2) ∧
      opsCost U Q (oumvOps C R G.toGadgetData v₀ ps) ≤ ps.length * (R * U + C * Q) :=
  ⟨oumvOps_answers C R _ _ v₀ ps, by rw [← oumvRun_eq_decode]; exact oumv_correct G v₀ ps,
    oumv_cost_le C R _ U Q v₀ ps⟩

end RangeLIS.Lower
