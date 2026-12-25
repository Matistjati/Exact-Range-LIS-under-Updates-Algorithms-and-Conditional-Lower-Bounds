import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma R: partial rebuilding of the weight-balanced key tree, as a count (goal 4)

Prose: `research/2026-11-11-transposed-tree/PROOF.md` §3 ("Lemma R", "Consequence"),
`REVIEW_proof.md` §3. Self-contained: nothing here refers to kernels; it is the counting
argument that bounds how many insert phases the rebuilds spend.

**The model, in three pieces** (statement-level definitions, NEEDS REVIEW: `WTree`, `WTree.size`,
`WTree.depth`, `WTree.WB`, `LEvent`, `ledgerStep`, `ledgerRun`, `rebuiltSize`, `incSize`,
`incCount`, `LValid`).

1. *One node* (`lemmaR`). A node is created balanced: its children have sizes `L₀, R₀ ≥ 1`
   differing by at most one (a rebuild makes `⌈m₀/2⌉, ⌊m₀/2⌋`; a leaf split makes `1, 1`). Since
   then, `iL`, `iR` leaves were inserted and `dL`, `dR` removed below its left / right child,
   and its children now have sizes `L, R ≥ 1` (empty leaves are removed, so a child is never
   empty): `L + dL = L₀ + iL`, `R + dR = R₀ + iR`. Its counter is `cnt = iL + iR + dL + dR`.
   If it violates the 2/3 rule (`3 · max(L, R) > 2 (L + R)`) then `L + R ≤ 11 cnt + 3`,
   `cnt ≥ 1` and `L + R ≤ 14 cnt`.
2. *Depth* (`wb_depth`). A tree in which every internal node satisfies the 2/3 rule has
   `(3/2)^depth ≤ size`, stated as `3^depth ≤ size · 2^depth`.
3. *The charging ledger* (`ledger_total`, `ledger_per_assignment`). Counters `c : ι → ℕ` on a
   finite set of node names. `inc S` adds one to the counter of every node of `S` (the ancestors
   of one changed leaf); `rebuild v D m` rebuilds the subtree of `v` with `m` leaves and resets
   the counters of `v` and of the set `D` (its other nodes, created fresh). A rebuild is *valid*
   when `m ≤ 14 · c v` at that moment: this is what `lemmaR` gives for a violating node whose
   ledger counter is its `cnt` (`lemmaR_valid`). Theorem: along any valid event sequence from
   all-zero counters, the leaves rebuilt in total are at most `14 ·` the total size of the
   `inc` sets. Corollary: with at most `2T` increments of at most `h + 1` nodes each (`T`
   assignments, each removing and inserting one leaf, `h` the depth), at most
   `28 (h + 1) T` insert phases are spent in rebuilds, and with a per-phase bound `P` (for the
   transposed tree: `tree_cost_le` of R4 on the rebuilt subtree, any shape) at most
   `28 (h + 1) T · P` oracle calls.

**Not modelled.** That the real structure's counters are exactly the ledger's (each leaf change
increments the counters of exactly its ancestors; a rebuild resets exactly the rebuilt subtree;
the rebuild chosen is the highest violating node on each path, so every rebuilt node violates
and has `cnt` as in piece 1) is by reading; the tree shape itself is not simulated in Lean
(the Python mirror `research/2026-11-11-transposed-tree/review_proof/r_lemmaR.py` simulates it).
Time, and the work of a rebuild beyond its insert phases, are not modelled.
-/

namespace RangeLIS

/-! ### 1. One node -/

/-- **Lemma R** (PROOF.md §3). A node created balanced that now violates the 2/3 rule has
`L + R ≤ 11 · cnt + 3`; since both children are nonempty, `cnt ≥ 1` and `L + R ≤ 14 · cnt`. -/
theorem lemmaR (L₀ R₀ L R iL iR dL dR : ℕ) (hbal : L₀ ≤ R₀ + 1 ∧ R₀ ≤ L₀ + 1)
    (hL : L + dL = L₀ + iL) (hR : R + dR = R₀ + iR) (hL1 : 1 ≤ L) (hR1 : 1 ≤ R)
    (hviol : 2 * (L + R) < 3 * max L R) :
    L + R ≤ 11 * (iL + iR + dL + dR) + 3 ∧ 1 ≤ iL + iR + dL + dR ∧
      L + R ≤ 14 * (iL + iR + dL + dR) := by
  rcases le_total L R with h | h
  · rw [max_eq_right h] at hviol
    refine ⟨by omega, by omega, by omega⟩
  · rw [max_eq_left h] at hviol
    refine ⟨by omega, by omega, by omega⟩

/-! ### 2. Depth of a weight-balanced tree -/

/-- A full binary tree (shape only). -/
inductive WTree where
  | leaf : WTree
  | node : WTree → WTree → WTree

/-- Number of leaves. -/
def WTree.size : WTree → ℕ
  | .leaf => 1
  | .node l r => l.size + r.size

/-- Depth (a leaf has depth 0). -/
def WTree.depth : WTree → ℕ
  | .leaf => 0
  | .node l r => max l.depth r.depth + 1

/-- The 2/3 rule at every internal node. -/
def WTree.WB : WTree → Prop
  | .leaf => True
  | .node l r => 3 * l.size ≤ 2 * (l.size + r.size) ∧ 3 * r.size ≤ 2 * (l.size + r.size) ∧
      l.WB ∧ r.WB

/-- **Depth of a weight-balanced tree**: `(3/2)^depth ≤ size`, i.e. `depth ≤ log_{3/2} size`. -/
theorem wb_depth : ∀ t : WTree, t.WB → 3 ^ t.depth ≤ t.size * 2 ^ t.depth
  | .leaf, _ => by simp [WTree.depth, WTree.size]
  | .node l r, ⟨hl, hr, hwl, hwr⟩ => by
    have il := wb_depth l hwl
    have ir := wb_depth r hwr
    simp only [WTree.depth, WTree.size] at *
    rcases le_total l.depth r.depth with h | h
    · rw [max_eq_right h, pow_succ, pow_succ]
      calc 3 ^ r.depth * 3 ≤ r.size * 2 ^ r.depth * 3 := Nat.mul_le_mul_right _ ir
        _ = 3 * r.size * 2 ^ r.depth := by ring
        _ ≤ 2 * (l.size + r.size) * 2 ^ r.depth := Nat.mul_le_mul_right _ hr
        _ = (l.size + r.size) * (2 ^ r.depth * 2) := by ring
    · rw [max_eq_left h, pow_succ, pow_succ]
      calc 3 ^ l.depth * 3 ≤ l.size * 2 ^ l.depth * 3 := Nat.mul_le_mul_right _ il
        _ = 3 * l.size * 2 ^ l.depth := by ring
        _ ≤ 2 * (l.size + r.size) * 2 ^ l.depth := Nat.mul_le_mul_right _ hl
        _ = (l.size + r.size) * (2 ^ l.depth * 2) := by ring

/-! ### 3. The charging ledger -/

/-- One ledger event: `inc S` (one leaf changed; `S` its ancestors), or `rebuild v D m` (the
subtree of `v`, with `m` leaves, rebuilt; `v` and the nodes `D` get fresh counters). -/
inductive LEvent (ι : Type*) where
  | inc : Finset ι → LEvent ι
  | rebuild : ι → Finset ι → ℕ → LEvent ι

variable {ι : Type*} [DecidableEq ι]

/-- The counters after one event. -/
def ledgerStep (c : ι → ℕ) : LEvent ι → (ι → ℕ)
  | .inc S => fun u => c u + if u ∈ S then 1 else 0
  | .rebuild v D _ => fun u => if u = v ∨ u ∈ D then 0 else c u

/-- The counters after a sequence of events. -/
def ledgerRun (c : ι → ℕ) : List (LEvent ι) → (ι → ℕ)
  | [] => c
  | e :: es => ledgerRun (ledgerStep c e) es

/-- Every rebuild is valid: `m ≤ 14 · c v` at the moment it happens. -/
def LValid (c : ι → ℕ) : List (LEvent ι) → Prop
  | [] => True
  | .inc S :: es => LValid (ledgerStep c (.inc S)) es
  | .rebuild v D m :: es => m ≤ 14 * c v ∧ LValid (ledgerStep c (.rebuild v D m)) es

/-- Total number of leaves rebuilt (= insert phases spent in rebuilds). -/
def rebuiltSize : List (LEvent ι) → ℕ
  | [] => 0
  | .inc _ :: es => rebuiltSize es
  | .rebuild _ _ m :: es => m + rebuiltSize es

/-- Total size of the increments. -/
def incSize : List (LEvent ι) → ℕ
  | [] => 0
  | .inc S :: es => S.card + incSize es
  | .rebuild _ _ _ :: es => incSize es

/-- Number of `inc` events (leaf changes). -/
def incCount : List (LEvent ι) → ℕ
  | [] => 0
  | .inc _ :: es => 1 + incCount es
  | .rebuild _ _ _ :: es => incCount es

omit [DecidableEq ι] in
/-- A rebuilt node of Lemma R is a valid ledger rebuild when its ledger counter is its `cnt`. -/
theorem lemmaR_valid (c : ι → ℕ) (v : ι) (L₀ R₀ L R iL iR dL dR : ℕ)
    (hbal : L₀ ≤ R₀ + 1 ∧ R₀ ≤ L₀ + 1) (hL : L + dL = L₀ + iL) (hR : R + dR = R₀ + iR)
    (hL1 : 1 ≤ L) (hR1 : 1 ≤ R) (hviol : 2 * (L + R) < 3 * max L R)
    (hcnt : c v = iL + iR + dL + dR) : L + R ≤ 14 * c v := by
  rw [hcnt]; exact (lemmaR L₀ R₀ L R iL iR dL dR hbal hL hR hL1 hR1 hviol).2.2

variable [Fintype ι]

theorem ledgerStep_inc_sum (c : ι → ℕ) (S : Finset ι) :
    ∑ u, ledgerStep c (.inc S) u = ∑ u, c u + S.card := by
  simp only [ledgerStep, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  simp

theorem ledgerStep_rebuild_sum (c : ι → ℕ) (v : ι) (D : Finset ι) (m : ℕ) :
    ∑ u, ledgerStep c (.rebuild v D m) u + c v ≤ ∑ u, c u := by
  simp only [ledgerStep]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  simp only [true_or, ite_true, zero_add]
  have : ∑ u ∈ Finset.univ.erase v, (if u = v ∨ u ∈ D then 0 else c u) ≤
      ∑ u ∈ Finset.univ.erase v, c u :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> omega
  omega

/-- **The ledger** (`ledger_total`): along any valid event sequence,
`14 · Φ_end + (leaves rebuilt) ≤ 14 · Φ_start + 14 · (total increment size)`, where `Φ` is the
sum of the counters. From all-zero counters: leaves rebuilt `≤ 14 ·` total increment size. -/
theorem ledger_total : ∀ (es : List (LEvent ι)) (c : ι → ℕ), LValid c es →
    14 * ∑ u, ledgerRun c es u + rebuiltSize es ≤ 14 * ∑ u, c u + 14 * incSize es
  | [], c, _ => by simp [ledgerRun, rebuiltSize, incSize]
  | .inc S :: es, c, hv => by
    have ih := ledger_total es (ledgerStep c (.inc S)) (by unfold LValid at hv; exact hv)
    rw [ledgerStep_inc_sum] at ih
    simp only [ledgerRun, rebuiltSize, incSize]
    linarith
  | .rebuild v D m :: es, c, ⟨hm, hv⟩ => by
    have ih := ledger_total es (ledgerStep c (.rebuild v D m)) hv
    have hs := ledgerStep_rebuild_sum c v D m
    simp only [ledgerRun, rebuiltSize, incSize]
    nlinarith

omit [DecidableEq ι] [Fintype ι] in
theorem incSize_le (h : ℕ) : ∀ es : List (LEvent ι),
    (∀ S, LEvent.inc S ∈ es → S.card ≤ h + 1) → incSize es ≤ incCount es * (h + 1)
  | [], _ => by simp [incSize]
  | .inc S :: es, hS => by
    have := incSize_le h es fun S' hS' => hS S' (List.mem_cons_of_mem _ hS')
    have h1 := hS S List.mem_cons_self
    simp only [incSize, incCount]
    nlinarith
  | .rebuild _ _ _ :: es, hS => by
    simp only [incSize, incCount]
    exact incSize_le h es fun S' hS' => hS S' (List.mem_cons_of_mem _ hS')

/-- **Rebuild cost per assignment** (`ledger_per_assignment`). From all-zero counters, if every
leaf change increments at most `h + 1` counters (its ancestors; `h` the depth) and there are at
most `2T` leaf changes (`T` assignments), then the rebuilds spend at most `28 (h + 1) T` insert
phases, and at most `28 (h + 1) T · P` oracle calls if each insert phase costs at most `P`. -/
theorem ledger_per_assignment (es : List (LEvent ι)) (hv : LValid (fun _ => 0) es) (h T P : ℕ)
    (hS : ∀ S, LEvent.inc S ∈ es → S.card ≤ h + 1) (hT : incCount es ≤ 2 * T) :
    rebuiltSize es ≤ 28 * (h + 1) * T ∧ rebuiltSize es * P ≤ 28 * (h + 1) * T * P := by
  have h1 := ledger_total es (fun _ => 0) hv
  have h2 := incSize_le h es hS
  simp only [Finset.sum_const_zero, mul_zero, zero_add] at h1
  have h3 : rebuiltSize es ≤ 28 * (h + 1) * T := by nlinarith
  exact ⟨h3, Nat.mul_le_mul_right _ h3⟩

end RangeLIS
