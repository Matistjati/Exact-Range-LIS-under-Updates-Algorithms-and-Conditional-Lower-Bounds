import RangeLIS.KTreeFoldDefs

/-!
# R4 without a run-wide key universe (definitions only)

Trusted surface for closing R4's universe gap. Prose and Python tests:
`research/2026-11-10-r4-online-keys/` (README.md §2, HANDOFF.md "Lean statements" S1–S6).

The Lean model of R4 (`KTreeDefs.lean`) indexes keys by a universe `ks` (grid index `i ≥ 1` is
the key `ks[i−1]`, `0` is `−∞`, `N + 1` is "never"); the real structure stores keys. This file
says what the stored data are in key terms, and how a run proceeds with a universe local to each
step:

* `kPres`, `kTop`, `kPoints`, `kUnm`, `belowTop`: the stored present-key points `(s, φ(s))`
  (keys, `⊤` for "never") and the unmatched present columns, read off a universe (the
  definitions of the experiment's HANDOFF, verbatim). `kTop ks 0` reads `ks[0]`; index `0` is
  never a death (`φ(s) ≥ s ≥ 1`), so this case is never used.
* `keySet`, `keyDeath`, `keyLam`: the same objects defined from the points alone, without any
  universe: the death of a present key `x` is the least key `y ≥ x` of the points at which the
  window `[x, y]` is no longer than `(x, y]` (`⊤` if none); its `λ` is the least threshold `a`
  (`⊥` or a key of the points), `a < x`, at which `(a, x]` is longer than `(a, x)`, and `x` if
  there is none.
* `stPoints`, `stUnm`, `SamePts`: the key-level points that a stored tree (`STree`) holds at every
  node, under a universe; two stored trees under two universes hold the same points.
* `kLocal A B`: the local universe of a step from `A` to `B`, the sorted keys of the two arrays
  (at most `n + 1` keys when `B` is one assignment away from `A`).
* `topIdx`, `botIdx`, `kMovePhi`, `kMoveLam`, `kMove`: **the transport of a stored tree between
  universes**, a re-indexing. A grid index `i` of the new universe `ks'` whose key `x` is in the
  old universe `ks` gets the old value at `x`'s old index, translated to `ks'` through its key
  (`φ` through `kTop`/`topIdx`, `λ` through `kAt`/`botIdx`); an index whose key is not in `ks`
  gets the self-loop `i`. In the real structure there is nothing to transport: it stores keys,
  and `kMove` changes no key-level point (`kMove_points`, `KTreeUnivMove.lean`).
* `kOnStep`, `kOnStepCost`, `kOnline`, `kOnInit`: **the run with keys arriving online.** Each
  assignment moves the stored tree from the previous step's universe to the local universe of
  this step (the keys of the current array and of the array after the assignment) and runs
  `kStep` there. The structure starts from `kBuild` over the keys of `a₀`. `kOnStepCost` is
  `kStepCost` of that step; the transport is not charged (it is free in the real structure, as
  said above, and in the model it reads no window value).
-/

namespace RangeLIS

/-! ### Stored points in key terms, read off a universe (HANDOFF S1–S4) -/

/-- Grid index → key, or `⊤` past the universe (`N + 1` = "never"). -/
def kTop (ks : List Key) (j : ℕ) : WithTop Key :=
  match ks[j - 1]? with
  | some k => (k : WithTop Key)
  | none => ⊤

/-- Is grid index `i ≥ 1` the key of a point of `D`? -/
def kPres (D : List Pt) (ks : List Key) (i : ℕ) : Bool :=
  decide (1 ≤ i) && D.any (fun p => decide (some (key p) = ks[i - 1]?))

/-- What the real structure stores for `D`: `(s, φ(s))` over present keys only. -/
def kPoints (τ : ℕ) (D : List Pt) (ks : List Key) : Finset (WithBot Key × WithTop Key) :=
  ((Finset.Icc 1 ks.length).filter (fun i => kPres D ks i)).image
    (fun i => (kAt ks i, kTop ks (kPhi (gridC τ D ks) ks.length i)))

/-- The unmatched present columns (the stored `(−∞, r)` points). -/
def kUnm (τ : ℕ) (D : List Pt) (ks : List Key) : Finset (WithBot Key) :=
  ((Finset.Icc 1 ks.length).filter
    (fun r => kPres D ks r ∧ kLam (gridC τ D ks) r = 0)).image (kAt ks)

/-- `b < d` for a threshold `b` and a death `d` (`⊤` is above everything). -/
def belowTop (b : WithBot Key) (d : WithTop Key) : Bool :=
  match d with
  | some k => decide (b < (k : WithBot Key))
  | none => true

/-! ### The same objects without a universe -/

/-- The keys of the points. -/
def keySet (D : List Pt) : Finset Key := (D.map key).toFinset

/-- The death of the key `x` from the points alone: the least key `y ≥ x` of `D` with
`min(τ, LIS of the points with keys in [x, y]) ≤ min(τ, LIS of those in (x, y])`; `⊤` if none. -/
def keyDeath (τ : ℕ) (D : List Pt) (x : Key) : WithTop Key :=
  ((keySet D).filter (fun y => x ≤ y ∧
    capWin τ (D.filter (fun p => decide (x ≤ key p))) ⊥ y ≤ capWin τ D x y)).min

/-- `λ` of the key `x` from the points alone: the least threshold `a ∈ {⊥} ∪ keys(D)`, `a < x`,
with `min(τ, LIS in (a, x)) < min(τ, LIS in (a, x])`; `x` if there is none. -/
def keyLam (τ : ℕ) (D : List Pt) (x : Key) : WithBot Key :=
  WithTop.untopD (x : WithBot Key)
    ((insert ⊥ ((keySet D).image (fun y : Key => (y : WithBot Key)))).filter
      (fun a : WithBot Key => a < (x : WithBot Key) ∧
      capWin τ (D.filter (fun p => decide (key p ≠ x))) a x < capWin τ D a x)).min

/-! ### Key-level points of a stored tree -/

/-- The present-key points `(s, φ(s))` that a stored `φ` holds for the points `D`, under `ks`. -/
def stPoints (ks : List Key) (D : List Pt) (φ : ℕ → ℕ) : Finset (WithBot Key × WithTop Key) :=
  ((Finset.Icc 1 ks.length).filter (fun i => kPres D ks i)).image
    (fun i => (kAt ks i, kTop ks (φ i)))

/-- The unmatched present columns that a stored `λ` holds for `D`, under `ks`. -/
def stUnm (ks : List Key) (D : List Pt) (m : ℕ → ℕ) : Finset (WithBot Key) :=
  ((Finset.Icc 1 ks.length).filter (fun r => kPres D ks r ∧ m r = 0)).image (kAt ks)

/-- `st` (under `ks`) and `st'` (under `ks'`), both shaped like `t`, hold the same key-level
points and unmatched columns at every node and leaf. -/
def SamePts (ks ks' : List Key) : PTree → STree → STree → Prop
  | .leaf l, .leaf p m, .leaf p' m' =>
      stPoints ks l p = stPoints ks' l p' ∧ stUnm ks l m = stUnm ks' l m'
  | .node a b, .node p m sa sb, .node p' m' sa' sb' =>
      stPoints ks (a.pts ++ b.pts) p = stPoints ks' (a.pts ++ b.pts) p' ∧
      stUnm ks (a.pts ++ b.pts) m = stUnm ks' (a.pts ++ b.pts) m' ∧
      SamePts ks ks' a sa sa' ∧ SamePts ks ks' b sb sb'
  | _, _, _ => False

/-! ### The local universe of a step, and the transport -/

/-- The local universe of a step from `A` to `B`: the sorted keys of both arrays. -/
def kLocal (A B : Arr) : List Key :=
  ((pts A 0 (A.length - 1) ++ pts B 0 (B.length - 1)).map key).toFinset.sort (· ≤ ·)

/-- The grid index of a death in `ks`: `N + 1` for `⊤`, else the key's index. -/
def topIdx (ks : List Key) (d : WithTop Key) : ℕ :=
  match d with
  | some k => keyIdx ks k
  | none => ks.length + 1

/-- The grid index of a threshold in `ks`: `0` for `⊥`, else the key's index. -/
def botIdx (ks : List Key) (a : WithBot Key) : ℕ :=
  match a with
  | some k => keyIdx ks k
  | none => 0

/-- A stored `φ` under `ks`, re-indexed to `ks'`. -/
def kMovePhi (ks ks' : List Key) (φ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ ks'.length then
    if ks'[i - 1] ∈ ks then topIdx ks' (kTop ks (φ (keyIdx ks ks'[i - 1]))) else i
  else i

/-- A stored `λ` under `ks`, re-indexed to `ks'`. -/
def kMoveLam (ks ks' : List Key) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ ks'.length then
    if ks'[i - 1] ∈ ks then botIdx ks' (kAt ks (m (keyIdx ks ks'[i - 1]))) else i
  else i

/-- **The transport**: a stored tree under `ks`, re-indexed to `ks'`, node by node. -/
def kMove (ks ks' : List Key) : STree → STree
  | .leaf p m => .leaf (kMovePhi ks ks' p) (kMoveLam ks ks' m)
  | .node p m sa sb =>
      .node (kMovePhi ks ks' p) (kMoveLam ks ks' m) (kMove ks ks' sa) (kMove ks ks' sb)

/-! ### The run with keys arriving online -/

/-- One online assignment: move the stored tree to the step's local universe, then `kStep`
there. Returns the new universe and the new stored tree. -/
def kOnStep (τ : ℕ) (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) (st : STree) :
    List Key × STree :=
  (kLocal A (A.set op.1 op.2), kStep τ (kLocal A (A.set op.1 op.2)) A op
    (kMove ks (kLocal A (A.set op.1 op.2)) st))

/-- Oracle calls of one online assignment: `kStepCost` over the local universe. -/
def kOnStepCost (τ : ℕ) (ks : List Key) (A : Arr) (op : ℕ × Option ℤ) (st : STree) : ℕ :=
  kStepCost τ (kLocal A (A.set op.1 op.2)) A op (kMove ks (kLocal A (A.set op.1 op.2)) st)

/-- A run of assignments with keys arriving online, from the universe `ks` and stored tree `st`
of `A`. Returns the universe of the last step and the stored tree. -/
def kOnline (τ : ℕ) : List Key → Arr → List (ℕ × Option ℤ) → STree → List Key × STree
  | ks, _, [], st => (ks, st)
  | ks, A, op :: ops, st =>
      kOnline τ (kOnStep τ ks A op st).1 (A.set op.1 op.2) ops (kOnStep τ ks A op st).2

/-- The start: the keys of `a₀` and the true kernels over them. -/
def kOnInit (τ : ℕ) (a₀ : Arr) : List Key × STree :=
  (kLocal a₀ a₀, kBuild τ (kLocal a₀ a₀) (posTree a₀ 0 a₀.length))

end RangeLIS
