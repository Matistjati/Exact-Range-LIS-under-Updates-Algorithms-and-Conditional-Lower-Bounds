import RangeLIS.Spec

/-!
# The KS21 basket model (trusted model for Q7, Q8)

A brute-force model of the KS21 §3 basket scheme as `RESULT.md` §3 uses it, transcribed
from `verification/independent_audit/prefix_ks21_check.py` (class `Copy`). It is part of the trusted
surface of Q7/Q8 (`PLAN.md` §2): the theorems say something about KS21 only if this model
is KS21's scheme. Fixed slots, `none` = absent.

* `layer a₀ i`: the initial layer of slot `i` = LIS of `a₀` ending at `i` (`0` if absent).
* Boundary layers: `m ∈ [1, top]` with `m % w = res`, increasing (`bLayers`); all residues
  are allowed, not only "good" ones.
* A surviving original element has rank `k ≥ 1` if its layer is the `k`-th boundary layer,
  else rank `0`; it lies in basket `#{boundary layers < its layer}`.
* Deleting an element of nonzero rank fails the copy (answer `0` until rebuild).
* A new element at `(p, v)` goes to the lowest basket `t` such that no element of rank
  `t + 1` sits at a position `< p` with value `< v` (or to the last basket). New elements
  have rank `0`.
* `bScore s i` (`b'_i`): the longest chain of current elements ending at `i` that contains
  an element of each rank `1 … need i`, `need i = basket i + [rank i ≠ 0]`.
-/

namespace RangeLIS.Basket

open RangeLIS

/-- Initial layer: LIS of `a₀` ending at slot `i` (`0` if `i` is absent in `a₀`). -/
def layer (a₀ : Arr) (i : ℕ) : ℕ :=
  match get a₀ i with
  | none => 0
  | some v => lis ((vals (seg a₀ 0 i)).filter (· < v)) + 1

/-- The boundary layers `m ∈ [1, lis a₀]` with `m % w = res`, increasing. -/
def bLayers (a₀ : Arr) (w res : ℕ) : List ℕ :=
  (List.range' 1 (lis (vals a₀))).filter (fun m => m % w = res)

/-- One copy of the structure. -/
structure St where
  /-- the current array -/
  arr : Arr
  /-- slot `i` still holds its original element -/
  orig : ℕ → Bool
  /-- basket of the new element at slot `i` (read only when `orig i = false`) -/
  nb : ℕ → ℕ
  /-- a boundary element was deleted -/
  failed : Bool

/-- The fixed parameters of a copy: initial array, modulus, residue. -/
structure Par where
  a₀ : Arr
  w : ℕ
  res : ℕ

/-- Fresh copy on the initial array. -/
def init (P : Par) : St := ⟨P.a₀, fun _ => true, fun _ => 0, false⟩

/-- Boundary rank of slot `i` (`0`: not a boundary element, or empty). -/
def rank (P : Par) (s : St) (i : ℕ) : ℕ :=
  if s.orig i ∧ (get s.arr i).isSome ∧ layer P.a₀ i ∈ bLayers P.a₀ P.w P.res then
    (bLayers P.a₀ P.w P.res).idxOf (layer P.a₀ i) + 1
  else 0

/-- Basket of slot `i`. -/
def basket (P : Par) (s : St) (i : ℕ) : ℕ :=
  if s.orig i then ((bLayers P.a₀ P.w P.res).filter (· < layer P.a₀ i)).length else s.nb i

/-- Number of boundaries a compatible chain ending at `i` must contain. -/
def need (P : Par) (s : St) (i : ℕ) : ℕ := basket P s i + if rank P s i ≠ 0 then 1 else 0

/-- Delete the element at `p` (no-op on an empty slot). -/
def delete (P : Par) (s : St) (p : ℕ) : St :=
  if (get s.arr p).isSome then
    ⟨s.arr.set p none, Function.update s.orig p false, s.nb, s.failed || rank P s p ≠ 0⟩
  else s

/-- The lowest-basket insertion rule. -/
def insBasket (P : Par) (s : St) (p : ℕ) (v : ℤ) : ℕ :=
  ((List.range (bLayers P.a₀ P.w P.res).length).find? (fun t =>
    !((List.range p).any (fun j => rank P s j == t + 1 &&
      match get s.arr j with
      | some x => decide (x < v)
      | none => false)))).getD (bLayers P.a₀ P.w P.res).length

/-- Insert value `v` at the (empty) slot `p`. -/
def insert (P : Par) (s : St) (p : ℕ) (v : ℤ) : St :=
  ⟨s.arr.set p (some v), Function.update s.orig p false,
    Function.update s.nb p (insBasket P s p v), s.failed⟩

/-- Point assignment `A[p] := o` as deletion then insertion; also returns the number of
elementary edits it made (`g` of `RESULT.md` §3 counts both phases).

Out-of-range slots (`p ≥ arr.length`, review SF4): the slot reads as absent, so no
deletion happens; an insertion leaves the array unchanged (`List.set` past the end is a
no-op) but still sets `orig p := false` and counts one edit. Such a phantom edit only
inflates `g`, so every bound of the form "… ≤ g" (Q7b, Q7d) only gets weaker, and the
array-level statements (Q7, Q7c, Q8, Q7d(c)) are unaffected. No statement assumes
`p < a₀.length`. -/
def assign (P : Par) (s : St) (p : ℕ) (o : Option ℤ) : St × ℕ :=
  let (s₁, g₁) := if (get s.arr p).isSome then (delete P s p, 1) else (s, 0)
  match o with
  | none => (s₁, g₁)
  | some v => (insert P s₁ p v, g₁ + 1)

/-- Run a sequence of assignments from a state; returns the state and the edit count. -/
def run (P : Par) (s : St) : List (ℕ × Option ℤ) → St × ℕ
  | [] => (s, 0)
  | (p, o) :: ops =>
    let (s₁, g₁) := assign P s p o
    let (s₂, g₂) := run P s₁ ops
    (s₂, g₁ + g₂)

/-- A fresh copy after the assignments `ops` (abbreviation, for the residue-indexed
statements of Q7d). -/
abbrev runI (P : Par) (ops : List (ℕ × Option ℤ)) : St × ℕ := run P (init P) ops

/-- The number of deletion phases of `ops` started from the array `a` (an assignment at
an occupied slot deletes first; `RESULT.md` §3 "a boundary is deleted" is about these).
Uses the plain array semantics `A[p] := o`, which is what `assign` does to `arr`
(`assign_arr`). Added 2026-11-09 for Q7d (review SF1). -/
def dels : Arr → List (ℕ × Option ℤ) → ℕ
  | _, [] => 0
  | a, (p, o) :: ops => (if (get a p).isSome then 1 else 0) + dels (a.set p o) ops

/-- `c` contains an element of every rank `1 … K`. -/
def HitsUpTo (P : Par) (s : St) (c : List ℕ) (K : ℕ) : Prop :=
  ∀ k < K, ∃ j ∈ c, rank P s j = k + 1

instance (P : Par) (s : St) (c : List ℕ) (K : ℕ) : Decidable (HitsUpTo P s c K) := by
  unfold HitsUpTo; infer_instance

/-- `b'_i`: longest basket-compatible chain ending at slot `i` (`0` if none; such a `0`
never changes the maximum in `answer`). -/
def bScore (P : Par) (s : St) (i : ℕ) : ℕ :=
  (((List.range (i + 1)).sublists.filter (fun c =>
    decide (IsChain s.arr 0 i c ∧ c.getLast? = some i ∧ HitsUpTo P s c (need P s i)))).map
      List.length).foldr max 0

/-- The prefix answer of one copy: `0` if failed, else the best `b'` among positions `≤ r`. -/
def answer (P : Par) (s : St) (r : ℕ) : ℕ :=
  if s.failed then 0 else ((List.range (r + 1)).map (bScore P s)).foldr max 0

end RangeLIS.Basket

/-! ## The light-basket oracle input of formula (3) -/

namespace RangeLIS.Basket

open RangeLIS

/-- Kind of an entry of the light-basket sequence. -/
inductive Kind | src | elem | dummy
  deriving DecidableEq, Repr

/-- Entry values: finite, `+∞` (dummy target), `-∞` (artificial source of basket 0). -/
abbrev EV := WithBot (WithTop ℤ)

/-- A finite entry value. -/
def fin (v : ℤ) : EV := ((v : WithTop ℤ) : EV)

/-- Slots of the union for basket `t`: the basket-`t` elements, and for `t ≥ 1` the
rank-`t` boundary elements `X` (the preceding boundary), in position order. -/
def unionSlots (P : Par) (s : St) (t : ℕ) : List ℕ :=
  (List.range s.arr.length).filter (fun i =>
    (get s.arr i).isSome ∧ (basket P s i = t ∨ (1 ≤ t ∧ rank P s i = t)))

/-- The Theorem-5 input for basket `t`: each union slot (a source if it is in `X`),
followed by a `+∞` dummy target; for `t = 0` an artificial `-∞` source comes first.
Each entry is `(value, slot, kind)`. -/
def lightSeq (P : Par) (s : St) (t : ℕ) : List (EV × Option ℕ × Kind) :=
  (if t = 0 then [((⊥ : EV), none, Kind.src)] else []) ++
  (unionSlots P s t).flatMap (fun i =>
    [(fin ((get s.arr i).getD 0), some i,
        if 1 ≤ t ∧ rank P s i = t then Kind.src else Kind.elem),
     (((⊤ : WithTop ℤ) : EV), some i, Kind.dummy)])

/-- `M[x, q]`: longest strictly increasing chain of the sequence from index `x` to index `q`,
both counted (`0` if none). -/
def chainLen (sq : List (EV × Option ℕ × Kind)) (x q : ℕ) : ℕ :=
  (((List.range sq.length).sublists.filter (fun c =>
    c.head? = some x ∧ c.getLast? = some q ∧
    decide (c.Pairwise (fun i j => (sq.getD i (⊥, none, Kind.src)).1 <
      (sq.getD j (⊥, none, Kind.src)).1)))).map List.length).foldr max 0

/-- Formula (3): with `q` the last dummy whose predecessor has position `≤ r`, the maximum
of `b'_x + M[x, q] - 2` over sources `x` at positions `≤ r` (`b' = 0` for the artificial
source). `0` if there is no such dummy. -/
def dummyScore (P : Par) (s : St) (t r : ℕ) : ℕ :=
  let sq := lightSeq P s t
  let idx := List.range sq.length
  match (idx.filter (fun q => (sq.getD q (⊥, none, Kind.src)).2.2 = Kind.dummy ∧
      ∀ i ∈ (sq.getD q (⊥, none, Kind.src)).2.1, i ≤ r)).getLast? with
  | none => 0
  | some q =>
    ((idx.filter (fun x => (sq.getD x (⊥, none, Kind.src)).2.2 = Kind.src ∧
        ∀ i ∈ (sq.getD x (⊥, none, Kind.src)).2.1, i ≤ r)).map (fun x =>
      ((sq.getD x (⊥, none, Kind.src)).2.1.elim 0 (bScore P s)) + chainLen sq x q - 2)).foldr
        max 0

end RangeLIS.Basket
