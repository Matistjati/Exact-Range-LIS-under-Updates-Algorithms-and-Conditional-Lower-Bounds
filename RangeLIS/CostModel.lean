import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# The shared cost model: computations that carry their number of steps

Trusted surface (definitions only, and the rules to compute with them). The rules in prose:
`results/COST_MODEL.md`. Every new counted algorithm is written with this file; what older counted algorithms
charge is listed by `Smoke/Charges.lean`.

`Steps α` is a value of type `α` together with the number of steps spent on it. In a `do` block the steps of the
parts add up; nothing can be spent without being added. Outside this file a count is never
written by hand (`Smoke/Charges.lean` checks it): steps enter in two ways only.
* `tick`: one step, for the constant amount of work of one call. Every recursive function starts with it.
* the passes below, which read a whole list: one step per cell read, and one for the call.

**Free** (a constant number of them per `tick`): arithmetic and comparisons on numbers and keys, tests, pairs,
options, matching, adding one cell to the front of a list, reading an array cell or an array's size.
**Not available without paying:** anything that reads a whole list. A definition that uses `List.length`,
`List.map`, … directly is reported by `Smoke/Charges.lean`.
**Arrays** are written with `writeA` for one step. This is right for an array that is not used again after it was
changed (each structure here has one current state).
-/

namespace RangeLIS

/-- A value and the number of steps spent on it. -/
structure Steps (α : Type) where
  /-- the value -/
  val : α
  /-- the number of steps -/
  cost : ℕ

namespace Steps

variable {α β γ : Type}

instance : Monad Steps where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

/-- One step. -/
def tick : Steps Unit := ⟨(), 1⟩

/-- A function of the older form `value × steps`, used as it is. -/
def ofPair (p : α × ℕ) : Steps α := ⟨p.1, p.2⟩

/-! ### Passes: one step per cell read, and one for the call -/

def lenL (l : List α) : Steps ℕ := ⟨l.length, l.length + 1⟩

/-- `f` must be constant-time. -/
def mapL (f : α → β) (l : List α) : Steps (List β) := ⟨l.map f, l.length + 1⟩

/-- `p` must be constant-time. -/
def filterL (p : α → Bool) (l : List α) : Steps (List α) := ⟨l.filter p, l.length + 1⟩

/-- Reads the first list only. -/
def appendL (l l' : List α) : Steps (List α) := ⟨l ++ l', l.length + 1⟩

def takeL (k : ℕ) (l : List α) : Steps (List α) := ⟨l.take k, k + 1⟩

def dropL (k : ℕ) (l : List α) : Steps (List α) := ⟨l.drop k, k + 1⟩

def replicateL (k : ℕ) (x : α) : Steps (List α) := ⟨List.replicate k x, k + 1⟩

def toArrayL (l : List α) : Steps (Array α) := ⟨l.toArray, l.length + 1⟩

/-- Write one array cell (no effect outside the array). -/
def writeA (a : Array α) (i : ℕ) (x : α) : Steps (Array α) := ⟨a.setIfInBounds i x, 1⟩

/-- Apply a counted function to every cell. -/
def traverseL (f : α → Steps β) : List α → Steps (List β)
  | [] => do tick; return []
  | x :: l => do
    tick
    let y ← f x
    let r ← traverseL f l
    return y :: r

/-! ### Computing with steps -/

@[simp] theorem val_pure (a : α) : (pure a : Steps α).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a : Steps α).cost = 0 := rfl
@[simp] theorem val_bind (m : Steps α) (f : α → Steps β) : (m >>= f).val = (f m.val).val := rfl
@[simp] theorem cost_bind (m : Steps α) (f : α → Steps β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl
@[simp] theorem val_tick : tick.val = () := rfl
@[simp] theorem cost_tick : tick.cost = 1 := rfl
@[simp] theorem val_ofPair (p : α × ℕ) : (ofPair p).val = p.1 := rfl
@[simp] theorem cost_ofPair (p : α × ℕ) : (ofPair p).cost = p.2 := rfl
@[simp] theorem val_ite (c : Prop) [Decidable c] (a b : Steps α) :
    (if c then a else b).val = if c then a.val else b.val := by split_ifs <;> rfl
@[simp] theorem cost_ite (c : Prop) [Decidable c] (a b : Steps α) :
    (if c then a else b).cost = if c then a.cost else b.cost := by split_ifs <;> rfl

@[simp] theorem val_lenL (l : List α) : (lenL l).val = l.length := rfl
@[simp] theorem cost_lenL (l : List α) : (lenL l).cost = l.length + 1 := rfl
@[simp] theorem val_mapL (f : α → β) (l : List α) : (mapL f l).val = l.map f := rfl
@[simp] theorem cost_mapL (f : α → β) (l : List α) : (mapL f l).cost = l.length + 1 := rfl
@[simp] theorem val_filterL (p : α → Bool) (l : List α) : (filterL p l).val = l.filter p := rfl
@[simp] theorem cost_filterL (p : α → Bool) (l : List α) : (filterL p l).cost = l.length + 1 := rfl
@[simp] theorem val_appendL (l l' : List α) : (appendL l l').val = l ++ l' := rfl
@[simp] theorem cost_appendL (l l' : List α) : (appendL l l').cost = l.length + 1 := rfl
@[simp] theorem val_takeL (k : ℕ) (l : List α) : (takeL k l).val = l.take k := rfl
@[simp] theorem cost_takeL (k : ℕ) (l : List α) : (takeL k l).cost = k + 1 := rfl
@[simp] theorem val_dropL (k : ℕ) (l : List α) : (dropL k l).val = l.drop k := rfl
@[simp] theorem cost_dropL (k : ℕ) (l : List α) : (dropL k l).cost = k + 1 := rfl
@[simp] theorem val_replicateL (k : ℕ) (x : α) : (replicateL k x).val = List.replicate k x := rfl
@[simp] theorem cost_replicateL (k : ℕ) (x : α) : (replicateL k x).cost = k + 1 := rfl
@[simp] theorem val_toArrayL (l : List α) : (toArrayL l).val = l.toArray := rfl
@[simp] theorem cost_toArrayL (l : List α) : (toArrayL l).cost = l.length + 1 := rfl
@[simp] theorem val_writeA (a : Array α) (i : ℕ) (x : α) : (writeA a i x).val = a.setIfInBounds i x := rfl
@[simp] theorem cost_writeA (a : Array α) (i : ℕ) (x : α) : (writeA a i x).cost = 1 := rfl

@[simp] theorem val_traverseL (f : α → Steps β) (l : List α) :
    (traverseL f l).val = l.map fun x => (f x).val := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [traverseL, ih]

theorem cost_traverseL (f : α → Steps β) (l : List α) :
    (traverseL f l).cost = (l.map fun x => (f x).cost).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [traverseL, ih]; ring

/-- If every call of `f` costs at most `c`, the pass costs at most `(c + 1)|l| + 1`. -/
theorem cost_traverseL_le (f : α → Steps β) (l : List α) (c : ℕ) (h : ∀ x ∈ l, (f x).cost ≤ c) :
    (traverseL f l).cost ≤ (c + 1) * l.length + 1 := by
  induction l with
  | nil => simp [traverseL]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [traverseL, cost_bind, cost_tick, cost_pure, List.length_cons, Nat.mul_succ]
    omega

end Steps

end RangeLIS
