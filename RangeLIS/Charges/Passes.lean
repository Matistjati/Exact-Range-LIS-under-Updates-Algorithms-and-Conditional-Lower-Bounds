import RangeLIS.CostModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# The passes of the cost model, charged cell by cell

`CostModel.lean` gives `lenL`, `mapL`, … a value and a count written by hand. Here every one of them is a recursive function
whose only charge is one `tick` for each call. Equal to the primitive as a computation (value AND steps): `lenS_eq`, `mapS_eq`, `filterS_eq`,
`appendS_eq`, `replicateS_eq`, `toArrayS_eq`. For `takeL`, `dropL` the value is equal and the steps are at most those charged
(`takeS_cost`, `dropS_cost`): the primitive charges `k + 1` also for a shorter list. The other passes that the older routines use
(`merge`, `reverse`, `zipIdx`, `filterMap`, `find?`) follow.

`f`, `p`, `le` are constant-time operations. One `tick` pays for a call: a case split, one use of `f`, and one new cell; `toArrayS`
adds one element at the end of an array (`Array.push`, constant time amortised over the pass).
-/

namespace RangeLIS.Charges

open Steps

variable {α β : Type}

theorem steps_ext {m m' : Steps α} (h : m.val = m'.val) (h' : m.cost = m'.cost) : m = m' := by
  cases m; cases m'; simp_all

def lenS : List α → Steps ℕ
  | [] => do tick; return 0
  | _ :: l => do tick; let r ← lenS l; return r + 1

theorem lenS_eq (l : List α) : lenS l = lenL l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lenS, ih]; exact steps_ext (by simp) (by simp; omega)

def mapS (f : α → β) : List α → Steps (List β)
  | [] => do tick; return []
  | x :: l => do tick; let r ← mapS f l; return f x :: r

theorem mapS_eq (f : α → β) (l : List α) : mapS f l = mapL f l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [mapS, ih]; exact steps_ext (by simp) (by simp; omega)

def filterS (p : α → Bool) : List α → Steps (List α)
  | [] => do tick; return []
  | x :: l => do tick; let r ← filterS p l; return if p x then x :: r else r

theorem filterS_eq (p : α → Bool) (l : List α) : filterS p l = filterL p l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [filterS, ih]; exact steps_ext (by simp [List.filter_cons]) (by simp; omega)

def appendS : List α → List α → Steps (List α)
  | [], l' => do tick; return l'
  | x :: l, l' => do tick; let r ← appendS l l'; return x :: r

theorem appendS_eq (l l' : List α) : appendS l l' = appendL l l' := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [appendS, ih]; exact steps_ext (by simp) (by simp; omega)

def replicateS : ℕ → α → Steps (List α)
  | 0, _ => do tick; return []
  | k + 1, x => do tick; let r ← replicateS k x; return x :: r

theorem replicateS_eq (k : ℕ) (x : α) : replicateS k x = replicateL k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [replicateS, ih]; exact steps_ext (by simp [List.replicate_succ]) (by simp; omega)

/-- Add the elements of the list at the end of `A`. -/
def pushS : List α → Array α → Steps (Array α)
  | [], A => do tick; return A
  | x :: l, A => do tick; pushS l (A.push x)

theorem pushS_eq (l : List α) (A : Array α) : pushS l A = ⟨A ++ l.toArray, l.length + 1⟩ := by
  induction l generalizing A with
  | nil => exact steps_ext (by simp [pushS]) (by simp [pushS])
  | cons x l ih => simp only [pushS, ih]; exact steps_ext (by simp) (by simp; omega)

def toArrayS (l : List α) : Steps (Array α) := pushS l #[]

theorem toArrayS_eq (l : List α) : toArrayS l = toArrayL l := by
  rw [toArrayS, pushS_eq]; exact steps_ext (by simp) (by simp)

def takeS : ℕ → List α → Steps (List α)
  | 0, _ => do tick; return []
  | _ + 1, [] => do tick; return []
  | k + 1, x :: l => do tick; let r ← takeS k l; return x :: r

@[simp] theorem takeS_val (k : ℕ) (l : List α) : (takeS k l).val = l.take k := by
  induction k generalizing l with
  | zero => simp [takeS]
  | succ k ih => cases l <;> simp [takeS, ih]

theorem takeS_cost (k : ℕ) (l : List α) : (takeS k l).cost ≤ (takeL k l).cost := by
  induction k generalizing l with
  | zero => simp [takeS]
  | succ k ih =>
    cases l with
    | nil => simp [takeS]
    | cons x l => have := ih l; simp [takeS] at this ⊢; omega

def dropS : ℕ → List α → Steps (List α)
  | 0, l => do tick; return l
  | _ + 1, [] => do tick; return []
  | k + 1, _ :: l => do tick; dropS k l

@[simp] theorem dropS_val (k : ℕ) (l : List α) : (dropS k l).val = l.drop k := by
  induction k generalizing l with
  | zero => simp [dropS]
  | succ k ih => cases l <;> simp [dropS, ih]

theorem dropS_cost (k : ℕ) (l : List α) : (dropS k l).cost ≤ (dropL k l).cost := by
  induction k generalizing l with
  | zero => simp [dropS]
  | succ k ih =>
    cases l with
    | nil => simp [dropS]
    | cons x l => have := ih l; simp [dropS] at this ⊢; omega

@[simp] theorem lenS_val (l : List α) : (lenS l).val = l.length := by rw [lenS_eq]; rfl
@[simp] theorem lenS_cost (l : List α) : (lenS l).cost = l.length + 1 := by rw [lenS_eq]; rfl
@[simp] theorem mapS_val (f : α → β) (l : List α) : (mapS f l).val = l.map f := by rw [mapS_eq]; rfl
@[simp] theorem mapS_cost (f : α → β) (l : List α) : (mapS f l).cost = l.length + 1 := by rw [mapS_eq]; rfl
@[simp] theorem filterS_val (p : α → Bool) (l : List α) : (filterS p l).val = l.filter p := by rw [filterS_eq]; rfl
@[simp] theorem filterS_cost (p : α → Bool) (l : List α) : (filterS p l).cost = l.length + 1 := by rw [filterS_eq]; rfl
@[simp] theorem toArrayS_val (l : List α) : (toArrayS l).val = l.toArray := by rw [toArrayS_eq]; rfl
@[simp] theorem toArrayS_cost (l : List α) : (toArrayS l).cost = l.length + 1 := by rw [toArrayS_eq]; rfl

/-! ### Passes that only the older routines use -/

def mergeS (le : α → α → Bool) : List α → List α → Steps (List α)
  | [], ys => do tick; return ys
  | x :: xs, [] => do tick; return x :: xs
  | x :: xs, y :: ys => do
    tick
    if le x y then
      let r ← mergeS le xs (y :: ys)
      return x :: r
    else
      let r ← mergeS le (x :: xs) ys
      return y :: r
termination_by xs ys => xs.length + ys.length

theorem mergeS_spec (le : α → α → Bool) (n : ℕ) (xs ys : List α) (hn : xs.length + ys.length ≤ n) :
    (mergeS le xs ys).val = List.merge xs ys le ∧ (mergeS le xs ys).cost ≤ xs.length + ys.length + 1 := by
  induction n generalizing xs ys with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.1 (by omega)
    simp [mergeS]
  | succ n ih =>
    match xs, ys with
    | [], ys => simp [mergeS]
    | x :: xs, [] => simp [mergeS]
    | x :: xs, y :: ys =>
      rw [mergeS]
      by_cases h : le x y
      · have := ih xs (y :: ys) (by simp at hn ⊢; omega)
        simp [h, this.1] at this ⊢; omega
      · have := ih (x :: xs) ys (by simp at hn ⊢; omega)
        simp [h, this.1] at this ⊢; omega

@[simp] theorem mergeS_val (le : α → α → Bool) (xs ys : List α) : (mergeS le xs ys).val = List.merge xs ys le :=
  (mergeS_spec le _ xs ys le_rfl).1

theorem mergeS_cost (le : α → α → Bool) (xs ys : List α) : (mergeS le xs ys).cost ≤ xs.length + ys.length + 1 :=
  (mergeS_spec le _ xs ys le_rfl).2

/-- The reversed list in front of `acc`. -/
def revS : List α → List α → Steps (List α)
  | [], acc => do tick; return acc
  | x :: l, acc => do tick; revS l (x :: acc)

@[simp] theorem revS_val (l acc : List α) : (revS l acc).val = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => simp [revS, ih]

@[simp] theorem revS_cost (l acc : List α) : (revS l acc).cost = l.length + 1 := by
  induction l generalizing acc with
  | nil => rfl
  | cons x l ih => simp [revS, ih]; omega

/-- The elements with their numbers, from `k` on. -/
def zipIdxS : List α → ℕ → Steps (List (α × ℕ))
  | [], _ => do tick; return []
  | x :: l, k => do tick; let r ← zipIdxS l (k + 1); return (x, k) :: r

@[simp] theorem zipIdxS_val (l : List α) (k : ℕ) : (zipIdxS l k).val = l.zipIdx k := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp [zipIdxS, ih]

@[simp] theorem zipIdxS_cost (l : List α) (k : ℕ) : (zipIdxS l k).cost = l.length + 1 := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp [zipIdxS, ih]; omega

def filterMapS (f : α → Option β) : List α → Steps (List β)
  | [] => do tick; return []
  | x :: l => do
    tick
    let r ← filterMapS f l
    return match f x with
      | some y => y :: r
      | none => r

@[simp] theorem filterMapS_val (f : α → Option β) (l : List α) : (filterMapS f l).val = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [filterMapS, val_bind, val_pure, ih, List.filterMap_cons]; cases f x <;> rfl

@[simp] theorem filterMapS_cost (f : α → Option β) (l : List α) : (filterMapS f l).cost = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [filterMapS, ih]; omega

def findS (p : α → Bool) : List α → Steps (Option α)
  | [] => do tick; return none
  | x :: l => do tick; if p x then return some x else findS p l

@[simp] theorem findS_val (p : α → Bool) (l : List α) : (findS p l).val = l.find? p := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [findS, h, ih]

theorem findS_cost (p : α → Bool) (l : List α) : (findS p l).cost ≤ l.length + 1 := by
  induction l with
  | nil => simp [findS]
  | cons x l ih =>
    by_cases h : p x
    · simp [findS, h]
    · simp [findS, h]; omega

/-! ### Numbers -/

/-- `2 ^ d`, by doubling. -/
def pow2S : ℕ → Steps ℕ
  | 0 => do tick; return 1
  | d + 1 => do tick; let w ← pow2S d; return 2 * w

@[simp] theorem pow2S_val (d : ℕ) : (pow2S d).val = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pow2S, ih, pow_succ, mul_comm]

@[simp] theorem pow2S_cost (d : ℕ) : (pow2S d).cost = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pow2S, ih]; omega

/-- `⌊log₂ n⌋`, by halving. -/
def logS (n : ℕ) : Steps ℕ := do
  tick
  if n ≤ 1 then return 0
  else
    let r ← logS (n / 2)
    return r + 1
termination_by n
decreasing_by omega

theorem logS_spec (n : ℕ) : (logS n).val = Nat.log 2 n ∧ (logS n).cost = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [logS]
    by_cases h : n ≤ 1
    · simp [h, Nat.log_of_lt (show n < 2 by omega)]
    · have := ih (n / 2) (by omega)
      have e : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by omega) (by omega)
      constructor
      · simp only [h, ite_false, val_bind, val_pure, this.1]; omega
      · simp only [h, ite_false, cost_bind, cost_pure, cost_tick, this.2]; omega

@[simp] theorem logS_val (n : ℕ) : (logS n).val = Nat.log 2 n := (logS_spec n).1
@[simp] theorem logS_cost (n : ℕ) : (logS n).cost = Nat.log 2 n + 1 := (logS_spec n).2

end RangeLIS.Charges
