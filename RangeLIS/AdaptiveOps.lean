import RangeLIS.AdaptiveR4

/-!
# Which operations an adversary may ask for, and lengths of histories

Shared by the final theorems of `RangeLIS/Headline/` and by the superseded designs (`RangeLIS/AdaptiveR5.lean`, where
these were until 2026-12-23).
-/

namespace RangeLIS.Adaptive

open RangeLIS Finset

/-- What the final theorems ask of an operation: a query has `l ≤ r < n`. (No key universe, unlike `Valid`.) -/
def Valid5 (a₀ : Arr) : AOp → Prop
  | .upd _ _ => True
  | .qry l r => l ≤ r ∧ r < a₀.length

theorem length_trace (adv : List ℕ → AOp) (ans : List AOp → AOp → ℕ) (t : ℕ) :
    (trace adv ans t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [trace_succ, List.length_append, ih]; rfl

theorem length_ups_hist (adv : List ℕ → AOp) (ans : List AOp → AOp → ℕ) (t : ℕ) :
    (ups (hist adv ans t)).length ≤ t := by
  have := List.length_filterMap_le AOp.asUpd (hist adv ans t)
  rw [hist, List.length_map, length_trace] at this
  exact this

end RangeLIS.Adaptive
