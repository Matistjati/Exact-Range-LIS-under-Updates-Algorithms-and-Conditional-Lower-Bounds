import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Adaptive adversary, coupling and the union bound (R4 Monte Carlo, the counting core)

`RESULT.md` §4 and `solution/opposite_trade/TRADE.md` steps 5 and 8: "use the ideal
exact-answer transcript to fix the operation trajectory independently of hidden randomness
and couple until the first incorrect answer; apply all union bounds on that trajectory".

The setting is abstract here:
* `Ω` is the sample space (instantiated by samples of pivot positions in `AdaptiveR4`);
* an **adversary** `adv : List ℕ → Op` picks the next operation from the answers it has seen
  (and nothing else: it sees answers only; its own operations are a function of them);
* a **structure** `answer ω : List Op → Op → ℕ` answers an operation from the operation
  history, given the hidden `ω`; the **oracle** `oracle : List Op → Op → ℕ` is exact and does
  not depend on `ω`;
* `good ω h o` is a premise under which the structure answers exactly (`hexact`).

`trace adv ans t` is the transcript of the first `t` steps. The **coupled** trajectory is
`trace adv oracle`, which does not depend on `ω`.

Main statements:
* `trace_eq_of_good`: if `ω` is good on every step of the coupled trajectory, the real
  transcript equals the coupled one;
* `wrong_imp_bad`, `card_wrong_le`: the samples on which some answer among the first `T` is
  wrong are among those that are bad for some coupled step: at most the sum over `t < T` of
  the number of samples bad for step `t` (the union bound, on a trajectory fixed in advance);
* `sum_cost_le`: for any cost bounded by `W`, the total cost summed over samples is at most
  the coupled total plus `T · W · #bad` (the expectation covers the failure event too).
-/

namespace RangeLIS.Adaptive

open Finset

variable {Ω Op : Type*}

/-- The transcript (operation, answer) of the first `t` steps: the adversary picks the next
operation from the answers so far; `ans` answers it from the operation history. -/
def trace (adv : List ℕ → Op) (ans : List Op → Op → ℕ) : ℕ → List (Op × ℕ)
  | 0 => []
  | t + 1 =>
    let h := trace adv ans t
    let o := adv (h.map Prod.snd)
    h ++ [(o, ans (h.map Prod.fst) o)]

/-- The operations of the first `t` steps. -/
def hist (adv : List ℕ → Op) (ans : List Op → Op → ℕ) (t : ℕ) : List Op :=
  (trace adv ans t).map Prod.fst

/-- The operation of step `t` (0-based). -/
def opAt (adv : List ℕ → Op) (ans : List Op → Op → ℕ) (t : ℕ) : Op :=
  adv ((trace adv ans t).map Prod.snd)

/-- Some answer among the first `T` of the real run (with sample `ω`) differs from the exact
answer to the same operation on the same history. -/
def Wrong (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ) (oracle : List Op → Op → ℕ)
    (ω : Ω) (T : ℕ) : Prop :=
  ∃ t < T, answer ω (hist adv (answer ω) t) (opAt adv (answer ω) t) ≠
    oracle (hist adv (answer ω) t) (opAt adv (answer ω) t)

/-- `ω` is bad for some step `t < T` of the coupled trajectory (which does not depend on `ω`). -/
def Bad (adv : List ℕ → Op) (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (ω : Ω) (T : ℕ) : Prop :=
  ∃ t < T, ¬ good ω (hist adv oracle t) (opAt adv oracle t)

theorem trace_succ (adv : List ℕ → Op) (ans : List Op → Op → ℕ) (t : ℕ) :
    trace adv ans (t + 1) =
      trace adv ans t ++ [(opAt adv ans t, ans (hist adv ans t) (opAt adv ans t))] := rfl

/-- **Coupling.** If `ω` is good on the first `T` steps of the coupled trajectory, the real
transcript of the first `T` steps is the coupled one. -/
theorem trace_eq_of_good (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ)
    (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (hexact : ∀ ω h o, good ω h o → answer ω h o = oracle h o) (ω : Ω) (T : ℕ)
    (hg : ∀ t < T, good ω (hist adv oracle t) (opAt adv oracle t)) :
    trace adv (answer ω) T = trace adv oracle T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have h1 := ih fun t ht => hg t (by omega)
    have hh : hist adv (answer ω) T = hist adv oracle T := by simp only [hist, h1]
    have ho : opAt adv (answer ω) T = opAt adv oracle T := by simp only [opAt, h1]
    rw [trace_succ, trace_succ, h1, hh, ho, hexact ω _ _ (hg T (by omega))]

theorem not_bad_iff (adv : List ℕ → Op) (oracle : List Op → Op → ℕ)
    (good : Ω → List Op → Op → Prop) (ω : Ω) (T : ℕ) :
    ¬ Bad adv oracle good ω T ↔ ∀ t < T, good ω (hist adv oracle t) (opAt adv oracle t) := by
  simp [Bad]

/-- On a sample that is not bad, the real history and operation of every step `t < T` are the
coupled ones. -/
theorem step_eq_of_not_bad (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ)
    (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (hexact : ∀ ω h o, good ω h o → answer ω h o = oracle h o) (ω : Ω) (T : ℕ)
    (hb : ¬ Bad adv oracle good ω T) (t : ℕ) (ht : t < T) :
    hist adv (answer ω) t = hist adv oracle t ∧ opAt adv (answer ω) t = opAt adv oracle t := by
  rw [not_bad_iff] at hb
  have h1 := trace_eq_of_good adv answer oracle good hexact ω t fun i hi => hb i (by omega)
  exact ⟨by simp only [hist, h1], by simp only [opAt, h1]⟩

/-- A wrong answer among the first `T` happens only on a bad sample. -/
theorem wrong_imp_bad (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ)
    (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (hexact : ∀ ω h o, good ω h o → answer ω h o = oracle h o) (ω : Ω) (T : ℕ)
    (hw : Wrong adv answer oracle ω T) : Bad adv oracle good ω T := by
  by_contra hb
  obtain ⟨t, ht, hne⟩ := hw
  obtain ⟨hh, ho⟩ := step_eq_of_not_bad adv answer oracle good hexact ω T hb t ht
  rw [not_bad_iff] at hb
  rw [hh, ho] at hne
  exact hne (hexact ω _ _ (hb t ht))

open Classical in
/-- The number of bad samples is at most the sum over the coupled steps of the number of
samples bad for that step (the union bound, on the trajectory fixed by the oracle). -/
theorem card_bad_le (adv : List ℕ → Op) (oracle : List Op → Op → ℕ)
    (good : Ω → List Op → Op → Prop) (Ωs : Finset Ω) (T : ℕ) :
    (Ωs.filter fun ω => Bad adv oracle good ω T).card ≤
      ∑ t ∈ range T, (Ωs.filter fun ω => ¬ good ω (hist adv oracle t) (opAt adv oracle t)).card := by
  have hsub : (Ωs.filter fun ω => Bad adv oracle good ω T) ⊆
      (range T).biUnion fun t => Ωs.filter fun ω => ¬ good ω (hist adv oracle t) (opAt adv oracle t) := by
    intro ω hω
    obtain ⟨hω, t, ht, hng⟩ := mem_filter.1 hω
    exact mem_biUnion.2 ⟨t, mem_range.2 ht, mem_filter.2 ⟨hω, hng⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

open Classical in
/-- **The union bound against an adaptive adversary.** The samples for which some answer among
the first `T` is wrong number at most the sum over `t < T` of the samples bad for the `t`-th
step of the coupled trajectory. -/
theorem card_wrong_le (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ)
    (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (hexact : ∀ ω h o, good ω h o → answer ω h o = oracle h o) (Ωs : Finset Ω) (T : ℕ) :
    (Ωs.filter fun ω => Wrong adv answer oracle ω T).card ≤
      ∑ t ∈ range T, (Ωs.filter fun ω => ¬ good ω (hist adv oracle t) (opAt adv oracle t)).card :=
  (card_le_card (monotone_filter_right _ fun ω _ hw =>
    wrong_imp_bad adv answer oracle good hexact ω T hw)).trans (card_bad_le adv oracle good Ωs T)

open Classical in
/-- **Cost against an adaptive adversary.** For a cost bounded by `W` per step, the total cost
of the first `T` steps summed over all samples is at most the coupled total (whose operations do
not depend on the sample) plus `T · W` per bad sample. -/
theorem sum_cost_le (adv : List ℕ → Op) (answer : Ω → List Op → Op → ℕ)
    (oracle : List Op → Op → ℕ) (good : Ω → List Op → Op → Prop)
    (hexact : ∀ ω h o, good ω h o → answer ω h o = oracle h o) (Ωs : Finset Ω) (T : ℕ)
    (cost : Ω → List Op → Op → ℕ) (W : ℕ) (hW : ∀ ω h o, cost ω h o ≤ W) :
    ∑ ω ∈ Ωs, ∑ t ∈ range T, cost ω (hist adv (answer ω) t) (opAt adv (answer ω) t) ≤
      ∑ ω ∈ Ωs, ∑ t ∈ range T, cost ω (hist adv oracle t) (opAt adv oracle t) +
        T * W * (Ωs.filter fun ω => Bad adv oracle good ω T).card := by
  rw [← sum_filter_add_sum_filter_not Ωs (fun ω => Bad adv oracle good ω T),
    ← sum_filter_add_sum_filter_not Ωs (fun ω => Bad adv oracle good ω T)
      (fun ω => ∑ t ∈ range T, cost ω (hist adv oracle t) (opAt adv oracle t))]
  have hgood : ∑ ω ∈ Ωs.filter (fun ω => ¬ Bad adv oracle good ω T),
      ∑ t ∈ range T, cost ω (hist adv (answer ω) t) (opAt adv (answer ω) t) =
      ∑ ω ∈ Ωs.filter (fun ω => ¬ Bad adv oracle good ω T),
      ∑ t ∈ range T, cost ω (hist adv oracle t) (opAt adv oracle t) := by
    refine sum_congr rfl fun ω hω => sum_congr rfl fun t ht => ?_
    obtain ⟨hh, ho⟩ := step_eq_of_not_bad adv answer oracle good hexact ω T
      (mem_filter.1 hω).2 t (mem_range.1 ht)
    rw [hh, ho]
  have hbad : ∑ ω ∈ Ωs.filter (fun ω => Bad adv oracle good ω T),
      ∑ t ∈ range T, cost ω (hist adv (answer ω) t) (opAt adv (answer ω) t) ≤
      T * W * (Ωs.filter fun ω => Bad adv oracle good ω T).card := by
    calc _ ≤ ∑ _ω ∈ Ωs.filter (fun ω => Bad adv oracle good ω T), ∑ _t ∈ range T, W :=
          sum_le_sum fun ω _ => sum_le_sum fun t _ => hW _ _ _
      _ = T * W * (Ωs.filter fun ω => Bad adv oracle good ω T).card := by
          simp [sum_const, card_range, Nat.mul_comm]
  calc _ ≤ T * W * (Ωs.filter fun ω => Bad adv oracle good ω T).card +
        ∑ ω ∈ Ωs.filter (fun ω => ¬ Bad adv oracle good ω T),
          ∑ t ∈ range T, cost ω (hist adv oracle t) (opAt adv oracle t) :=
        add_le_add hbad hgood.le
    _ ≤ _ := by
      rw [add_comm]; exact Nat.add_le_add_right (Nat.le_add_left _ _) _

end RangeLIS.Adaptive
