import RangeLIS.LowerRand.Couple

/-!
# One copy with a budget, and the majority vote

Proof file (no trusted definitions). `cutExec_append` (runs compose), `cutExec_live` (a copy
whose uncut cost fits in the budget answers exactly as the uncut structure),
`cutExec_pot` (the charged cost is paid by the potential `B − spent`, so a copy costs at most
`B` per run), `majority_eq` (a value held by more than half of the copies wins).
-/

namespace RangeLIS.Lower.Rand

open RangeLIS RangeLIS.Lower RangeLIS.Lower.Infer Finset

variable (D : RRLStruct) (B : ℕ)

theorem cutExec_none (sp : ℕ) (ops : List Op) :
    cutExec D B none sp ops = ((none, sp), List.replicate (numQuery ops) none, 0) := by
  cases ops <;> rfl

theorem numQuery_cons_assign (p : ℕ) (y : ℤ) (ops : List Op) :
    numQuery (Op.assign p y :: ops) = numQuery ops := by simp [numQuery]

theorem numQuery_cons_query (l r : ℕ) (ops : List Op) :
    numQuery (Op.query l r :: ops) = numQuery ops + 1 := by simp [numQuery]

theorem numAssign_cons_assign (p : ℕ) (y : ℤ) (ops : List Op) :
    numAssign (Op.assign p y :: ops) = numAssign ops + 1 := by simp [numAssign]

theorem numAssign_cons_query (l r : ℕ) (ops : List Op) :
    numAssign (Op.query l r :: ops) = numAssign ops := by simp [numAssign]

/-- Runs compose. -/
theorem cutExec_append : ∀ (o₁ o₂ : List Op) (c : Option D.State) (sp : ℕ),
    cutExec D B c sp (o₁ ++ o₂) =
      ((cutExec D B (cutExec D B c sp o₁).1.1 (cutExec D B c sp o₁).1.2 o₂).1,
        (cutExec D B c sp o₁).2.1 ++
          (cutExec D B (cutExec D B c sp o₁).1.1 (cutExec D B c sp o₁).1.2 o₂).2.1,
        (cutExec D B c sp o₁).2.2 +
          (cutExec D B (cutExec D B c sp o₁).1.1 (cutExec D B c sp o₁).1.2 o₂).2.2)
  | o₁, o₂, none, sp => by
    simp only [cutExec_none, numQuery_append, List.replicate_add, Nat.add_zero]
  | [], o₂, some s, sp => by simp [cutExec]
  | Op.assign p y :: o₁, o₂, some s, sp => by
    by_cases h : sp + (D.assign s p y).2 ≤ B
    · simp only [List.cons_append, cutExec, h, ite_true]
      rw [cutExec_append o₁ o₂]; simp [Nat.add_assoc]
    · simp only [List.cons_append, cutExec, h, ite_false, cutExec_none, numQuery_append,
        List.replicate_add, Nat.add_zero]
  | Op.query l r :: o₁, o₂, some s, sp => by
    by_cases h : sp + (D.query s l r).2 ≤ B
    · simp only [List.cons_append, cutExec, h, ite_true]
      rw [cutExec_append o₁ o₂]; simp [Nat.add_assoc]
    · simp only [List.cons_append, cutExec, h, ite_false, cutExec_none, numQuery_append,
        Nat.add_zero]
      rw [show numQuery o₁ + numQuery o₂ + 1 = (numQuery o₁ + 1) + numQuery o₂ by omega,
        List.replicate_add]

/-- A live copy whose uncut cost fits in the remaining budget answers as the structure. -/
theorem cutExec_live (h : ℕ) (ω : D.Coin h) : ∀ (ops : List Op) (s : D.State) (sp : ℕ),
    sp + ((D.inst h ω).exec s ops).2.2 ≤ B →
    cutExec D B (some s) sp ops =
      ((some ((D.inst h ω).exec s ops).1, sp + ((D.inst h ω).exec s ops).2.2),
        ((D.inst h ω).exec s ops).2.1.map some, ((D.inst h ω).exec s ops).2.2)
  | [], s, sp, _ => rfl
  | Op.assign p y :: ops, s, sp, hb => by
    have e : ((D.inst h ω).exec s (Op.assign p y :: ops)) =
        (((D.inst h ω).exec (D.assign s p y).1 ops).1, ((D.inst h ω).exec (D.assign s p y).1 ops).2.1,
          (D.assign s p y).2 + ((D.inst h ω).exec (D.assign s p y).1 ops).2.2) := rfl
    rw [e] at hb ⊢
    simp only at hb ⊢
    have h1 : sp + (D.assign s p y).2 ≤ B := by omega
    simp only [cutExec, h1, ite_true]
    rw [cutExec_live h ω ops _ _ (by omega)]
    simp only [Nat.add_assoc]
    rfl
  | Op.query l r :: ops, s, sp, hb => by
    have e : ((D.inst h ω).exec s (Op.query l r :: ops)) =
        (((D.inst h ω).exec (D.query s l r).1.2 ops).1,
          (D.query s l r).1.1 :: ((D.inst h ω).exec (D.query s l r).1.2 ops).2.1,
          (D.query s l r).2 + ((D.inst h ω).exec (D.query s l r).1.2 ops).2.2) := rfl
    rw [e] at hb ⊢
    simp only at hb ⊢
    have h1 : sp + (D.query s l r).2 ≤ B := by omega
    simp only [cutExec, h1, ite_true]
    rw [cutExec_live h ω ops _ _ (by omega)]
    simp only [Nat.add_assoc]
    rfl

/-- The answers of a copy: one per query. -/
theorem cutExec_length : ∀ (ops : List Op) (c : Option D.State) (sp : ℕ),
    (cutExec D B c sp ops).2.1.length = numQuery ops
  | ops, none, sp => by simp [cutExec_none]
  | [], some s, sp => by simp [cutExec, numQuery]
  | Op.assign p y :: ops, some s, sp => by
    by_cases h : sp + (D.assign s p y).2 ≤ B
    · simp only [cutExec, h, ite_true]; rw [cutExec_length ops, numQuery_cons_assign]
    · simp [cutExec, h, numQuery_cons_assign]
  | Op.query l r :: ops, some s, sp => by
    by_cases h : sp + (D.query s l r).2 ≤ B
    · simp only [cutExec, h, ite_true, List.length_cons]
      rw [cutExec_length ops, numQuery_cons_query]
    · simp [cutExec, h, numQuery_cons_query]

/-- The potential of a copy: the budget it may still spend in this run. -/
def cpot (c : Option D.State × ℕ) : ℕ := match c.1 with
  | none => 0
  | some _ => B - c.2

/-- A copy is consistent if, while alive, it has not overspent. -/
def cok (c : Option D.State × ℕ) : Prop := c.1.isSome → c.2 ≤ B

/-- **The budget is respected**: the charged cost is paid by the potential. -/
theorem cutExec_pot : ∀ (ops : List Op) (c : Option D.State) (sp : ℕ), cok D B (c, sp) →
    cok D B (cutExec D B c sp ops).1 ∧
      (cutExec D B c sp ops).2.2 + cpot D B (cutExec D B c sp ops).1 ≤ cpot D B (c, sp)
  | ops, none, sp, _ => by simp [cutExec_none, cok, cpot]
  | [], some s, sp, h => by simp [cutExec, cpot]; exact h
  | Op.assign p y :: ops, some s, sp, h => by
    have hsp : sp ≤ B := h rfl
    by_cases h1 : sp + (D.assign s p y).2 ≤ B
    · simp only [cutExec, h1, ite_true]
      obtain ⟨ih1, ih2⟩ := cutExec_pot ops (some (D.assign s p y).1) (sp + (D.assign s p y).2)
        (fun _ => h1)
      refine ⟨ih1, ?_⟩
      simp only [cpot] at ih2 ⊢
      omega
    · simp only [cutExec, h1, ite_false]
      simp [cok, cpot]
  | Op.query l r :: ops, some s, sp, h => by
    have hsp : sp ≤ B := h rfl
    by_cases h1 : sp + (D.query s l r).2 ≤ B
    · simp only [cutExec, h1, ite_true]
      obtain ⟨ih1, ih2⟩ := cutExec_pot ops (some (D.query s l r).1.2) (sp + (D.query s l r).2)
        (fun _ => h1)
      refine ⟨ih1, ?_⟩
      simp only [cpot] at ih2 ⊢
      omega
    · simp only [cutExec, h1, ite_false]
      simp [cok, cpot]

/-! ### Majority -/

theorem count_add_count_le {α : Type} [BEq α] [LawfulBEq α] {a b : α} (hab : a ≠ b) :
    ∀ xs : List α, xs.count a + xs.count b ≤ xs.length
  | [] => by simp
  | x :: xs => by
    have := count_add_count_le hab xs
    by_cases ha : x = a
    · subst ha; simp [hab]; omega
    · by_cases hb : x = b
      · subst hb; simp [ha]; omega
      · simp [ha, hb]; omega

/-- A value returned by more than half of the copies is the majority. -/
theorem majority_eq (xs : List (Option ℕ)) (x : ℕ) (hx : xs.length < 2 * xs.count (some x)) :
    majority xs = x := by
  unfold majority
  have hmem : x ∈ xs.filterMap id := by
    rw [List.mem_filterMap]
    exact ⟨some x, List.count_pos_iff.1 (by omega), rfl⟩
  cases hf : (xs.filterMap id).find? (fun y => decide (xs.length < 2 * xs.count (some y))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simpa using hx) (hf x hmem)
  | some y =>
    have hy := List.find?_some hf
    simp only [decide_eq_true_eq] at hy
    simp only [Option.getD_some]
    by_contra hne
    have := count_add_count_le (a := some y) (b := some x) (by simpa using hne) xs
    omega

theorem count_map_finRange {α : Type} [BEq α] [LawfulBEq α] {k : ℕ} (f : Fin k → α) (a : α)
    [DecidablePred (fun i => f i = a)] :
    ((List.finRange k).map f).count a = (univ.filter (fun i => f i = a)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, List.count_cons]
    have := ih (fun i => f i.succ)
    rw [Function.comp_def, this, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    by_cases h : f 0 = a <;> simp [h, add_comm]

end RangeLIS.Lower.Rand
