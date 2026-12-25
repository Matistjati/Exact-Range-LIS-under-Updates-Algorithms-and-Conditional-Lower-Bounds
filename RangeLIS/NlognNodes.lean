import RangeLIS.NlognDefs
import RangeLIS.SqrtAlgTree

/-!
# Four new nodes for each step are enough

Proofs. `Tally.trees` (`NlognDefs.lean`) counts four new nodes for each step of an operation on search trees. Here it is proved
that the results of `insertS` and `eraseS` can be put together with so many applications of the constructor `Ordnode.node`, from
subtrees of the old tree (`insertS_built`, `eraseS_built`). `Grown old n t` is a construction of `t` with exactly `n` applications of
`Ordnode.node`, starting from trees with `old`; it does not identify equal trees that are made twice. That the
compiled code makes no more than it writes down is by reading; `balanceL_built` and `balanceR_built` follow the cases of Mathlib's
definitions, three nodes at most.
-/

namespace RangeLIS.SqrtAlg

open Steps DynLIS

/-- `t` is made with `n` applications of `Ordnode.node` from trees that have `old`. -/
inductive Grown (old : Ordnode ℤ → Prop) : ℕ → Ordnode ℤ → Prop
  | old {t : Ordnode ℤ} (h : old t) : Grown old 0 t
  | nil : Grown old 0 .nil
  | node {a b s : ℕ} {x : ℤ} {l r : Ordnode ℤ} (hl : Grown old a l) (hr : Grown old b r) :
      Grown old (a + b + 1) (.node s l x r)

/-- With at most `n` applications. -/
def GrownLe (old : Ordnode ℤ → Prop) (n : ℕ) (t : Ordnode ℤ) : Prop := ∃ m ≤ n, Grown old m t

/-- `u` is a subtree of `t` (`t` itself and empty subtrees included). -/
def SubT : Ordnode ℤ → Ordnode ℤ → Prop
  | .nil, u => u = .nil
  | .node s l x r, u => u = .node s l x r ∨ SubT l u ∨ SubT r u

/-- Subtrees of trees with `old` have `old`. -/
def Closed (old : Ordnode ℤ → Prop) : Prop := ∀ s l x r, old (.node s l x r) → old l ∧ old r

namespace GrownLe

variable {old : Ordnode ℤ → Prop} {a b n s : ℕ} {x : ℤ} {l r t : Ordnode ℤ}

theorem mono (h : GrownLe old a t) (hab : a ≤ b) : GrownLe old b t :=
  let ⟨m, h1, h2⟩ := h; ⟨m, h1.trans hab, h2⟩

theorem nil : GrownLe old 0 .nil := ⟨0, le_rfl, .nil⟩

theorem of (h : old t) : GrownLe old 0 t := ⟨0, le_rfl, .old h⟩

theorem node (hl : GrownLe old a l) (hr : GrownLe old b r) : GrownLe old (a + b + 1) (.node s l x r) :=
  let ⟨m, h1, h2⟩ := hl; let ⟨k, h3, h4⟩ := hr; ⟨m + k + 1, by omega, .node h2 h4⟩

theorem inv (hc : Closed old) (h : GrownLe old n (.node s l x r)) :
    ∃ a b, a + b ≤ n ∧ GrownLe old a l ∧ GrownLe old b r := by
  obtain ⟨m, h1, h2⟩ := h
  cases h2 with
  | old h => exact ⟨0, 0, Nat.zero_le _, of (hc _ _ _ _ h).1, of (hc _ _ _ _ h).2⟩
  | node hl hr => exact ⟨_, _, by omega, ⟨_, le_rfl, hl⟩, ⟨_, le_rfl, hr⟩⟩

theorem imp {old' : Ordnode ℤ → Prop} (h : GrownLe old n t) (hi : ∀ u, old u → old' u) : GrownLe old' n t := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨m, h1, ?_⟩
  clear h1
  induction h2 with
  | old h => exact .old (hi _ h)
  | nil => exact .nil
  | node _ _ i1 i2 => exact .node i1 i2

end GrownLe

open GrownLe

theorem sub_self : ∀ t : Ordnode ℤ, SubT t t
  | .nil => rfl
  | .node _ _ _ _ => Or.inl rfl

theorem closed_sub : ∀ t : Ordnode ℤ, Closed (SubT t)
  | .nil, _, _, _, _, h => by cases h
  | .node _ l' _ r', s, l, x, r, h => by
    rcases h with h | h | h
    · cases h; exact ⟨Or.inr (Or.inl (sub_self _)), Or.inr (Or.inr (sub_self _))⟩
    · exact ⟨Or.inr (Or.inl (closed_sub l' _ _ _ _ h).1), Or.inr (Or.inl (closed_sub l' _ _ _ _ h).2)⟩
    · exact ⟨Or.inr (Or.inr (closed_sub r' _ _ _ _ h).1), Or.inr (Or.inr (closed_sub r' _ _ _ _ h).2)⟩

section Balance

variable {old : Ordnode ℤ → Prop} {a b : ℕ} {l r : Ordnode ℤ}

theorem balanceL_built (hc : Closed old) (x : ℤ) (hl : GrownLe old a l) (hr : GrownLe old b r) :
    GrownLe old (a + b + 3) (Ordnode.balanceL l x r) := by
  unfold Ordnode.balanceL Ordnode.singleton
  rcases l with _ | ⟨ls, ll, lx, lr⟩
  · rcases r with _ | ⟨rs, rl, rx, rr⟩ <;> simp only [id]
    · exact (node nil nil).mono (by omega)
    · exact (node nil hr).mono (by omega)
  · obtain ⟨a1, a2, h12, h1, h2⟩ := hl.inv hc
    rcases lr with _ | ⟨lrs, lrl, lrx, lrr⟩
    · rcases r with _ | ⟨rs, rl, rx, rr⟩ <;> rcases ll with _ | ⟨lls, lll, llx, llr⟩ <;> simp only [id] <;>
        (try split_ifs) <;>
        first
          | exact nil.mono (Nat.zero_le _)
          | exact (node hl hr).mono (by omega)
          | exact (node hl nil).mono (by omega)
          | exact (node h1 (node nil nil)).mono (by omega)
    · obtain ⟨a3, a4, h34, h3, h4⟩ := h2.inv hc
      rcases r with _ | ⟨rs, rl, rx, rr⟩ <;> rcases ll with _ | ⟨lls, lll, llx, llr⟩ <;> simp only [id] <;>
        (try split_ifs) <;>
        first
          | exact nil.mono (Nat.zero_le _)
          | exact (node hl hr).mono (by omega)
          | exact (node (node nil nil) (node nil nil)).mono (by omega)
          | exact (node h1 (node h2 hr)).mono (by omega)
          | exact (node (node h1 h3) (node h4 hr)).mono (by omega)

theorem balanceR_built (hc : Closed old) (x : ℤ) (hl : GrownLe old a l) (hr : GrownLe old b r) :
    GrownLe old (a + b + 3) (Ordnode.balanceR l x r) := by
  unfold Ordnode.balanceR Ordnode.singleton
  rcases r with _ | ⟨rs, rl, rx, rr⟩
  · rcases l with _ | ⟨ls, ll, lx, lr⟩ <;> simp only [id]
    · exact (node nil nil).mono (by omega)
    · exact (node hl nil).mono (by omega)
  · obtain ⟨a1, a2, h12, h1, h2⟩ := hr.inv hc
    rcases rl with _ | ⟨rls, rll, rlx, rlr⟩
    · rcases l with _ | ⟨ls, ll, lx, lr⟩ <;> rcases rr with _ | ⟨rrs, rrl, rrx, rrr⟩ <;> simp only [id] <;>
        (try split_ifs) <;>
        first
          | exact nil.mono (Nat.zero_le _)
          | exact (node hl hr).mono (by omega)
          | exact (node nil hr).mono (by omega)
          | exact (node (node nil nil) h2).mono (by omega)
    · obtain ⟨a3, a4, h34, h3, h4⟩ := h1.inv hc
      rcases l with _ | ⟨ls, ll, lx, lr⟩ <;> rcases rr with _ | ⟨rrs, rrl, rrx, rrr⟩ <;> simp only [id] <;>
        (try split_ifs) <;>
        first
          | exact nil.mono (Nat.zero_le _)
          | exact (node hl hr).mono (by omega)
          | exact (node (node nil nil) (node nil nil)).mono (by omega)
          | exact (node (node hl h1) h2).mono (by omega)
          | exact (node (node hl h3) (node h4 h2)).mono (by omega)

end Balance

/-! ### The operations -/

variable {old : Ordnode ℤ → Prop}

theorem insertS_builtLe (hc : Closed old) (x : ℤ) : ∀ t : Ordnode ℤ, old t →
    GrownLe old (4 * (insertS x t).cost) (insertS x t).val
  | .nil, _ => (node nil nil).mono (by simp [insertS])
  | .node s l y r, h => by
    obtain ⟨h1, h2⟩ := hc _ _ _ _ h
    have i1 := insertS_builtLe hc x l h1
    have i2 := insertS_builtLe hc x r h2
    simp only [insertS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
    split_ifs
    · exact (balanceL_built hc y i1 (of h2)).mono (by omega)
    · exact (balanceR_built hc y (of h1) i2).mono (by omega)
    · exact (node (of h1) (of h2)).mono (by omega)

theorem splitMinS_builtLe (hc : Closed old) : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ), old l → old r →
    GrownLe old (4 * (splitMinS l x r).cost) (splitMinS l x r).val.2
  | .nil, _, _, _, h => (of h).mono (Nat.zero_le _)
  | .node s ll lx lr, x, r, hl, hr => by
    obtain ⟨h1, h2⟩ := hc _ _ _ _ hl
    have i := splitMinS_builtLe hc ll lx lr h1 h2
    simp only [splitMinS, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact (balanceR_built hc x i (of hr)).mono (by omega)

theorem splitMaxS_builtLe (hc : Closed old) : ∀ (l : Ordnode ℤ) (x : ℤ) (r : Ordnode ℤ), old l → old r →
    GrownLe old (4 * (splitMaxS l x r).cost) (splitMaxS l x r).val.1
  | _, _, .nil, h, _ => (of h).mono (Nat.zero_le _)
  | l, x, .node s rl rx rr, hl, hr => by
    obtain ⟨h1, h2⟩ := hc _ _ _ _ hr
    have i := splitMaxS_builtLe hc rl rx rr h1 h2
    simp only [splitMaxS, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
    exact (balanceL_built hc x (of hl) i).mono (by omega)

theorem glueS_builtLe (hc : Closed old) : ∀ l r : Ordnode ℤ, old l → old r →
    GrownLe old (4 * (glueS l r).cost) (glueS l r).val
  | .nil, r, _, h => by cases r <;> exact (of h).mono (Nat.zero_le _)
  | .node _ _ _ _, .nil, h, _ => (of h).mono (Nat.zero_le _)
  | .node sl ll lx lr, .node sr rl rx rr, hl, hr => by
    obtain ⟨h1, h2⟩ := hc _ _ _ _ hl
    obtain ⟨h3, h4⟩ := hc _ _ _ _ hr
    have i1 := splitMaxS_builtLe hc ll lx lr h1 h2
    have i2 := splitMinS_builtLe hc rl rx rr h3 h4
    simp only [glueS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
    split_ifs
    · exact (balanceR_built hc _ i1 (of hr)).mono (by omega)
    · exact (balanceL_built hc _ (of hl) i2).mono (by omega)

theorem eraseS_builtLe (hc : Closed old) (x : ℤ) : ∀ t : Ordnode ℤ, old t →
    GrownLe old (4 * (eraseS x t).cost) (eraseS x t).val
  | .nil, _ => nil.mono (Nat.zero_le _)
  | .node s l y r, h => by
    obtain ⟨h1, h2⟩ := hc _ _ _ _ h
    have i1 := eraseS_builtLe hc x l h1
    have i2 := eraseS_builtLe hc x r h2
    have i3 := glueS_builtLe hc l r h1 h2
    simp only [eraseS, val_bind, val_ite, val_pure, cost_bind, cost_ite, cost_tick, cost_pure]
    split_ifs
    · exact (balanceR_built hc y i1 (of h2)).mono (by omega)
    · exact (balanceL_built hc y (of h1) i2).mono (by omega)
    · exact i3.mono (by omega)

/-- **Insertion** needs at most four new nodes for each step, on top of subtrees of the old tree. -/
theorem insertS_built (x : ℤ) (t : Ordnode ℤ) : GrownLe (SubT t) (4 * (insertS x t).cost) (insertS x t).val :=
  insertS_builtLe (closed_sub t) x t (sub_self t)

/-- **Deletion** needs at most four new nodes for each step, on top of subtrees of the old tree. -/
theorem eraseS_built (x : ℤ) (t : Ordnode ℤ) : GrownLe (SubT t) (4 * (eraseS x t).cost) (eraseS x t).val :=
  eraseS_builtLe (closed_sub t) x t (sub_self t)

end RangeLIS.SqrtAlg
