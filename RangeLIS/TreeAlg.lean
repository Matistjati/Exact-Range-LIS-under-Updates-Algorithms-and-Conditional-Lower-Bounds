import RangeLIS.TreeAlgTreeRun

/-!
# The transposed kernel tree with stored points: exact answers, running times and memory

Definitions: `TreeAlgDefs.lean`. Unit of cost: `CostModel.lean`. For every cap `τ`, every initial array of `n` cells
and every sequence `ops` of assignments (positions `≥ n` are allowed and change nothing), with
`lgn n = ⌊log₂(n + 2)⌋ + 1`:
* `treeCap_exact`: every query (any `l`, `r`) answers `min(LIS(A[l..r]), τ)`;
* `treeCap_query_cost`: a query takes `O(log² n)` steps;
* `treeCap_build_cost`: preprocessing takes `O(n log⁴ n)` steps;
* `treeCap_assign_cost`: one assignment takes `O(n log⁵ n)` steps in the worst case (`treeCap_assign_cost4`:
  `O(n log⁴ n)`);
* `treeCap_total`: all assignments together take `O((τ + 1) log⁵ n)` steps each, on average over the sequence;
* `treeCap_memory`: the steps spent on what is stored, since everything was last made from the array, are
  `O(n log⁵ n)`.

The tree: `TreeAlgTree.lean` (correctness), `TreeAlgTreeBal.lean` (shape, depth), `TreeAlgTreeCost.lean` (steps,
potential), `TreeAlgTreeRun.lean` (one assignment).
-/

namespace RangeLIS.TreeAlg

open Steps

/-! ### The price of one phase, in closed form -/

def cPhA : ℕ := 5 * (cNode + 5 * cMk + 21)
def cPhW : ℕ := 5 * cNode + 15 * cMk + 65

theorem phA_le (τ n : ℕ) : phA τ n ≤ cPhA * (τ + 1) * lgn n ^ 5 := by
  have h1 : 1 * 1 ≤ (τ + 1) * lgn n ^ 4 := Nat.mul_le_mul (by omega) (one_le_lgn_pow n 4)
  have h2 : cNode * (min τ n + 1) * lgn n ^ 3 ≤ cNode * (τ + 1) * lgn n ^ 4 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_right (by have := lgn_ge_two n; omega) (by omega))
  have h3 : 5 * (cMk + 4) * 1 * lgn n ^ 4 ≤ 5 * (cMk + 4) * (τ + 1) * lgn n ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h4 : nodeC τ n + price n ≤ (cNode + 5 * cMk + 21) * (τ + 1) * lgn n ^ 4 := by
    have e1 : (cNode + 5 * cMk + 21) * (τ + 1) * lgn n ^ 4 = (τ + 1) * lgn n ^ 4 + cNode * (τ + 1) * lgn n ^ 4 +
        5 * (cMk + 4) * (τ + 1) * lgn n ^ 4 := by ring
    rw [Nat.mul_one] at h3
    unfold nodeC price
    omega
  calc phA τ n ≤ 5 * lgn n * ((cNode + 5 * cMk + 21) * (τ + 1) * lgn n ^ 4) := Nat.mul_le_mul_left _ h4
    _ = cPhA * (τ + 1) * lgn n ^ 5 := by unfold cPhA; ring

theorem phW_le (τ n : ℕ) : phW τ n ≤ cPhW * (n + 1) * lgn n ^ 4 := by
  have h1 : 5 * cNode * (min τ n + 1) * lgn n ^ 4 ≤ 5 * cNode * (n + 1) * lgn n ^ 4 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : 1 * lgn n ≤ (n + 1) * lgn n ^ 4 := Nat.mul_le_mul (by omega) (Nat.le_self_pow (by norm_num) _)
  have e1 : phW τ n = 5 * lgn n + 5 * cNode * (min τ n + 1) * lgn n ^ 4 + 15 * (cMk + 4) * (n + 1) * lgn n ^ 4 := by
    unfold phW nodeC price; ring
  have e2 : cPhW * (n + 1) * lgn n ^ 4 = 5 * ((n + 1) * lgn n ^ 4) + 5 * cNode * (n + 1) * lgn n ^ 4 +
      15 * (cMk + 4) * (n + 1) * lgn n ^ 4 := by unfold cPhW; ring
  omega

/-! ### Constants -/

/-- preprocessing -/
def cBuild : ℕ := cFresh + 2
/-- one assignment, worst case -/
def cAssign : ℕ := cFresh + 2 * cPhW + 2
/-- one assignment, amortised -/
def cTotal : ℕ := cFresh + 2 * cPhA + 4
/-- memory -/
def cMemory : ℕ := cFresh + 2 * cPhA + 4

/-! ### Runs -/

theorem tcBuild_spec (τ : ℕ) (a : Arr) : (tcBuild τ a).val = (fresh τ a.toArray).val ∧
    (tcBuild τ a).cost ≤ cBuild * (a.length + 1) * lgn a.length ^ 4 := by
  refine ⟨rfl, ?_⟩
  have h1 := (fresh_spec τ a).2.2.2
  have h2 : (a.length + 1) * 1 ≤ (a.length + 1) * lgn a.length ^ 4 := Nat.mul_le_mul_left _ (one_le_lgn_pow _ 4)
  have e1 : cBuild * (a.length + 1) * lgn a.length ^ 4 =
      cFresh * (a.length + 1) * lgn a.length ^ 4 + 2 * ((a.length + 1) * lgn a.length ^ 4) := by unfold cBuild; ring
  simp only [tcBuild, cost_bind, cost_tick, cost_toArrayL, val_toArrayL]
  omega

theorem booked_append (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    booked τ a₀ (ops ++ [o]) = book τ (booked τ a₀ ops) o := by
  simp only [booked, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem treeCap_append (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    treeCap τ a₀ (ops ++ [o]) = (tcAssign τ (treeCap τ a₀ ops) o.1 o.2).val := by
  simp only [treeCap, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The book is kept beside the run. -/
theorem booked_fst (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : (booked τ a₀ ops).1 = treeCap τ a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops o ih => rw [booked_append, treeCap_append, ← ih]; rfl

theorem tcTotal_append (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    tcTotal τ a₀ (ops ++ [o]) = tcTotal τ a₀ ops + (tcAssign τ (treeCap τ a₀ ops) o.1 o.2).cost := by
  unfold tcTotal
  rw [booked_append, ← booked_fst]
  rfl

theorem tcMemory_append (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (o : ℕ × Option ℤ) :
    tcMemory τ a₀ (ops ++ [o]) =
      if (treeCap τ a₀ (ops ++ [o])).clock = 0 then (tcAssign τ (treeCap τ a₀ ops) o.1 o.2).cost
      else tcMemory τ a₀ ops + (tcAssign τ (treeCap τ a₀ ops) o.1 o.2).cost := by
  unfold tcMemory
  rw [booked_append, treeCap_append, ← booked_fst]
  rfl

/-- The invariant holds after every sequence of assignments. -/
theorem treeCap_inv (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    Inv τ (opsApply a₀ ops) (treeCap τ a₀ ops) := by
  induction ops using List.reverseRecOn with
  | nil => exact (fresh_spec τ a₀).1
  | append_singleton ops o ih =>
    rw [treeCap_append]
    have e : opsApply a₀ (ops ++ [o]) = (opsApply a₀ ops).set o.1 o.2 := by
      simp only [opsApply, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    exact (assign_spec ih o.1 o.2).1

/-- The period: `n + 1 ≤ period (τ + 1)`, and a clock below it has `clock (τ + 1) ≤ n`. -/
theorem period_ge (τ n : ℕ) : n + 1 ≤ period τ n * (τ + 1) := by
  have := Nat.lt_div_mul_add (a := n) (Nat.succ_pos τ)
  have e : period τ n * (τ + 1) = n / (τ + 1) * (τ + 1) + (τ + 1) := Nat.succ_mul _ _
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem clock_le {τ n c : ℕ} (h : c < period τ n) : c * (τ + 1) ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 h)).trans (Nat.div_mul_le_self n (τ + 1))

/-- What an assignment puts aside for making everything anew. -/
def share (τ n : ℕ) : ℕ := (cFresh + 2) * (τ + 1) * lgn n ^ 4

theorem total_pot (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    tcTotal τ a₀ ops + pot (price a₀.length) (treeCap τ a₀ ops).tree + (treeCap τ a₀ ops).clock * share τ a₀.length ≤
      ops.length * (2 * phA τ a₀.length + 2 + share τ a₀.length) := by
  induction ops using List.reverseRecOn with
  | nil =>
    obtain ⟨-, h2, h3, -⟩ := fresh_spec τ a₀
    have e1 : (treeCap τ a₀ []).clock = 0 := h2
    have e2 : pot (price a₀.length) (treeCap τ a₀ []).tree = 0 := h3
    have e3 : tcTotal τ a₀ [] = 0 := rfl
    rw [e1, e2, e3]; simp
  | append_singleton ops o ih =>
    have h := (assign_spec (treeCap_inv τ a₀ ops) o.1 o.2).2
    rw [length_opsApply, ← treeCap_append] at h
    rw [tcTotal_append, List.length_append, List.length_singleton, Nat.succ_mul]
    generalize ops.length * (2 * phA τ a₀.length + 2 + share τ a₀.length) = X at *
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, -⟩
    · rw [h2, h3, Nat.zero_mul]
      have h5 : (cFresh + 2) * (a₀.length + 1) * lgn a₀.length ^ 4 ≤
          ((treeCap τ a₀ ops).clock + 1) * share τ a₀.length := by
        have h6 := (period_ge τ a₀.length).trans (Nat.mul_le_mul_right (τ + 1) h1)
        calc (cFresh + 2) * (a₀.length + 1) * lgn a₀.length ^ 4
            ≤ (cFresh + 2) * (((treeCap τ a₀ ops).clock + 1) * (τ + 1)) * lgn a₀.length ^ 4 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6)
          _ = ((treeCap τ a₀ ops).clock + 1) * share τ a₀.length := by unfold share; ring
      have h8 : ((treeCap τ a₀ ops).clock + 1) * share τ a₀.length =
          (treeCap τ a₀ ops).clock * share τ a₀.length + share τ a₀.length := Nat.succ_mul _ _
      have h7 : 1 * 1 ≤ (a₀.length + 1) * lgn a₀.length ^ 4 := Nat.mul_le_mul (by omega) (one_le_lgn_pow _ 4)
      have e1 : (cFresh + 2) * (a₀.length + 1) * lgn a₀.length ^ 4 =
        cFresh * (a₀.length + 1) * lgn a₀.length ^ 4 + 2 * ((a₀.length + 1) * lgn a₀.length ^ 4) := by ring
      omega
    · rw [h1, Nat.succ_mul]
      omega

theorem memory_pot (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    tcMemory τ a₀ ops + pot (price a₀.length) (treeCap τ a₀ ops).tree ≤
      cBuild * (a₀.length + 1) * lgn a₀.length ^ 4 + (treeCap τ a₀ ops).clock * (2 * phA τ a₀.length + 2) := by
  induction ops using List.reverseRecOn with
  | nil =>
    have h1 := (tcBuild_spec τ a₀).2
    have e2 : pot (price a₀.length) (treeCap τ a₀ []).tree = 0 := (fresh_spec τ a₀).2.2.1
    have e3 : tcMemory τ a₀ [] = (tcBuild τ a₀).cost := rfl
    rw [e2, e3]; omega
  | append_singleton ops o ih =>
    have h := (assign_spec (treeCap_inv τ a₀ ops) o.1 o.2).2
    rw [length_opsApply, ← treeCap_append] at h
    rw [tcMemory_append]
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, -⟩
    · rw [ite_eq_left h2, h3]
      have h7 : 1 * 1 ≤ (a₀.length + 1) * lgn a₀.length ^ 4 := Nat.mul_le_mul (by omega) (one_le_lgn_pow _ 4)
      have e1 : cBuild * (a₀.length + 1) * lgn a₀.length ^ 4 =
        cFresh * (a₀.length + 1) * lgn a₀.length ^ 4 + 2 * ((a₀.length + 1) * lgn a₀.length ^ 4) := by
        unfold cBuild; ring
      omega
    · rw [ite_eq_right (by omega), h1, Nat.succ_mul]
      omega

/-! ### The theorems -/

/-- **Preprocessing.** -/
theorem treeCap_build_cost (τ : ℕ) (a₀ : Arr) :
    (tcBuild τ a₀).cost ≤ cBuild * (a₀.length + 1) * lgn a₀.length ^ 4 := (tcBuild_spec τ a₀).2

/-- **One query.** -/
theorem treeCap_query_cost (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (tcQuery (treeCap τ a₀ ops) l r).cost ≤ (cWin + 1) * lgn a₀.length ^ 2 := by
  have h := treeCap_inv τ a₀ ops
  have hs : (treeCap τ a₀ ops).arr.size = a₀.length := by rw [h.arr, List.size_toArray, length_opsApply]
  have hC := posC_kwin τ (posSort_strict h.tree.cells.pos) (opsApply a₀ ops).length
  have hw := (win_spec hC h.tree.ok.ker (min_le_right (r + 1) _) l).2
  rw [length_opsApply] at hw
  simp only [tcQuery, cost_bind, cost_tick, hs]
  have := one_le_lgn_pow a₀.length 2
  rw [Nat.succ_mul]
  omega

/-- **One assignment, worst case**, with `log⁴ n`. -/
theorem treeCap_assign_cost4 (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    (tcAssign τ (treeCap τ a₀ ops) x v).cost ≤ cAssign * (a₀.length + 1) * lgn a₀.length ^ 4 := by
  have h := (assign_spec (treeCap_inv τ a₀ ops) x v).2
  rw [length_opsApply] at h
  have h1 := phW_le τ a₀.length
  have h7 : 1 * 1 ≤ (a₀.length + 1) * lgn a₀.length ^ 4 := Nat.mul_le_mul (by omega) (one_le_lgn_pow _ 4)
  have e1 : cAssign * (a₀.length + 1) * lgn a₀.length ^ 4 = cFresh * (a₀.length + 1) * lgn a₀.length ^ 4 +
      2 * (cPhW * (a₀.length + 1) * lgn a₀.length ^ 4) + 2 * ((a₀.length + 1) * lgn a₀.length ^ 4) := by
    unfold cAssign; ring
  rcases h with ⟨-, -, -, h4⟩ | ⟨-, -, h4⟩ <;> omega

/-- **One assignment, worst case.** -/
theorem treeCap_assign_cost (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    (tcAssign τ (treeCap τ a₀ ops) x v).cost ≤ cAssign * (a₀.length + 1) * lgn a₀.length ^ 5 :=
  (treeCap_assign_cost4 τ a₀ ops x v).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := lgn_ge_two a₀.length; omega) (by omega)))

/-- **All assignments together.** -/
theorem treeCap_total (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    tcTotal τ a₀ ops ≤ ops.length * (cTotal * (τ + 1) * lgn a₀.length ^ 5) := by
  have h := total_pot τ a₀ ops
  have h1 : 2 * phA τ a₀.length + 2 + share τ a₀.length ≤ cTotal * (τ + 1) * lgn a₀.length ^ 5 := by
    have h2 := phA_le τ a₀.length
    have h3 : 1 * 1 ≤ (τ + 1) * lgn a₀.length ^ 5 := Nat.mul_le_mul (by omega) (one_le_lgn_pow _ 5)
    have h4 : share τ a₀.length ≤ (cFresh + 2) * (τ + 1) * lgn a₀.length ^ 5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := lgn_ge_two a₀.length; omega) (by omega))
    have e1 : cTotal * (τ + 1) * lgn a₀.length ^ 5 = (cFresh + 2) * (τ + 1) * lgn a₀.length ^ 5 +
        2 * (cPhA * (τ + 1) * lgn a₀.length ^ 5) + 2 * ((τ + 1) * lgn a₀.length ^ 5) := by unfold cTotal; ring
    omega
  have h5 := Nat.mul_le_mul_left ops.length h1
  omega

/-- **Memory**: the steps spent on what is stored, since everything was last made from the array. -/
theorem treeCap_memory (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    tcMemory τ a₀ ops ≤ cMemory * (a₀.length + 1) * lgn a₀.length ^ 5 := by
  have h := memory_pot τ a₀ ops
  have hc := (treeCap_inv τ a₀ ops).clock
  rw [length_opsApply] at hc
  have h1 : 2 * phA τ a₀.length + 2 ≤ (τ + 1) * ((2 * cPhA + 2) * lgn a₀.length ^ 5) := by
    have h2 := phA_le τ a₀.length
    have h3 : 1 * 1 ≤ (τ + 1) * lgn a₀.length ^ 5 := Nat.mul_le_mul (by omega) (one_le_lgn_pow _ 5)
    have e1 : (τ + 1) * ((2 * cPhA + 2) * lgn a₀.length ^ 5) =
        2 * (cPhA * (τ + 1) * lgn a₀.length ^ 5) + 2 * ((τ + 1) * lgn a₀.length ^ 5) := by ring
    omega
  have h4 : (treeCap τ a₀ ops).clock * (2 * phA τ a₀.length + 2) ≤
      (a₀.length + 1) * ((2 * cPhA + 2) * lgn a₀.length ^ 5) := by
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((clock_le hc).trans (Nat.le_succ _))
  have h5 : cBuild * (a₀.length + 1) * lgn a₀.length ^ 4 ≤ cBuild * (a₀.length + 1) * lgn a₀.length ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := lgn_ge_two a₀.length; omega) (by omega))
  have e1 : cMemory * (a₀.length + 1) * lgn a₀.length ^ 5 = cBuild * (a₀.length + 1) * lgn a₀.length ^ 5 +
      (a₀.length + 1) * ((2 * cPhA + 2) * lgn a₀.length ^ 5) := by unfold cMemory cBuild; ring
  omega

/-- **Every answer is exact.** -/
theorem treeCap_exact (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (l r : ℕ) :
    (tcQuery (treeCap τ a₀ ops) l r).val = min (rangeLis (opsApply a₀ ops) l r) τ := by
  have h := treeCap_inv τ a₀ ops
  generalize treeCap τ a₀ ops = S at *
  generalize opsApply a₀ ops = A at *
  have hs : S.arr.size = A.length := by rw [h.arr, List.size_toArray]
  have hsD := posSort_strict h.tree.cells.pos
  have hpts : posSort (cellsT S.tree) = pts A 0 (A.length - 1) :=
    pos_eq_of_mem_iff hsD (pts_pairwise _ _ _) fun y => by
      rw [mem_posSort, h.mem, kt_mem_pts]
      exact ⟨fun h => ⟨Nat.zero_le _, by have := lt_of_get_some h; omega, h⟩, fun h => h.2.2⟩
  have hC := posC_kwin τ hsD A.length
  have hw := (win_spec hC h.tree.ok.ker (min_le_right (r + 1) A.length) l).1
  simp only [tcQuery, val_bind, hs, hw]
  have hcut : rangeLis A l r = rangeLis A l (min (r + 1) A.length - 1) ∨ min (r + 1) A.length = 0 := by
    rcases Nat.eq_zero_or_pos (min (r + 1) A.length) with h0 | h0
    · exact Or.inr h0
    · left
      unfold rangeLis seg
      rw [Nat.sub_add_cancel h0, List.take_eq_take_min]
  rcases Nat.lt_or_ge l (min (r + 1) A.length) with h1 | h1
  · rw [ite_eq_left h1.le, hpts, hcut.resolve_right (by omega), ← posC_root τ A (by omega) (by omega),
      Nat.sub_add_cancel (by omega)]
  · have h0 : rangeLis A l r = 0 := by
      unfold rangeLis seg
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; exact h1)]
      rfl
    rw [h0, Nat.zero_min]
    split_ifs with h2
    · rw [← le_antisymm h1 h2]; exact hC.diag _ (min_le_right _ _)
    · rfl

end RangeLIS.TreeAlg
