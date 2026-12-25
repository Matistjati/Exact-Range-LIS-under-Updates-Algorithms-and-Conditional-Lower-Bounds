import RangeLIS.SqrtAlgBal

/-!
# Periodic rebuilds: the structure of Theorem A in `Õ(N)` memory

`balAlg` updates search trees by copying paths, so old and new versions share nodes, and after many assignments they
stop sharing: its memory can grow to about `N^(3/2)`. `renew P per` rebuilds the whole structure `P` from the current
array at every `R`-th assignment, `R = per N` (Lemma G of `solution/IMPROVEMENT_2.md` does this for the versions only).

**Memory.** The cost model has no pointers. What is measured is `memory`: the steps spent on the structure since it was
last built from an array. By reading: one step creates at most a constant number of cells, and a rebuilt structure
shares nothing with the old one, whose cells are freed at once. So what is stored never has more than a constant times
`memory` cells. Between two rebuilds only what a query makes has to be freed; it is at most a constant times the steps
of the query and is not in `memory`. This is the memory between two operations: while the structure is built again, the
old one still exists.

`renew_exact`: the answers stay right. `renew_memory`: at most one build and `R` assignments. `renew_amortised`: the
first `m` assignments together take at most `m` times one assignment plus `m / R` builds.
-/

namespace RangeLIS

open Steps

namespace Renew

/-- The cells `i, …, i + cnt − 1` of an array as a list. -/
def cells (A : Array (Option ℤ)) : ℕ → ℕ → Steps Arr
  | _, 0 => do tick; return []
  | i, cnt + 1 => do tick; let r ← cells A (i + 1) cnt; return A.getD i none :: r

/-- The structure, the current array, the period, and the number of assignments since the last rebuild. -/
structure State (P : PrefixAlg) where
  inst : P.St
  arr : Array (Option ℤ)
  period : ℕ
  clock : ℕ

/-- Preprocessing: `per` computes the period from the number of cells. -/
def build (P : PrefixAlg) (per : ℕ → Steps ℕ) (a : Arr) : Steps (State P) := do
  tick
  let A ← toArrayL a
  let R ← per A.size
  let s ← P.build a
  return ⟨s, A, R, 0⟩

/-- An assignment. The `R`-th one after a rebuild builds the structure again instead of passing it on. -/
def assign (P : PrefixAlg) (S : State P) (x : ℕ) (v : Option ℤ) : Steps (State P) := do
  tick
  let A ← writeA S.arr x v
  if S.clock + 1 < S.period then
    let s ← P.assign S.inst x v
    return ⟨s, A, S.period, S.clock + 1⟩
  else
    let l ← cells A 0 A.size
    let s ← P.build l
    return ⟨s, A, S.period, 0⟩

end Renew

/-- `P`, built again at every `per n`-th assignment. -/
def renew (P : PrefixAlg) (per : ℕ → Steps ℕ) : PrefixAlg where
  St := Renew.State P
  build := Renew.build P per
  assign := Renew.assign P
  ask := fun S r => P.ask S.inst r

namespace Renew

variable (P : PrefixAlg) (per : ℕ → Steps ℕ)

/-- One assignment `o`, with the steps `m` spent on the structure since it was last built. -/
def ledger (Sm : State P × ℕ) (o : ℕ × Option ℤ) : State P × ℕ :=
  ((assign P Sm.1 o.1 o.2).val,
    if Sm.1.clock + 1 < Sm.1.period then Sm.2 + (assign P Sm.1 o.1 o.2).cost else (assign P Sm.1 o.1 o.2).cost)

/-- The steps spent on what is stored after the assignments `ops`, since it was last built from an array. -/
def memory (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ :=
  (ops.foldl (ledger P) ((build P per a₀).val, (build P per a₀).cost)).2

/-- The steps of all assignments `ops` together. -/
def total (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ :=
  (ops.foldl (fun (Sm : State P × ℕ) o => ((assign P Sm.1 o.1 o.2).val, Sm.2 + (assign P Sm.1 o.1 o.2).cost))
    ((build P per a₀).val, 0)).2

/-! ### Proofs -/

variable {P per}

theorem cells_spec (A : Array (Option ℤ)) : ∀ cnt i,
    (cells A i cnt).val = (List.range' i cnt).map (fun j => A.getD j none) ∧ (cells A i cnt).cost = cnt + 1
  | 0, _ => ⟨rfl, rfl⟩
  | cnt + 1, i => by
    obtain ⟨h1, h2⟩ := cells_spec A cnt (i + 1)
    simp only [cells, val_bind, cost_bind, cost_tick, val_pure, cost_pure, h1, h2, List.range'_succ, List.map_cons]
    exact ⟨trivial, by omega⟩

theorem cells_all (a : Arr) : (cells a.toArray 0 a.toArray.size).val = a := by
  rw [(cells_spec _ _ _).1]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < a.length
  · simp [hi]
  · simp [hi]

/-- `S` stores the array `a` of `n` cells, in an instance that was built from an array of `n` cells. -/
structure Inv (n R : ℕ) (S : State P) (a : Arr) : Prop where
  inst : ∃ a' ops, a'.length = n ∧ P.run a' ops = S.inst ∧ opsApply a' ops = a
  arr : S.arr = a.toArray
  period : S.period = R
  clock : S.clock < R
  len : a.length = n

variable {n cb ca cq p R : ℕ}

theorem inv_build (hR : 1 ≤ R) (hp : (per n).val = R) (a₀ : Arr) (hn : a₀.length = n) :
    Inv n R (build P per a₀).val a₀ :=
  ⟨⟨a₀, [], hn, rfl, rfl⟩, rfl, by simp [build, hn, hp], hR, hn⟩

theorem inv_assign {S : State P} {a : Arr} (h : Inv n R S a) (x : ℕ) (v : Option ℤ) :
    Inv n R (assign P S x v).val (a.set x v) ∧
    (assign P S x v).val.clock = (if S.clock + 1 < S.period then S.clock + 1 else 0) := by
  obtain ⟨⟨a', ops, h1, h2, h3⟩, h4, h5, h6, h7⟩ := h
  have hA : (S.arr.setIfInBounds x v) = (a.set x v).toArray := by rw [h4]; simp
  unfold assign
  by_cases hc : S.clock + 1 < S.period
  · simp only [hc, ite_true, val_bind, val_pure, val_writeA, hA]
    refine ⟨⟨⟨a', ops ++ [(x, v)], h1, ?_, ?_⟩, rfl, h5, h5 ▸ hc, by simp [h7]⟩, trivial⟩
    · rw [← h2]; simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, List.foldl_append]
    · rw [← h3]; simp [opsApply, List.foldl_append]
  · simp only [hc, ite_false, val_bind, val_pure, val_writeA, hA, cells_all]
    exact ⟨⟨⟨a.set x v, [], by simp [h7], rfl, rfl⟩, rfl, h5, Nat.zero_lt_of_lt h6, by simp [h7]⟩, trivial⟩

theorem cost_assign (hb : P.Bounds n cb ca cq) {S : State P} {a : Arr} (h : Inv n R S a) (x : ℕ) (v : Option ℤ) :
    (assign P S x v).cost ≤ if S.clock + 1 < S.period then ca + 2 else cb + n + 3 := by
  obtain ⟨⟨a', ops, h1, h2, -⟩, h4, -, -, h7⟩ := h
  have hA : (S.arr.setIfInBounds x v) = (a.set x v).toArray := by rw [h4]; simp
  unfold assign
  by_cases hc : S.clock + 1 < S.period
  · have := hb.assign_le a' h1 ops x v
    rw [h2] at this
    simp only [hc, ite_true, cost_bind, cost_pure, cost_tick, cost_writeA]
    omega
  · have h8 := hb.build_le (a.set x v) (by simp [h7])
    have h9 := (cells_spec (a.set x v).toArray (a.set x v).toArray.size 0).2
    have h10 : (a.set x v).toArray.size = n := by simp [h7]
    simp only [hc, ite_false, cost_bind, cost_pure, cost_tick, cost_writeA, val_writeA, hA, cells_all]
    rw [h9, h10]
    omega

theorem cost_build (hb : P.Bounds n cb ca cq) (hp : (per n).cost ≤ p) (a₀ : Arr) (hn : a₀.length = n) :
    (build P per a₀).cost ≤ cb + n + p + 2 := by
  have := hb.build_le a₀ hn
  simp only [build, cost_bind, cost_tick, cost_toArrayL, val_toArrayL, List.size_toArray, cost_pure, hn]
  omega

theorem run_inv (hR : 1 ≤ R) (hp : (per n).val = R) (a₀ : Arr) (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) :
    Inv n R ((renew P per).run a₀ ops) (opsApply a₀ ops) := by
  induction ops using List.reverseRecOn with
  | nil => exact inv_build hR hp a₀ hn
  | append_singleton ops o ih =>
    have := (inv_assign ih o.1 o.2).1
    simpa [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, opsApply, List.foldl_append, renew] using this

/-- The ledger follows the structure itself. -/
theorem ledger_fst (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (m : ℕ) :
    (ops.foldl (ledger P) ((build P per a₀).val, m)).1 = (renew P per).run a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops o ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ledger, ih]
    simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, renew, List.foldl_append]

theorem total_fst (a₀ : Arr) (ops : List (ℕ × Option ℤ)) (m : ℕ) :
    (ops.foldl (fun (Sm : State P × ℕ) o => ((assign P Sm.1 o.1 o.2).val, Sm.2 + (assign P Sm.1 o.1 o.2).cost))
      ((build P per a₀).val, m)).1 = (renew P per).run a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops o ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, renew, List.foldl_append]

/-- **Correctness** is kept. -/
theorem renew_exact (hP : P.toOneSided.Exact) (hper : ∀ n, 1 ≤ (per n).val) : (renew P per).toOneSided.Exact := by
  intro a₀ ops r
  obtain ⟨⟨a', ops', -, h2, h3⟩, -⟩ := run_inv (P := P) (hper a₀.length) rfl a₀ rfl ops
  have := hP a' ops' r
  rw [h3] at this
  rw [← this]
  change (P.ask ((renew P per).run a₀ ops).inst r).val = (P.ask (P.run a' ops') r).val
  rw [h2]

/-- **Memory**: one build and fewer than `R` assignments, in every state. -/
theorem renew_memory (hb : P.Bounds n cb ca cq) (hR : 1 ≤ R) (hp : (per n).val = R) (hp' : (per n).cost ≤ p)
    (a₀ : Arr) (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) :
    memory P per a₀ ops ≤ cb + n + p + 3 + R * (ca + 2) := by
  have key : memory P per a₀ ops ≤ cb + n + p + 3 + ((renew P per).run a₀ ops).clock * (ca + 2) := by
    induction ops using List.reverseRecOn with
    | nil => exact (cost_build hb hp' a₀ hn).trans (by omega)
    | append_singleton ops o ih =>
      have hi := run_inv (P := P) hR hp a₀ hn ops
      have h1 := cost_assign hb hi o.1 o.2
      have h2 := (inv_assign hi o.1 o.2).2
      have h3 : (renew P per).run a₀ (ops ++ [o]) = (assign P ((renew P per).run a₀ ops) o.1 o.2).val := by
        simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, renew, List.foldl_append]
      have h4 : memory P per a₀ (ops ++ [o]) =
          if ((renew P per).run a₀ ops).clock + 1 < ((renew P per).run a₀ ops).period then
            memory P per a₀ ops + (assign P ((renew P per).run a₀ ops) o.1 o.2).cost
          else (assign P ((renew P per).run a₀ ops) o.1 o.2).cost := by
        unfold memory
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, ledger, ledger_fst]
      rw [h3, h2, h4]
      by_cases hc : ((renew P per).run a₀ ops).clock + 1 < ((renew P per).run a₀ ops).period
      · simp only [hc, ite_true] at h1 ⊢
        rw [Nat.add_mul]
        omega
      · simp only [hc, ite_false] at h1 ⊢
        omega
  exact key.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (run_inv (P := P) hR hp a₀ hn ops).clock.le) _)

/-- **Time**: `m` assignments take at most `m` single ones and `m / R` builds. -/
theorem renew_amortised (hb : P.Bounds n cb ca cq) (hR : 1 ≤ R) (hp : (per n).val = R)
    (a₀ : Arr) (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) :
    total P per a₀ ops ≤ ops.length * (ca + 2) + ops.length / R * (cb + n + 3) := by
  have key : ∃ j, j * R + ((renew P per).run a₀ ops).clock ≤ ops.length ∧
      total P per a₀ ops ≤ ops.length * (ca + 2) + j * (cb + n + 3) := by
    induction ops using List.reverseRecOn with
    | nil => exact ⟨0, by simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, renew, build], by simp [total]⟩
    | append_singleton ops o ih =>
      obtain ⟨j, j1, j2⟩ := ih
      have hi := run_inv (P := P) hR hp a₀ hn ops
      have h1 := cost_assign hb hi o.1 o.2
      have h2 := (inv_assign hi o.1 o.2).2
      have h3 : (renew P per).run a₀ (ops ++ [o]) = (assign P ((renew P per).run a₀ ops) o.1 o.2).val := by
        simp [PrefixAlg.run, OneSided.run, PrefixAlg.toOneSided, renew, List.foldl_append]
      have h4 : total P per a₀ (ops ++ [o]) =
          total P per a₀ ops + (assign P ((renew P per).run a₀ ops) o.1 o.2).cost := by
        unfold total
        rw [List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, total_fst]
      rw [h3, h2, h4, List.length_append, List.length_singleton]
      by_cases hc : ((renew P per).run a₀ ops).clock + 1 < ((renew P per).run a₀ ops).period
      · simp only [hc, ite_true] at h1 ⊢
        exact ⟨j, by omega, by rw [Nat.add_mul]; omega⟩
      · simp only [hc, ite_false] at h1 ⊢
        have h5 := hi.period
        have h6 := hi.clock
        exact ⟨j + 1, by rw [Nat.add_mul]; omega, by rw [Nat.add_mul, Nat.add_mul]; omega⟩
  obtain ⟨j, j1, j2⟩ := key
  exact j2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    ((Nat.le_div_iff_mul_le hR).2 ((Nat.le_add_right _ _).trans j1))) _)

end Renew

/-! ### The structure with balanced blocks

`b = balLen n ≈ √(n log n)`, and the period is the number of blocks, `R ≈ n / b`. Then `R` assignments take
`R · O(b L²) = O(n L²)` steps, as many as one build, and one build for `R` assignments adds `O(n L²) / R = O(b L²)` to each. -/

open Renew SqrtAlg

/-- The period for `n` cells: `⌊n / b⌋ + 1`, `b` the balanced block length. -/
def balPeriod (n : ℕ) : Steps ℕ := do let b ← blockS n; return n / b + 1

/-- The structure with balanced blocks, built again at every `(⌊n / b⌋ + 1)`-th assignment. -/
def balAlgLean : PrefixAlg := renew balAlg balPeriod

/-- The length of a longest increasing subsequence of the whole array, stored with the state. -/
def leanReport (S : balAlgLean.St) : Steps ℕ := balReport (Renew.State.inst S)

theorem balAlgLean_exact : balAlgLean.toOneSided.Exact := renew_exact balAlg_exact fun _ => Nat.succ_pos _

theorem leanReport_exact (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    (leanReport (balAlgLean.run a₀ ops)).val = lis (vals (opsApply a₀ ops)) := by
  obtain ⟨⟨a', ops', -, h2, h3⟩, -⟩ := run_inv (P := balAlg)
    (per := balPeriod) (Nat.succ_pos _) rfl a₀ rfl ops
  have := balReport_exact a' ops'
  rw [h3, h2] at this
  exact this

theorem leanReport_cost (S : balAlgLean.St) : (leanReport S).cost = 1 := balReport_cost _

section
variable (a₀ : Arr)

theorem per_val : (balPeriod a₀.length).val = a₀.length / balLen a₀.length + 1 := by
  simp [balPeriod, blockS_val]

theorem per_cost : (balPeriod a₀.length).cost ≤ 3 * (Nat.log 2 (a₀.length + 2) + 1) + 3 := by
  have h1 := blockS_cost a₀.length
  simp only [balPeriod, cost_bind, cost_pure]
  omega

/-- The sizes in play: `L = log₂ (n + 2) + 1`, `b = balLen n`, `R = n / b + 1`. -/
private theorem sizes (n : ℕ) : 1 ≤ Nat.log 2 (n + 2) + 1 ∧ 1 ≤ balLen n ∧ balLen n ≤ n + 1 ∧
    n + 1 ≤ (n / balLen n + 1) * balLen n ∧ (n / balLen n + 1) * balLen n ≤ 2 * (n + 1) := by
  have h1 := balLen_pos n
  have h2 := balLen_le n
  refine ⟨by omega, h1, h2, ?_, ?_⟩
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add h1
  · have := Nat.div_mul_le_self n (balLen n)
    rw [Nat.add_mul, Nat.one_mul]; omega

theorem balAlgLean_build_cost : (balAlgLean.build a₀).cost ≤
    5520 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 := by
  have h := cost_build (P := balAlg) (balAlg_bounds a₀.length) (per_cost a₀) a₀ rfl
  refine h.trans ?_
  obtain ⟨h1, -⟩ := sizes a₀.length
  generalize Nat.log 2 (a₀.length + 2) + 1 = L at *
  have h3 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have h4 := Nat.le_mul_of_pos_left (L ^ 2) (Nat.succ_pos a₀.length)
  have h5 : a₀.length + 1 ≤ (a₀.length + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_assoc, Nat.mul_assoc]
  simp only [Nat.succ_eq_add_one] at h4
  omega

/-- One assignment, worst case: at most a rebuild. -/
theorem balAlgLean_assign_cost (ops : List (ℕ × Option ℤ)) (x : ℕ) (v : Option ℤ) :
    (balAlgLean.assign (balAlgLean.run a₀ ops) x v).cost ≤
      170002 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 := by
  have hi := run_inv (P := balAlg) (R := a₀.length / balLen a₀.length + 1) (Nat.succ_pos _) (per_val a₀) a₀ rfl ops
  have h := cost_assign (balAlg_bounds a₀.length) hi x v
  refine h.trans ?_
  obtain ⟨h1, -, h5, -⟩ := sizes a₀.length
  generalize Nat.log 2 (a₀.length + 2) + 1 = L at *
  generalize balLen a₀.length = b at *
  have h3 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ h1
  have h6 := Nat.mul_le_mul_right (L ^ 2) h5
  have h7 : a₀.length + 1 ≤ (a₀.length + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ h3
  simp only [Nat.mul_assoc]
  split_ifs <;> omega

/-- **Memory `Õ(N)`**, after any assignments. -/
theorem balAlgLean_memory (ops : List (ℕ × Option ℤ)) :
    Renew.memory balAlg balPeriod a₀ ops ≤
      345530 * (a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1) ^ 2 := by
  have h := renew_memory (P := balAlg) (balAlg_bounds a₀.length) (R := a₀.length / balLen a₀.length + 1)
    (Nat.succ_pos _) (per_val a₀) (per_cost a₀) a₀ rfl ops
  refine h.trans ?_
  obtain ⟨h1, h2, h3, -, h5⟩ := sizes a₀.length
  have h9 : a₀.length / balLen a₀.length + 1 ≤ a₀.length + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
  generalize Nat.log 2 (a₀.length + 2) + 1 = L at *
  generalize a₀.length / balLen a₀.length + 1 = R at *
  generalize balLen a₀.length = b at *
  have p1 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
  have p2 := Nat.le_mul_of_pos_left (L ^ 2) (Nat.succ_pos a₀.length)
  have p3 : a₀.length + 1 ≤ (a₀.length + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have p4 : R * (170000 * b * L ^ 2 + 2) = 170000 * (R * b * L ^ 2) + 2 * R := by ring
  have p5 : R * b * L ^ 2 ≤ 2 * ((a₀.length + 1) * L ^ 2) :=
    (Nat.mul_le_mul_right _ h5).trans (Nat.mul_assoc _ _ _).le
  rw [p4]
  simp only [Nat.mul_assoc] at p5 ⊢
  simp only [Nat.succ_eq_add_one] at p2
  omega

/-- **Time**, amortised: the assignments `ops` together. -/
theorem balAlgLean_total (ops : List (ℕ × Option ℤ)) :
    Renew.total balAlg balPeriod a₀ ops ≤
      ops.length * (175520 * balLen a₀.length * (Nat.log 2 (a₀.length + 2) + 1) ^ 2) := by
  have h := renew_amortised (P := balAlg) (balAlg_bounds a₀.length) (R := a₀.length / balLen a₀.length + 1)
    (Nat.succ_pos _) (per_val a₀) a₀ rfl ops
  refine h.trans ?_
  obtain ⟨h1, h2, -, h4, -⟩ := sizes a₀.length
  generalize Nat.log 2 (a₀.length + 2) + 1 = L at *
  generalize a₀.length / balLen a₀.length + 1 = R at *
  generalize balLen a₀.length = b at *
  generalize a₀.length = n at *
  have p1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ h1
  have p3 : n + 1 ≤ (n + 1) * L ^ 2 := Nat.le_mul_of_pos_right _ p1
  have h7 : 5510 * (n + 1) * L ^ 2 + n + 3 ≤ R * (5513 * (b * L ^ 2)) := by
    calc _ ≤ 5513 * ((n + 1) * L ^ 2) := by rw [Nat.mul_assoc]; omega
      _ ≤ 5513 * (R * b * L ^ 2) := by gcongr
      _ = _ := by ring
  have h8 : ops.length / R * R ≤ ops.length := Nat.div_mul_le_self _ _
  have h9 : 1 ≤ b * L ^ 2 := Nat.mul_pos h2 p1
  calc _ ≤ ops.length * (170000 * b * L ^ 2 + 2) + ops.length / R * (R * (5513 * (b * L ^ 2))) := by gcongr
    _ = ops.length * (170000 * b * L ^ 2 + 2) + ops.length / R * R * (5513 * (b * L ^ 2)) := by ring
    _ ≤ ops.length * (170000 * b * L ^ 2 + 2) + ops.length * (5513 * (b * L ^ 2)) := by gcongr
    _ = ops.length * (175513 * (b * L ^ 2) + 2) := by ring
    _ ≤ ops.length * (175520 * (b * L ^ 2)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The same in the usual form. -/
theorem balAlgLean_total_real (ops : List (ℕ × Option ℤ)) : (Renew.total balAlg balPeriod a₀ ops : ℝ) ≤
    ops.length * (175520 * (√a₀.length + 1) * (Nat.log 2 (a₀.length + 2) + 1 : ℝ) ^ (5 / 2 : ℝ)) := by
  have h : (Renew.total balAlg balPeriod a₀ ops : ℝ) ≤ _ := Nat.cast_le.2 (balAlgLean_total a₀ ops)
  refine h.trans ?_
  have h1 := balLen_pow a₀.length
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith

theorem balAlgLean_ask_cost (ops : List (ℕ × Option ℤ)) (r : ℕ) : (balAlgLean.ask (balAlgLean.run a₀ ops) r).cost ≤
    152 * balLen a₀.length * (Nat.log 2 (a₀.length + 2) + 1) := by
  obtain ⟨⟨a', ops', h1, h2, -⟩, -⟩ := run_inv (P := balAlg) (per := balPeriod) (Nat.succ_pos _) rfl a₀ rfl ops
  have := (balAlg_bounds a₀.length).ask_le a' h1 ops' r
  rw [h2] at this
  exact this

end

end RangeLIS
