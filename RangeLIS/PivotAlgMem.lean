import RangeLIS.PivotAlg

/-!
# The structure of R2 with stored pivots: its memory

The cost model (`RangeLIS/CostModel.lean`) counts steps and has no memory cells. This file counts the steps that were
spent on what is stored now, along the actual run. The step from there to memory is by reading; it is the next paragraph.

**By reading: one step creates at most a constant number of memory cells** (a list cell, a tree node, an array cell, a
record). So all cells that a computation makes are at most a constant times its steps, including those that are garbage
at its end. Two facts of `PivotAlgDefs.lean` are used:
* `buildPiv` reads only the array and makes both instances anew. A pivot that is built again shares nothing with its old
  version, which nothing refers to after the assignment: all its cells are freed at once. So the cells of a pivot come
  from its last `buildPiv` and the `movePiv` since then;
* an assignment makes the tree of one block of the capped structure anew, with the call of `mkTree` that `bcBuild` makes
  for this block and the current array, and frees the old one. So the capped structure has the cells that `bcBuild` makes
  from the current array.
Nothing else has to be freed, except the old list of pivots at an assignment and what a query makes.

**What is defined and proved.**
* `ledger`: beside the run of the structure, one number for each pivot: the steps of its last `buildPiv` and of all
  `movePiv` since. It starts again at every rebuild. `ledgerRun_fst`: the structure beside it is `r2State`.
* `cap_eq`: after any operations the capped structure equals `bcBuild` of the current array.
* `r2Memory`: the steps of this `bcBuild`, plus the ledger, plus `n + 1` for the current array and `1` for each pivot.
* `r2Memory_le`: for every sample and after any operations, at most `memoryBound`: preprocessing, and `R` assignments to
  each pivot, because a pivot is built again after at most `R` assignments (`baseR_clock`).

This is the memory between two operations. During an operation the cells it makes are added; an operation is never longer
than `assignBound + s · rebuildBound` or `queryBound` steps (`r2_time`). Not measured: the size of the numbers in a cell.
-/

namespace RangeLIS.PivotAlg

open Steps Adaptive

/-! ### The ledger -/

/-- The number of a pivot `p` after the assignment `A[x] := y`: `A` is the array after it, `c` the clock after it, `k` the
number before it. The steps of `stepPiv`, added to `k` only if the pivot is not built again. -/
def bookPiv (P : PrefixAlg) (A : Array (Option ℤ)) (R c x : ℕ) (y : Option ℤ) (p : Piv P) (k : ℕ) : ℕ :=
  (if p.z = x ∨ p.z % R = c then 0 else k) + (stepPiv P A R c x y p).cost

/-- One assignment, on the structure and on the numbers of its pivots. -/
def ledgerStep (P : PrefixAlg) (S : R2State P × List ℕ) (po : ℕ × Option ℤ) : R2State P × List ℕ :=
  ((r2Assign P S.1 po.1 po.2).val,
    List.zipWith (bookPiv P (writeA S.1.piv.arr po.1 po.2).val S.1.piv.R (nextClock S.1.piv.R S.1.piv.clock) po.1 po.2)
      S.1.piv.pivs S.2)

/-- The structure after the assignments `ops`, and the numbers of its pivots. -/
def ledgerRun (P : PrefixAlg) (B R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : R2State P × List ℕ :=
  ops.foldl (ledgerStep P) ((r2Build P B R zs a₀).val, zs.map fun z => (buildPiv P a₀.toArray z).cost)

/-- For each pivot of the sample `S`, after the operations `h`: the steps of its last `buildPiv` and of the `movePiv`
since. -/
def ledger (P : PrefixAlg) (B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : List ℕ :=
  (ledgerRun P B R (S.sort (· ≤ ·)) a₀ (ups h)).2

/-- **The memory of the structure** after the operations `h`, up to a constant factor (see above): the capped structure,
the current array, and for each pivot its two instances and one more. -/
def r2Memory (P : PrefixAlg) (B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : ℕ :=
  (bcBuild B (cur a₀ h)).cost + ((cur a₀ h).length + 1) + ((ledger P B R a₀ S h).map (· + 1)).sum

/-- The bound: the capped structure, and for each pivot one `buildPiv` and `R` assignments. -/
def memoryBound (n B R s cb ca : ℕ) : ℕ :=
  280 * (n + 1) * (Nat.log 2 B + 1) ^ 3 + 4 * (s + 1) * (cb + n + 1 + R * (ca + 1))

/-! ### The ledger belongs to the structure -/

theorem ledgerRun_append (P : PrefixAlg) (B R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ))
    (po : ℕ × Option ℤ) :
    ledgerRun P B R zs a₀ (ops ++ [po]) = ledgerStep P (ledgerRun P B R zs a₀ ops) po := by
  simp [ledgerRun, List.foldl_append]

theorem ledgerRun_fst' (P : PrefixAlg) (B R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    (ledgerRun P B R zs a₀ ops).1 = r2Run P B R zs a₀ ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops po ih =>
    rw [ledgerRun_append, ledgerStep, ih]
    simp [r2Run, List.foldl_append]

/-- **Without the numbers, the run is the run of the structure.** -/
theorem ledgerRun_fst (P : PrefixAlg) (B R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    (ledgerRun P B R (S.sort (· ≤ ·)) a₀ (ups h)).1 = r2State P B R a₀ S h :=
  ledgerRun_fst' P B R _ a₀ _

/-- The invariant of the capped structure determines it. -/
theorem bcInv_unique {B : ℕ} {A : Arr} {S S' : BlockCap} (h : BCInv B A S) (h' : BCInv B A S') : S = S' := by
  obtain ⟨arr, b, bl⟩ := S
  obtain ⟨arr', b', bl'⟩ := S'
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  dsimp only at h1 h2 h3 h4 h1' h2' h3' h4'
  subst h1 h2 h1' h2'
  congr 1
  refine Array.ext (h3.trans h3'.symm) fun k hk hk' => ?_
  have h := (h4 k hk).trans (h4' k hk').symm
  rwa [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk', Option.some.injEq] at h

/-- **The capped structure is what `bcBuild` makes from the current array.** -/
theorem cap_eq (P : PrefixAlg) {B : ℕ} (hB : 1 ≤ B) {R : ℕ} (hR : 1 ≤ R) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    (r2State P B R a₀ S h).cap = (bcBuild B (cur a₀ h)).val := by
  have h1 := blockCap_inv hB a₀ (ups h)
  have h2 := bcBuild_inv B (cur a₀ h)
  rw [r2State, r2Run_eq P B hR]
  change blockCap B a₀ (ups h) = _
  exact bcInv_unique h1 h2

/-! ### The bound -/

variable {P : PrefixAlg} {n cb ca cq : ℕ}

/-- Each number is at most one `buildPiv`, and one `movePiv` for each assignment since. -/
theorem ledgerRun_snd {a₀ : Arr} (hb : P.Bounds a₀.length cb ca cq) (B : ℕ) {R : ℕ} (hR : 1 ≤ R) (zs : List ℕ)
    (ops : List (ℕ × Option ℤ)) :
    ∃ f : ℕ → ℕ, (ledgerRun P B R zs a₀ ops).2 = zs.map f ∧
      ∀ z, f z ≤ 2 * cb + 2 * a₀.length + 3 + (2 * ca + 1) * (baseR R a₀ ops z).2.2.length := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨_, rfl, fun z => cost_buildPiv hb _ (by simp) z⟩
  | append_singleton ops po ih =>
    obtain ⟨x, y⟩ := po
    obtain ⟨f, h1, h2⟩ := ih
    set A := (opsApply a₀ ops).toArray.setIfInBounds x y with hA
    set c := (ops.length + 1) % R with hc
    refine ⟨fun z => bookPiv P A R c x y (pivOf P R a₀ ops z) (f z), ?_, fun z => ?_⟩
    · rw [ledgerRun_append, ledgerStep, h1, ledgerRun_fst', r2Run_eq P B hR]
      simp only [pivotsOf, val_writeA, nextClock_mod hR, List.zipWith_map, List.zipWith_self]
      rfl
    · have h3 := cost_stepPiv hb R ops A (by simp [hA, length_opsApply]) c x y z
      have h4 := h2 z
      have hz : (pivOf P R a₀ ops z).z = z := rfl
      have h5 := (baseR_clock hR a₀ ops z).1
      simp only [bookPiv, hz]
      rw [baseR_append, baseStep, h5, nextClock_mod hR]
      by_cases h : z = x ∨ z % R = c
      · rw [ite_eq_left h] at h3 ⊢
        exact (Nat.zero_add _).le.trans (h3.trans (Nat.le_add_right _ _))
      · rw [ite_eq_right h] at h3 ⊢
        rw [ite_eq_right h]
        simp only [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
        omega

/-- **The memory, for every sample and after any operations.** -/
theorem r2Memory_le (P : PrefixAlg) (a₀ : Arr) (hn : a₀.length = n) (hb : P.Bounds n cb ca cq) {B R : ℕ}
    (hB : 1 ≤ B) (hR : 1 ≤ R) (S : Finset ℕ) (h : List AOp) :
    r2Memory P B R a₀ S h ≤ memoryBound n B R S.card cb ca := by
  subst hn
  obtain ⟨f, h1, h2⟩ := ledgerRun_snd hb B hR (S.sort (· ≤ ·)) (ups h)
  have h3 : ∀ z, f z + 1 ≤ 2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R := fun z => by
    have h4 := (baseR_clock hR a₀ (ups h) z).2
    have h5 := Nat.mul_le_mul_left (2 * ca + 1) (show (baseR R a₀ (ups h) z).2.2.length ≤ R by omega)
    have := h2 z
    omega
  have h4 : ((ledger P B R a₀ S h).map (· + 1)).sum ≤
      S.card * (2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R) := by
    rw [ledger, h1, List.map_map]
    have := List.sum_le_length_nsmul ((S.sort (· ≤ ·)).map ((· + 1) ∘ f)) _ fun m hm => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hm
      exact h3 z
    simpa using this
  have h5 := blockCap_build_cost hB (cur a₀ h)
  have h6 : (cur a₀ h).length = a₀.length := length_opsApply _ _
  rw [h6] at h5
  have h7 : a₀.length + 1 + S.card * (2 * cb + 2 * a₀.length + 4 + (2 * ca + 1) * R) ≤
      4 * (S.card + 1) * (cb + a₀.length + 1 + R * (ca + 1)) := by
    generalize a₀.length = n
    generalize S.card = s
    have e : 4 * (s + 1) * (cb + n + 1 + R * (ca + 1)) = n + 1 + s * (2 * cb + 2 * n + 4 + (2 * ca + 1) * R) +
        (4 * cb + 3 * n + 3 + 4 * (R * (ca + 1)) + 2 * (s * cb) + 2 * (s * n) + 2 * (s * (R * ca)) + 3 * (s * R)) := by
      ring
    omega
  rw [r2Memory, memoryBound, h6]
  omega

end RangeLIS.PivotAlg
