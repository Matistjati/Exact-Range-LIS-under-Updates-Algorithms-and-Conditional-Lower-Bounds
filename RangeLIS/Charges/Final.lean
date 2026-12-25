import RangeLIS.Charges.SimSqrt
import RangeLIS.Headline.TT
import RangeLIS.Headline.R6i
import RangeLIS.Headline.TTi

/-!
# TT, R6, TTi, R6i with every charge step by step

The algorithms of the final theorems with `tcBuildS`, `tcAssignS` (`SimTree.lean`) and `initSS`, `assignSS` (`SimSqrt.lean`) in place of `tcBuild`,
`tcAssign` and the operations of `sqrtAlgB b`. In them no count is written by hand but those of the passes of `CostModel.lean`, and these are
derived in `Passes.lean`.

* `TT_stepwise`, `TTi_stepwise`: the theorems for these algorithms, with `7 ·` the constants for building, assignments and memory. Queries are unchanged.
* `R6_stepwise`: every row of `TreeRates` (`TreeRatesS`, the same structure for the stepwise operations), with `7 · 6000000` for `6000000`. The algorithm
  of a query is unchanged.
* `R6i_stepwise`: for a list, operation by operation: in every state the same result in at most seven times the steps.
-/

namespace RangeLIS.Charges

open Steps TreeAlg PivotAlg TreePivot Gap SqrtIndel Adaptive Headline

/-! ### The capped structure over a run -/

/-- `book` with the stepwise assignment. -/
def bookS (τ : ℕ) (Sm : TreeCap × ℕ × ℕ) (o : ℕ × Option ℤ) : TreeCap × ℕ × ℕ :=
  let r := tcAssignS τ Sm.1 o.1 o.2
  (r.val, Sm.2.1 + r.cost, if r.val.clock = 0 then r.cost else Sm.2.2 + r.cost)

def bookedS (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : TreeCap × ℕ × ℕ :=
  ops.foldl (bookS τ) ((tcBuildS τ a₀).val, 0, (tcBuildS τ a₀).cost)

/-- The state after the assignments `ops`. -/
def treeCapS (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : TreeCap :=
  ops.foldl (fun S po => (tcAssignS τ S po.1 po.2).val) (tcBuildS τ a₀).val

/-- The steps of all assignments. -/
def tcTotalS (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (bookedS τ a₀ ops).2.1

/-- The steps spent on what is stored. -/
def tcMemoryS (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : ℕ := (bookedS τ a₀ ops).2.2

theorem treeCapS_eq (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : treeCapS τ a₀ ops = treeCap τ a₀ ops := by
  unfold treeCapS treeCap
  rw [(tcBuild_sim τ a₀).1]
  congr 1
  funext S po
  exact (tcAssign_sim τ S po.1 po.2).1

theorem bookedS_le (τ : ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : (bookedS τ a₀ ops).1 = (booked τ a₀ ops).1 ∧
    (bookedS τ a₀ ops).2.1 ≤ 7 * (booked τ a₀ ops).2.1 ∧ (bookedS τ a₀ ops).2.2 ≤ 7 * (booked τ a₀ ops).2.2 := by
  induction ops using List.reverseRecOn with
  | nil => exact ⟨(tcBuild_sim τ a₀).1, le_rfl, (tcBuild_sim τ a₀).2⟩
  | append_singleton ops o ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : bookedS τ a₀ (ops ++ [o]) = bookS τ (bookedS τ a₀ ops) o := by simp [bookedS, List.foldl_append]
    have e' : booked τ a₀ (ops ++ [o]) = book τ (booked τ a₀ ops) o := by simp [booked, List.foldl_append]
    have s := tcAssign_sim τ (booked τ a₀ ops).1 o.1 o.2
    rw [e, e', bookS, book, h1]
    refine ⟨s.1, ?_, ?_⟩
    · have := s.2; dsimp only; omega
    · have := s.2
      dsimp only
      rw [s.1]
      split_ifs
      · exact this
      · omega

/-- **TT with every charge step by step.** -/
theorem TT_stepwise (τ : ℕ) (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (ops : List (ℕ × Option ℤ)) :
    (∀ l r, (tcQuery (treeCapS τ a₀ ops) l r).val = min (rangeLis (opsApply a₀ ops) l r) τ ∧
      (tcQuery (treeCapS τ a₀ ops) l r).cost ≤ 101 * (Nat.log 2 (n + 2) + 1) ^ 2) ∧
    (tcBuildS τ a₀).cost ≤ 2100000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 4 ∧
    tcTotalS τ a₀ ops ≤ ops.length * (2100000 * (τ + 1) * (Nat.log 2 (n + 2) + 1) ^ 5) ∧
    (∀ x v, (tcAssignS τ (treeCapS τ a₀ ops) x v).cost ≤ 2100000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 4) ∧
    tcMemoryS τ a₀ ops ≤ 2100000 * (n + 1) * (Nat.log 2 (n + 2) + 1) ^ 5 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Headline.TT τ a₀ hn ops
  rw [treeCapS_eq]
  refine ⟨h1, ((tcBuild_sim τ a₀).2.trans (Nat.mul_le_mul_left 7 h2)).trans (le_of_eq (by ring)),
    ((bookedS_le τ a₀ ops).2.1.trans (Nat.mul_le_mul_left 7 h3)).trans (le_of_eq (by ring)), fun x v => ?_,
    ((bookedS_le τ a₀ ops).2.2.trans (Nat.mul_le_mul_left 7 h5)).trans (le_of_eq (by ring))⟩
  exact ((tcAssign_sim τ _ x v).2.trans (Nat.mul_le_mul_left 7 (h4 x v))).trans (le_of_eq (by ring))

/-! ### The pivots

`Piv P` depends on the whole structure `P`; so the operations are changed and `P` stays: `bld`, `asg` stand for `P.build`, `P.assign`. -/

section Piv

variable {P : PrefixAlg} (bld : Arr → Steps P.St) (asg : P.St → ℕ → Option ℤ → Steps P.St)

def buildPivS (A : Array (Option ℤ)) (z : ℕ) : Steps (Piv P) := do
  tick
  let o := A.getD z none
  let v := o.getD 0
  let cl ← cellsL A z v A.size
  let L ← bld cl
  let cr ← cellsR A z v 0 A.size
  let R ← bld cr
  return ⟨z, o, L, R⟩

def movePivS (n x : ℕ) (y : Option ℤ) (p : Piv P) : Steps (Piv P) := do
  tick
  let v := p.val.getD 0
  let R ← asg p.right x (if p.z < x then above v y else none)
  if x < n then
    let L ← asg p.left (n - 1 - x) (if x < p.z then belowNeg v y else none)
    return ⟨p.z, p.val, L, R⟩
  else return ⟨p.z, p.val, p.left, R⟩

def pvBuildS (R : ℕ) (zs : List ℕ) (a : Arr) : Steps (Pivots P) := do
  tick
  let A ← toArrayL a
  let ps ← traverseL (buildPivS bld A) zs
  return ⟨A, R, 0, ps⟩

def stepPivS (A : Array (Option ℤ)) (R c x : ℕ) (y : Option ℤ) (p : Piv P) : Steps (Piv P) :=
  if p.z = x ∨ p.z % R = c then buildPivS bld A p.z else movePivS asg A.size x y p

def pvAssignS (S : Pivots P) (x : ℕ) (y : Option ℤ) : Steps (Pivots P) := do
  tick
  let A ← writeA S.arr x y
  let c := nextClock S.R S.clock
  let ps ← traverseL (stepPivS bld asg A S.R c x y) S.pivs
  return ⟨A, S.R, c, ps⟩

variable {bld asg} (hb : ∀ a, Sim 7 (bld a) (P.build a)) (ha : ∀ s x y, Sim 7 (asg s x y) (P.assign s x y))

theorem traverseL_sim {α β : Type} {f' f : α → Steps β} (h : ∀ x, Sim 7 (f' x) (f x)) (l : List α) :
    Sim 7 (traverseL f' l) (traverseL f l) := by
  induction l with
  | nil => exact Sim.r7 _
  | cons x l ih => exact Sim.bind (Sim.r7 _) (Sim.bind (h x) (Sim.bind ih (Sim.r7 _)))

include hb in
theorem buildPiv_sim (A : Array (Option ℤ)) (z : ℕ) : Sim 7 (buildPivS bld A z) (buildPiv P A z) := by
  unfold buildPivS buildPiv; sim <;> exact hb _

include ha in
theorem movePiv_sim (n x : ℕ) (y : Option ℤ) (p : Piv P) : Sim 7 (movePivS asg n x y p) (movePiv P n x y p) := by
  unfold movePivS movePiv; sim <;> exact ha _ _ _

include hb in
theorem pvBuild_sim (R : ℕ) (zs : List ℕ) (a : Arr) : Sim 7 (pvBuildS bld R zs a) (pvBuild P R zs a) := by
  unfold pvBuildS pvBuild; sim; exact traverseL_sim (buildPiv_sim hb _) _

include hb ha in
theorem pvAssign_sim (S : Pivots P) (x : ℕ) (y : Option ℤ) : Sim 7 (pvAssignS bld asg S x y) (pvAssign P S x y) := by
  unfold pvAssignS pvAssign
  sim
  refine traverseL_sim (fun p => ?_) _
  unfold stepPivS stepPiv
  sim
  · exact buildPiv_sim hb _ _
  · exact movePiv_sim ha _ _ _ _

end Piv

/-! ### The structure of R4 and R6 -/

/-- Preprocessing: tree and pivots over `sqrtAlgB b`. -/
def tpBuildS (b τ R : ℕ) (zs : List ℕ) (a : Arr) : Steps (TPState (SqrtAlg.sqrtAlgB b)) := do
  tick
  let c ← tcBuildS τ a
  let p ← pvBuildS (P := SqrtAlg.sqrtAlgB b) (initSS b) R zs a
  return ⟨c, p⟩

/-- `A[x] := v`. -/
def tpAssignS (b τ : ℕ) (S : TPState (SqrtAlg.sqrtAlgB b)) (x : ℕ) (v : Option ℤ) : Steps (TPState (SqrtAlg.sqrtAlgB b)) := do
  tick
  let c ← tcAssignS τ S.cap x v
  let p ← pvAssignS (P := SqrtAlg.sqrtAlgB b) (initSS b) assignSS S.piv x v
  return ⟨c, p⟩

theorem tpBuild_sim (b τ R : ℕ) (zs : List ℕ) (a : Arr) :
    Sim 7 (tpBuildS b τ R zs a) (tpBuild (SqrtAlg.sqrtAlgB b) τ R zs a) := by
  unfold tpBuildS tpBuild
  sim
  · exact tcBuild_sim _ _
  · exact pvBuild_sim (P := SqrtAlg.sqrtAlgB b) (initS_sim b) _ _ _

theorem tpAssign_sim (b τ : ℕ) (S : TPState (SqrtAlg.sqrtAlgB b)) (x : ℕ) (v : Option ℤ) :
    Sim 7 (tpAssignS b τ S x v) (tpAssign (SqrtAlg.sqrtAlgB b) τ S x v) := by
  unfold tpAssignS tpAssign
  sim
  · exact tcAssign_sim _ _ _ _
  · exact pvAssign_sim (P := SqrtAlg.sqrtAlgB b) (initS_sim b) assignS_sim _ _ _

/-- The state after the operations `h`, computed with the stepwise operations. -/
def tpStateS (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : TPState (SqrtAlg.sqrtAlgB b) :=
  (ups h).foldl (fun S po => (tpAssignS b τ S po.1 po.2).val) (tpBuildS b τ R (S.sort (· ≤ ·)) a₀).val

theorem tpStateS_eq (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    tpStateS b τ R a₀ S h = tpState (SqrtAlg.sqrtAlgB b) τ R a₀ S h := by
  unfold tpStateS tpState tpRun
  rw [(tpBuild_sim b τ R _ a₀).1]
  congr 1
  funext S po
  exact (tpAssign_sim b τ S po.1 po.2).1

/-- `tpAssignSteps` for the stepwise operations. -/
def tpAssignStepsS (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd x v => (tpAssignS b τ (tpStateS b τ R a₀ S h) x v).cost
  | .qry _ _ => 0

/-- `tpAnsS`: the answers of the stepwise structure. -/
def tpAnsS (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : AOp → ℕ
  | .upd _ _ => 0
  | .qry l r => (tpQuery (SqrtAlg.sqrtAlgB b) (tpStateS b τ R a₀ S h) l r).val

/-- `tpAssignTotal` for the stepwise operations. -/
def tpAssignTotalS (b τ R : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (S : Finset ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t,
    tpAssignStepsS b τ R a₀ S (hist adv (tpAnsS b τ R a₀ S) i) (opAt adv (tpAnsS b τ R a₀ S) i)

theorem tpAnsS_eq (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) : tpAnsS b τ R a₀ S = tpAns (SqrtAlg.sqrtAlgB b) τ R a₀ S := by
  funext h o
  cases o with
  | upd x v => rfl
  | qry l r => simp only [tpAnsS, tpAns, tpStateS_eq]

theorem tpAssignTotalS_le (b τ R : ℕ) (a₀ : Arr) (adv : List ℕ → AOp) (S : Finset ℕ) (t : ℕ) :
    tpAssignTotalS b τ R a₀ adv S t ≤ 7 * tpAssignTotal (SqrtAlg.sqrtAlgB b) τ R a₀ adv S t := by
  unfold tpAssignTotalS tpAssignTotal
  rw [Finset.mul_sum, tpAnsS_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  cases opAt adv (tpAns (SqrtAlg.sqrtAlgB b) τ R a₀ S) i with
  | upd x v => simp only [tpAssignStepsS, tpAssignSteps, tpStateS_eq]; exact (tpAssign_sim b τ _ x v).2
  | qry l r => exact Nat.zero_le _

/-! ### The memory of the structure of R4 and R6 -/

/-- `bookPiv` for the stepwise operations. -/
def bookPivS (b : ℕ) (A : Array (Option ℤ)) (R c x : ℕ) (y : Option ℤ) (p : Piv (SqrtAlg.sqrtAlgB b)) (k : ℕ) : ℕ :=
  (if p.z = x ∨ p.z % R = c then 0 else k) + (stepPivS (P := SqrtAlg.sqrtAlgB b) (initSS b) assignSS A R c x y p).cost

def pvLedgerStepS (b : ℕ) (S : Pivots (SqrtAlg.sqrtAlgB b) × List ℕ) (po : ℕ × Option ℤ) : Pivots (SqrtAlg.sqrtAlgB b) × List ℕ :=
  ((pvAssignS (P := SqrtAlg.sqrtAlgB b) (initSS b) assignSS S.1 po.1 po.2).val,
    List.zipWith (bookPivS b (writeA S.1.arr po.1 po.2).val S.1.R (nextClock S.1.R S.1.clock) po.1 po.2) S.1.pivs S.2)

def pvLedgerRunS (b R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) : Pivots (SqrtAlg.sqrtAlgB b) × List ℕ :=
  ops.foldl (pvLedgerStepS b) ((pvBuildS (P := SqrtAlg.sqrtAlgB b) (initSS b) R zs a₀).val,
    zs.map fun z => (buildPivS (P := SqrtAlg.sqrtAlgB b) (initSS b) a₀.toArray z).cost)

/-- `tpMemory` for the stepwise operations. -/
def tpMemoryS (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) : ℕ :=
  tcMemoryS τ a₀ (ups h) + (a₀.length + 1) + ((pvLedgerRunS b R (S.sort (· ≤ ·)) a₀ (ups h)).2.map (· + 1)).sum

theorem zipWith_le {α : Type} {f' f : α → ℕ → ℕ} (h : ∀ x k' k, k' ≤ 7 * k → f' x k' ≤ 7 * f x k) (l : List α) {ks' ks : List ℕ}
    (hk : List.Forall₂ (fun k' k => k' ≤ 7 * k) ks' ks) :
    List.Forall₂ (fun k' k => k' ≤ 7 * k) (List.zipWith f' l ks') (List.zipWith f l ks) := by
  induction hk generalizing l with
  | nil => simp
  | cons h1 _ ih =>
    cases l with
    | nil => simp
    | cons x l => exact List.Forall₂.cons (h _ _ _ h1) (ih l)

theorem pvLedgerRunS_le (b R : ℕ) (zs : List ℕ) (a₀ : Arr) (ops : List (ℕ × Option ℤ)) :
    (pvLedgerRunS b R zs a₀ ops).1 = (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1 ∧
    List.Forall₂ (fun k' k => k' ≤ 7 * k) (pvLedgerRunS b R zs a₀ ops).2 (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).2 := by
  have hB := initS_sim b
  induction ops using List.reverseRecOn with
  | nil =>
    refine ⟨(pvBuild_sim (P := SqrtAlg.sqrtAlgB b) hB _ _ _).1, ?_⟩
    simp only [pvLedgerRunS, pvLedgerRun, List.foldl_nil]
    induction zs with
    | nil => exact List.Forall₂.nil
    | cons z zs ih => exact List.Forall₂.cons (buildPiv_sim (P := SqrtAlg.sqrtAlgB b) hB _ _).2 ih
  | append_singleton ops o ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : pvLedgerRunS b R zs a₀ (ops ++ [o]) = pvLedgerStepS b (pvLedgerRunS b R zs a₀ ops) o := by
      simp [pvLedgerRunS, List.foldl_append]
    have e' : pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ (ops ++ [o]) =
        pvLedgerStep (SqrtAlg.sqrtAlgB b) (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops) o := by
      simp [pvLedgerRun, List.foldl_append]
    rw [e, e', pvLedgerStepS, pvLedgerStep, h1]
    refine ⟨(pvAssign_sim (P := SqrtAlg.sqrtAlgB b) hB assignS_sim _ _ _).1, zipWith_le (fun p k' k hk => ?_) _ h2⟩
    unfold bookPivS bookPiv
    have s : Sim 7 (stepPivS (P := SqrtAlg.sqrtAlgB b) (initSS b) assignSS
        (writeA (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.arr o.1 o.2).val (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.R
        (nextClock (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.R (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.clock) o.1 o.2 p)
        (stepPiv (SqrtAlg.sqrtAlgB b) (writeA (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.arr o.1 o.2).val
        (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.R
        (nextClock (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.R (pvLedgerRun (SqrtAlg.sqrtAlgB b) R zs a₀ ops).1.clock)
        o.1 o.2 p) := by
      unfold stepPivS stepPiv
      sim
      · exact buildPiv_sim (P := SqrtAlg.sqrtAlgB b) hB _ _
      · exact movePiv_sim (P := SqrtAlg.sqrtAlgB b) assignS_sim _ _ _ _
    have := s.2
    split_ifs <;> omega

theorem sum_le_of_forall₂ {ks' ks : List ℕ} (h : List.Forall₂ (fun k' k => k' ≤ 7 * k) ks' ks) :
    (ks'.map (· + 1)).sum ≤ 7 * (ks.map (· + 1)).sum := by
  induction h with
  | nil => simp
  | cons h1 _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem tpMemoryS_le (b τ R : ℕ) (a₀ : Arr) (S : Finset ℕ) (h : List AOp) :
    tpMemoryS b τ R a₀ S h ≤ 7 * tpMemory (SqrtAlg.sqrtAlgB b) τ R a₀ S h := by
  have h1 := (bookedS_le τ a₀ (ups h)).2.2
  have h2 := sum_le_of_forall₂ (pvLedgerRunS_le b R (S.sort (· ≤ ·)) a₀ (ups h)).2
  unfold tpMemoryS tpMemory tcMemoryS tcMemory
  omega

/-! ### R6 -/

theorem average_le (space : Finset (Finset ℕ)) {f' f : Finset ℕ → ℕ} (h : ∀ S, f' S ≤ 7 * f S) :
    average space f' ≤ 7 * average space f := by
  unfold average
  rw [← mul_div_assoc]
  gcongr
  rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, ← Nat.cast_mul, Finset.mul_sum]
  exact_mod_cast Finset.sum_le_sum fun S _ => h S

/-- `TreeRates` for the stepwise operations over `sqrtAlgB b`: the same rows. -/
structure TreeRatesS (b K kB kQ kA kU kM : ℕ) (a₀ : Arr) (T : ℕ) (δ : ℝ) (τ R : ℕ) (U Q W : ℝ) : Prop where
  correct : MonteCarlo a₀ T δ (pivotSpace a₀.length τ T δ) (tpAnsS b τ R a₀)
  build : ∀ S ∈ pivotSpace a₀.length τ T δ, ((tpBuildS b τ R (S.sort (· ≤ ·)) a₀).cost : ℝ) ≤
    K * W * lg a₀.length ^ kB * lgK a₀.length T δ
  query : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (l r : ℕ),
    ((tpQuery (SqrtAlg.sqrtAlgB b) (tpStateS b τ R a₀ S h) l r).cost : ℝ) ≤ K * Q * lg a₀.length ^ kQ * lgK a₀.length T δ
  assign : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ (h : List AOp) (x : ℕ) (v : Option ℤ),
    ((tpAssignS b τ (tpStateS b τ R a₀ S h) x v).cost : ℝ) ≤ K * W * lg a₀.length ^ kA * lgK a₀.length T δ
  assign_total : ∀ adv : List ℕ → AOp, (∀ seen, Valid5 a₀ (adv seen)) → ∀ t ≤ T,
    average (pivotSpace a₀.length τ T δ) (fun S => tpAssignTotalS b τ R a₀ adv S t) ≤
      K * (numAssign a₀ adv t * U + t * (δ * Q)) * lg a₀.length ^ kU * lgK a₀.length T δ
  space : ∀ S ∈ pivotSpace a₀.length τ T δ, ∀ h : List AOp,
    (tpMemoryS b τ R a₀ S h : ℝ) ≤ K * W * lg a₀.length ^ kM * lgK a₀.length T δ

theorem cast7 {m' m : ℕ} (h : m' ≤ 7 * m) {x : ℝ} (hx : (m : ℝ) ≤ x) : (m' : ℝ) ≤ 7 * x := by
  have : (m' : ℝ) ≤ 7 * (m : ℝ) := by exact_mod_cast h
  linarith

theorem TreeRates.stepwise {b K kB kQ kA kU kM : ℕ} {a₀ : Arr} {T : ℕ} {δ : ℝ} {τ R : ℕ} {U Q W : ℝ}
    (h : TreeRates (SqrtAlg.sqrtAlgB b) K kB kQ kA kU kM a₀ T δ τ R U Q W) :
    TreeRatesS b (7 * K) kB kQ kA kU kM a₀ T δ τ R U Q W where
  correct := by
    have e : tpAnsS b τ R a₀ = tpAns (SqrtAlg.sqrtAlgB b) τ R a₀ := funext fun S => tpAnsS_eq b τ R a₀ S
    rw [e]; exact h.correct
  build S hS := (cast7 (tpBuild_sim b τ R _ a₀).2 (h.build S hS)).trans (le_of_eq (by push_cast; ring))
  query S hS H l r := by
    rw [tpStateS_eq]
    exact (cast7 (Nat.le_mul_of_pos_left _ (by norm_num)) (h.query S hS H l r)).trans (le_of_eq (by push_cast; ring))
  assign S hS H x v := by
    rw [tpStateS_eq]
    exact (cast7 (tpAssign_sim b τ _ x v).2 (h.assign S hS H x v)).trans (le_of_eq (by push_cast; ring))
  assign_total adv hadv t ht := by
    refine (average_le _ fun S => tpAssignTotalS_le b τ R a₀ adv S t).trans
      ((mul_le_mul_of_nonneg_left (h.assign_total adv hadv t ht) (by norm_num)).trans (le_of_eq (by push_cast; ring)))
  space S hS H := (cast7 (tpMemoryS_le b τ R a₀ S H) (h.space S hS H)).trans (le_of_eq (by push_cast; ring))

/-- **R6 with every charge step by step.** -/
theorem R6_stepwise (a₀ : Arr) {n : ℕ} (hn : a₀.length = n) (h0 : 1 ≤ n) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {a : ℝ} (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) :
    TreeRatesS ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊ (7 * 6000000) 4 2 4 5 5 a₀ T δ ⌊(n : ℝ) ^ a⌋₊ ⌈(n : ℝ) ^ (2 - 2 * a)⌉₊
      ((n : ℝ) ^ a) ((n : ℝ) ^ (3 - 3 * a)) ((n : ℝ) ^ (2 - a)) :=
  TreeRates.stepwise (Headline.R6 a₀ hn h0 hT hδ hδ1 ha ha1)

/-! ### Insertions and deletions -/

def ttiStartS (τ n : ℕ) (xs : List ℤ) : Steps TTI := do
  tick
  let G ← gapStart n xs
  let a ← cellsLay G.s G.lay []
  let C ← tcBuildS τ a
  return ⟨G, C⟩

def tcMovesS (τ : ℕ) : TreeCap → Moves → Steps TreeCap
  | C, [] => do tick; return C
  | C, m :: ws => do
    tick
    let C' ← tcAssignS τ C m.1 m.2
    tcMovesS τ C' ws

def ttiStepS (τ : ℕ) (S : TTI) (o : Op) : Steps TTI := do
  tick
  let A ← gapStep S.gap o
  let C ← tcMovesS τ S.cap A.2
  return ⟨A.1, C⟩

theorem ttiStart_sim (τ n : ℕ) (xs : List ℤ) : Sim 7 (ttiStartS τ n xs) (ttiStart τ n xs) := by
  unfold ttiStartS ttiStart; sim; exact tcBuild_sim _ _

theorem ttiStep_sim (τ : ℕ) (S : TTI) (o : Op) : Sim 7 (ttiStepS τ S o) (ttiStep τ S o) := by
  have h : ∀ (ws : Moves) (C : TreeCap), Sim 7 (tcMovesS τ C ws) (tcMoves τ C ws) := by
    intro ws
    induction ws with
    | nil => exact fun _ => Sim.r7 _
    | cons m ws ih => exact fun C => Sim.bind (Sim.r7 _) (Sim.bind (tcAssign_sim _ _ _ _) (ih _))
  unfold ttiStepS ttiStep; sim; exact h _ _

def ttiRunS (τ : ℕ) (S : TTI) (ops : List Op) : TTI := ops.foldl (fun S o => (ttiStepS τ S o).val) S

def ttiTotalS (τ : ℕ) : TTI → List Op → ℕ
  | _, [] => 0
  | S, o :: ops => (ttiStepS τ S o).cost + ttiTotalS τ (ttiStepS τ S o).val ops

/-- `ttiMemory` for the stepwise operations. -/
def ttiMemoryS (τ n : ℕ) (xs : List ℤ) (ops : List Op) : ℕ :=
  let G := (gapStart n xs).val
  tcMemoryS τ (cellsLay G.s G.lay []).val (gapMoves G ops) + (gapRun G ops).lay.cells

theorem ttiRunS_eq (τ : ℕ) (S : TTI) (ops : List Op) : ttiRunS τ S ops = ttiRun τ S ops := by
  unfold ttiRunS ttiRun; congr 1; funext S o; exact (ttiStep_sim τ S o).1

theorem ttiTotalS_le (τ : ℕ) (S : TTI) (ops : List Op) : ttiTotalS τ S ops ≤ 7 * ttiTotal τ S ops := by
  induction ops generalizing S with
  | nil => exact Nat.zero_le _
  | cons o ops ih =>
    have h := ttiStep_sim τ S o
    have := ih (ttiStep τ S o).val
    have := h.2
    simp only [ttiTotalS, ttiTotal, h.1]; omega

/-- **TTi with every charge step by step.** -/
theorem TTi_stepwise (τ : ℕ) {n : ℕ} (xs : List ℤ) (hx : xs.length ≤ n) (ops : List Op) :
    (∀ l r, (ttiQuery (ttiRunS τ (ttiStartS τ n xs).val ops) l r).val = min (listLis (applyOps n xs ops) l r) τ ∧
      (ttiQuery (ttiRunS τ (ttiStartS τ n xs).val ops) l r).cost ≤ 1000 * lg n ^ 2) ∧
    (ttiStartS τ n xs).cost ≤ 7 * 10 ^ 9 * (n + 1) * lg n ^ 4 ∧
    ttiTotalS τ (ttiStartS τ n xs).val ops ≤ ops.length * (7 * 10 ^ 9 * (τ + 1) * lg n ^ 7) ∧
    ttiMemoryS τ n xs ops ≤ 7 * 10 ^ 9 * (n + 1) * lg n ^ 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := Headline.TTi τ xs hx ops
  have s := ttiStart_sim τ n xs
  rw [s.1, ttiRunS_eq]
  refine ⟨h1, (s.2.trans (Nat.mul_le_mul_left 7 h2)).trans (le_of_eq (by ring)),
    ((ttiTotalS_le _ _ _).trans (Nat.mul_le_mul_left 7 h3)).trans (le_of_eq (by ring)), ?_⟩
  refine le_trans ?_ ((Nat.mul_le_mul_left 7 h4).trans (le_of_eq (by ring)))
  have := (bookedS_le τ (cellsLay (gapStart n xs).val.s (gapStart n xs).val.lay []).val (gapMoves (gapStart n xs).val ops)).2.2
  unfold ttiMemoryS ttiMemory tcMemoryS tcMemory
  dsimp only
  omega

def tpiBuildS (b τ R n : ℕ) (zs : List ℕ) (xs : List ℤ) : Steps (TPI (SqrtAlg.sqrtAlgB b)) := do
  tick
  let G ← gapStart n xs
  let a ← cellsLay G.s G.lay []
  let S ← tpBuildS b τ R zs a
  return ⟨G, S⟩

def tpMovesS (b τ : ℕ) : TPState (SqrtAlg.sqrtAlgB b) → Moves → Steps (TPState (SqrtAlg.sqrtAlgB b))
  | S, [] => do tick; return S
  | S, m :: ws => do
    tick
    let S' ← tpAssignS b τ S m.1 m.2
    tpMovesS b τ S' ws

def tpiStepS (b τ : ℕ) (S : TPI (SqrtAlg.sqrtAlgB b)) (o : Op) : Steps (TPI (SqrtAlg.sqrtAlgB b)) := do
  tick
  let A ← gapStep S.gap o
  let S' ← tpMovesS b τ S.st A.2
  return ⟨A.1, S'⟩

/-- **R6i, operation by operation**: in every state the same result, in at most seven times the steps. Queries (`tpiQuery`) are unchanged. -/
theorem R6i_stepwise (b τ : ℕ) :
    (∀ R n zs xs, Sim 7 (tpiBuildS b τ R n zs xs) (tpiBuild (SqrtAlg.sqrtAlgB b) τ R n zs xs)) ∧
    ∀ S o, Sim 7 (tpiStepS b τ S o) (tpiStep (SqrtAlg.sqrtAlgB b) τ S o) := by
  have h : ∀ (ws : Moves) (S : TPState (SqrtAlg.sqrtAlgB b)), Sim 7 (tpMovesS b τ S ws) (tpMoves (SqrtAlg.sqrtAlgB b) τ S ws) := by
    intro ws
    induction ws with
    | nil => exact fun _ => Sim.r7 _
    | cons m ws ih => exact fun C => Sim.bind (Sim.r7 _) (Sim.bind (tpAssign_sim _ _ _ _ _) (ih _))
  constructor
  · intro R n zs xs; unfold tpiBuildS tpiBuild; sim; exact tpBuild_sim _ _ _ _ _
  · intro S o; unfold tpiStepS tpiStep; sim; exact h _ _

end RangeLIS.Charges
