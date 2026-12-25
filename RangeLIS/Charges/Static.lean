import RangeLIS.Charges.Passes
import RangeLIS.StaticCost
import RangeLIS.ProductIndexDefs
import RangeLIS.T12SODefs

/-!
# The routines with a hand-written charge, charged step by step

`TreeAlgDefs.lean` and `SqrtAlgDefs.lean` use eight functions that return `value × steps` with a count written beside a pure
computation: `msort`, `bsearch`, `sKernel`, `sBuild`, `sQuery`, `t12Pi`, `KP.pBuild`, `KP.pQuery` (with their parts `adv`, `rowGo`, `rowPass`,
`colGo`, `colPass`, `ant`, `sPts`, `kern`, `mtBuild`, `mtQuery`). Here each is written again in `Steps`. The only charge is `tick`: every call of every
function pays one, and every pass over a list is a recursive function of `Passes.lean`. Nothing else is used but constant-time
operations. In particular the numbers `2 ^ d` and `⌊log₂ n⌋` are computed by loops, and `ant` halves the width.

For each: the same value (for every input), and at most a constant times the hand-written count:

| | value | steps |
|---|---|---|
| `bsearchS` | `bsearchS_val` | `= count + 1` |
| `msortS` | `msortS_val` | `≤ 3 ·` |
| `antS` | `antS_val` | `≤ 3 ·` |
| `kernS` | `kernS_val` | `≤ 7 ·` (if `fuel ≥ |E|`, as in `sKernel`) |
| `mtBuildS` | `mtBuildS_val` | `≤ 3 ·` |
| `mtQueryS` | `mtQueryS_val` | `≤ 2 ·` |
| `sKernelS`, `sBuildS`, `t12PiS` | `…_val` | `≤ 7 ·` |
| `sQueryS`, `pQueryS` | `…_val` | `≤ 2 ·` |
| `pBuildS` | `pBuildS_val` | `≤ 7 ·` |
-/

set_option linter.unusedSimpArgs false

namespace RangeLIS.Charges

open Steps

/-! ### Binary search -/

def bsearchS (P : ℕ → Bool) (lo hi : ℕ) : Steps ℕ := do
  tick
  if h : lo < hi then
    if P ((lo + hi) / 2) then bsearchS P lo ((lo + hi) / 2)
    else bsearchS P ((lo + hi) / 2 + 1) hi
  else return hi
termination_by hi - lo

theorem bsearchS_eq (P : ℕ → Bool) (lo hi : ℕ) : bsearchS P lo hi = ⟨(bsearch P lo hi).1, (bsearch P lo hi).2 + 1⟩ := by
  rw [bsearchS, bsearch]
  by_cases h : lo < hi
  · by_cases hP : P ((lo + hi) / 2)
    · have := bsearchS_eq P lo ((lo + hi) / 2)
      simp only [h, hP, dite_eq_left, ite_true, this]; exact steps_ext rfl (by simp; omega)
    · have := bsearchS_eq P ((lo + hi) / 2 + 1) hi
      simp only [h, hP, dite_eq_left, this]; exact steps_ext rfl (by simp; omega)
  · simp only [h, dite_eq_right, not_false_eq_true]; exact steps_ext rfl rfl
termination_by hi - lo

@[simp] theorem bsearchS_val (P : ℕ → Bool) (lo hi : ℕ) : (bsearchS P lo hi).val = (bsearch P lo hi).1 := by rw [bsearchS_eq]
@[simp] theorem bsearchS_cost (P : ℕ → Bool) (lo hi : ℕ) : (bsearchS P lo hi).cost = (bsearch P lo hi).2 + 1 := by
  rw [bsearchS_eq]

/-! ### Merge sort -/

def msortS {α : Type} (le : α → α → Bool) : ℕ → List α → Steps (List α)
  | 0, L => do tick; return L
  | fuel + 1, L => do
    tick
    let n ← lenS L
    if n ≤ 1 then return L
    else
      let u ← takeS (n / 2) L
      let v ← dropS (n / 2) L
      let a ← msortS le fuel u
      let b ← msortS le fuel v
      mergeS le a b

@[simp] theorem msortS_val {α : Type} (le : α → α → Bool) (fuel : ℕ) (L : List α) :
    (msortS le fuel L).val = (msort le fuel L).1 := by
  induction fuel generalizing L with
  | zero => rfl
  | succ fuel ih => by_cases h : L.length ≤ 1 <;> simp [msortS, msort, h, ih]

theorem msortS_cost {α : Type} (le : α → α → Bool) (fuel : ℕ) (L : List α) :
    (msortS le fuel L).cost ≤ 3 * (msort le fuel L).2 := by
  induction fuel generalizing L with
  | zero => simp [msortS, msort]
  | succ fuel ih =>
    by_cases h : L.length ≤ 1
    · simp [msortS, msort, h]; omega
    · have h1 := ih (L.take (L.length / 2))
      have h2 := ih (L.drop (L.length / 2))
      have h3 := mergeS_cost le (msort le fuel (L.take (L.length / 2))).1 (msort le fuel (L.drop (L.length / 2))).1
      rw [msort_length, msort_length, List.length_take, List.length_drop] at h3
      have h4 := takeS_cost (L.length / 2) L
      have h5 := dropS_cost (L.length / 2) L
      simp only [cost_takeL, cost_dropL] at h4 h5
      simp only [msortS, msort, h, ite_false, cost_bind, cost_tick, val_bind, lenS_val, lenS_cost, takeS_val, dropS_val, msortS_val,
        cost_ite, val_tick]
      omega

/-! ### The product -/

def advS (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) : TView → ℕ → Steps TView
  | [], _ => do tick; return []
  | e :: ys, need => do
    tick
    if act t e then
      match need with
      | 0 => return e :: ys
      | need + 1 => advS act t ys need
    else advS act t ys need

theorem advS_eq (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
    advS act t ys need = ⟨(adv act t ys need).1, (adv act t ys need).2⟩ := by
  induction ys generalizing need with
  | nil => rfl
  | cons e ys ih =>
    by_cases h : act t e
    · cases need with
      | zero => simp only [advS, adv, h, ite_true]; exact steps_ext rfl rfl
      | succ need => simp only [advS, adv, h, ite_true, ih]; exact steps_ext rfl (by simp; omega)
    · simp only [advS, adv, h, ih]; exact steps_ext rfl (by simp; omega)

@[simp] theorem advS_val (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
    (advS act t ys need).val = (adv act t ys need).1 := by rw [advS_eq]
@[simp] theorem advS_cost (act : ℕ → ℕ × Bool × Option ℕ → Bool) (t : ℕ) (ys : TView) (need : ℕ) :
    (advS act t ys need).cost = (adv act t ys need).2 := by rw [advS_eq]

def rowGoS : TView → TView → Steps View
  | [], _ => do tick; return []
  | (r, hi, c) :: xs, ys => do
    tick
    let moved := (passedLt c ys == hi)
    let a ← advS colAct r ys (if moved then 1 else 0)
    let rest ← rowGoS xs a
    return (r, if moved then headL ys else c) :: rest

theorem rowGoS_eq (xs ys : TView) : rowGoS xs ys = ⟨(rowGo xs ys).1, (rowGo xs ys).2 + 1⟩ := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih => obtain ⟨r, hi, c⟩ := e; simp only [rowGoS, rowGo, ih, advS_eq]; exact steps_ext rfl (by simp; omega)

theorem rowGo_len (xs ys : TView) : (rowGo xs ys).1.length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih => obtain ⟨r, hi, c⟩ := e; simp [rowGo, ih]

def rowPassS (X Y : TView) : Steps View := do
  tick
  let xs ← revS X []
  let a ← advS colAct (match xs with | [] => 0 | e :: _ => e.1 + 1) Y 0
  let g ← rowGoS xs a
  revS g []

theorem rowPassS_eq (X Y : TView) : rowPassS X Y = ⟨(rowPass X Y).1, (rowPass X Y).2 + 4⟩ := by
  have hl : X.length = X.reverse.length := by simp
  cases h : X.reverse with
  | nil => exact steps_ext (by simp [rowPassS, rowPass, rowGoS_eq, h]) (by simp [rowPassS, rowPass, rowGoS_eq, rowGo_len, h, hl]; omega)
  | cons e xs =>
    exact steps_ext (by simp [rowPassS, rowPass, rowGoS_eq, h]) (by simp [rowPassS, rowPass, rowGoS_eq, rowGo_len, h, hl]; omega)

def colGoS : TView → TView → Steps View
  | [], _ => do tick; return []
  | (c, hi, ρ) :: ys, xs => do
    tick
    let moved := (passedGt ρ xs != hi)
    let a ← advS rowAct (c + 1) xs (if moved then 1 else 0)
    let rest ← colGoS ys a
    return (c, if moved then headL xs else ρ) :: rest

theorem colGoS_eq (ys xs : TView) : colGoS ys xs = ⟨(colGo ys xs).1, (colGo ys xs).2 + 1⟩ := by
  induction ys generalizing xs with
  | nil => rfl
  | cons e ys ih => obtain ⟨r, hi, c⟩ := e; simp only [colGoS, colGo, ih, advS_eq]; exact steps_ext rfl (by simp; omega)

def colPassS (X Y : TView) : Steps View := do
  tick
  let xs ← revS X []
  let a ← advS rowAct 0 xs 0
  colGoS Y a

theorem colPassS_eq (X Y : TView) : colPassS X Y = ⟨(colPass X Y).1, (colPass X Y).2 + 3⟩ := by
  refine steps_ext ?_ ?_
  · simp [colPassS, colPass, colGoS_eq]
  · simp [colPassS, colPass, colGoS_eq]; omega

def blankS' (V : View) : Steps View := mapS (fun e => (e.1, none)) V

def firstSomeS (V : View) : Steps (Option ℕ) := do
  let e ← findS (fun e => e.2.isSome) V
  return e.map Prod.fst

def mergeLS {α : Type} (xs ys : List (ℕ × α)) : Steps (List (ℕ × α)) := mergeS (fun a b => decide (a.1 ≤ b.1)) xs ys

def tagS (b : Bool) (V : View) : Steps TView := mapS (fun e => (e.1, b, e.2)) V

def diagS (V : View) : Steps View := mapS (fun e => (e.1, some e.1)) V

@[simp] theorem mergeLS_val {α : Type} (xs ys : List (ℕ × α)) : (mergeLS xs ys).val = mergeL xs ys := by
  simp [mergeLS, mergeL]

theorem mergeLS_cost {α : Type} (xs ys : List (ℕ × α)) : (mergeLS xs ys).cost ≤ xs.length + ys.length + 1 := mergeS_cost _ _ _

/-- `ant d`, with the width `w = 2 ^ d` of the middle range in place of the exponent: it is halved from call to call. -/
def antS : ℕ → ℕ → ℕ → View → View → Steps (View × View)
  | 0, _, _, A, B => do
    tick
    if A.isEmpty || B.isEmpty then
      let a ← blankS' A
      let b ← blankS' B
      return (a, b)
    else
      let fA ← firstSomeS A
      let fB ← firstSomeS B
      let a ← mapS (fun e => (e.1, e.2.bind (fun _ => fB))) A
      let b ← mapS (fun e => (e.1, e.2.bind (fun _ => fA))) B
      return (a, b)
  | d + 1, w, lo, A, B => do
    tick
    if A.isEmpty || B.isEmpty then
      let a ← blankS' A
      let b ← blankS' B
      return (a, b)
    else
      let w' := w / 2
      let h := lo + w'
      let A1 ← filterS (fun e => oLt e.2 h) A
      let B1 ← filterS (fun e => !oGe e.2 h) B
      let A2 ← filterS (fun e => !oLt e.2 h) A
      let B2 ← filterS (fun e => oGe e.2 h) B
      let pl ← antS d w' lo A1 B1
      let ph ← antS d w' h A2 B2
      let x1 ← tagS false pl.1
      let x2 ← tagS true ph.1
      let y1 ← tagS false pl.2
      let y2 ← tagS true ph.2
      let X ← mergeLS x1 x2
      let Y ← mergeLS y1 y2
      let R ← rowPassS X Y
      let K ← colPassS X Y
      return (R, K)

theorem antS_val (d lo : ℕ) (A B : View) : (antS d (2 ^ d) lo A B).val = (ant d lo A B).1 := by
  induction d generalizing lo A B with
  | zero =>
    by_cases h : (A.isEmpty || B.isEmpty) = true <;>
      simp only [antS, ant, h, ite_true, ite_false, blankS', blank, firstSomeS, firstSome, val_bind, val_ite, val_pure, mapS_val, findS_val,
        Bool.false_eq_true]
  | succ d ih =>
    have e : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ]; omega
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · simp only [antS, ant, h, ite_true, blankS', blank, val_bind, val_ite, val_pure, mapS_val]
    · simp only [antS, ant, h, ite_false, e, val_bind, val_ite, val_pure, filterS_val, ih, tagS, tagV, mapS_val, mergeLS_val,
        rowPassS_eq, colPassS_eq, Bool.false_eq_true]

theorem antS_cost (d lo : ℕ) (A B : View) : (antS d (2 ^ d) lo A B).cost ≤ 3 * (ant d lo A B).2 := by
  induction d generalizing lo A B with
  | zero =>
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · simp only [antS, ant, h, ite_true, blankS', cost_bind, cost_ite, cost_pure, cost_tick, mapS_cost]; omega
    · have hA : 1 ≤ A.length := by cases A <;> simp_all
      have h1 := findS_cost (fun e : ℕ × Option ℕ => e.2.isSome) A
      have h2 := findS_cost (fun e : ℕ × Option ℕ => e.2.isSome) B
      simp only [antS, ant, h, ite_false, firstSomeS, cost_bind, cost_ite, cost_pure, cost_tick, mapS_cost, Bool.false_eq_true]
      omega
  | succ d ih =>
    have e : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ]; omega
    by_cases h : (A.isEmpty || B.isEmpty) = true
    · simp only [antS, ant, h, ite_true, blankS', cost_bind, cost_ite, cost_pure, cost_tick, mapS_cost]; omega
    · have hA : 1 ≤ A.length := by cases A <;> simp_all
      have hB : 1 ≤ B.length := by cases B <;> simp_all
      set A1 := A.filter (fun e => oLt e.2 (lo + 2 ^ d)) with hA1
      set B1 := B.filter (fun e => !oGe e.2 (lo + 2 ^ d)) with hB1
      set A2 := A.filter (fun e => !oLt e.2 (lo + 2 ^ d)) with hA2
      set B2 := B.filter (fun e => oGe e.2 (lo + 2 ^ d)) with hB2
      have sA : A1.length + A2.length = A.length := (List.length_eq_length_filter_add _).symm
      have sB : B1.length + B2.length = B.length := by
        rw [add_comm]; exact (List.length_eq_length_filter_add (fun e : ℕ × Option ℕ => oGe e.2 (lo + 2 ^ d))).symm
      have i1 := ih lo A1 B1
      have i2 := ih (lo + 2 ^ d) A2 B2
      obtain ⟨l1, l2⟩ := ant_length d lo A1 B1
      obtain ⟨l3, l4⟩ := ant_length d (lo + 2 ^ d) A2 B2
      have m1 := mergeLS_cost (tagV false (ant d lo A1 B1).1.1) (tagV true (ant d (lo + 2 ^ d) A2 B2).1.1)
      have m2 := mergeLS_cost (tagV false (ant d lo A1 B1).1.2) (tagV true (ant d (lo + 2 ^ d) A2 B2).1.2)
      simp only [tagV, List.length_map] at m1 m2
      simp only [antS, ant, h, ite_false, e, val_bind, val_pure, filterS_val, filterS_cost, antS_val, tagS, tagV, mapS_val, mapS_cost,
        mergeLS_val, rowPassS_eq, colPassS_eq, cost_bind, cost_ite, cost_pure, cost_tick, Bool.false_eq_true,
        ← hA1, ← hA2, ← hB1, ← hB2]
      omega

/-! ### The kernel -/

/-- `w = 2 ^ d`. -/
def kernS (d w : ℕ) : ℕ → List ℕ → Steps (View × View)
  | 0, E => do
    tick
    let a ← mapS (fun s => (s, none)) E
    let b ← mapS (fun s => (s, none)) E
    return (a, b)
  | fuel + 1, E => do
    tick
    let n ← lenS E
    if n ≤ 1 then
      let a ← mapS (fun s => (s, none)) E
      let b ← mapS (fun s => (s, none)) E
      return (a, b)
    else
      let E1 ← takeS (n / 2) E
      let E2 ← dropS (n / 2) E
      let c ← kernS d w fuel E1
      let u ← kernS d w fuel E2
      let du ← diagS u.1
      let dc ← diagS c.2
      let A ← mergeLS c.1 du
      let B ← mergeLS u.2 dc
      antS d w 0 A B

theorem kernS_val (fuel d : ℕ) (E : List ℕ) : (kernS d (2 ^ d) fuel E).val = (kern fuel d E).1 := by
  induction fuel generalizing E with
  | zero => simp [kernS, kern]
  | succ fuel ih => by_cases h : E.length ≤ 1 <;> simp [kernS, kern, h, ih, antS_val, diagS, diagV]

theorem kernS_cost (fuel d : ℕ) (E : List ℕ) (hE : E.length ≤ fuel) :
    (kernS d (2 ^ d) fuel E).cost ≤ 7 * (kern fuel d E).2 := by
  induction fuel generalizing E with
  | zero =>
    obtain rfl : E = [] := List.length_eq_zero_iff.1 (by omega)
    simp [kernS, kern]
  | succ fuel ih =>
    by_cases h : E.length ≤ 1
    · simp [kernS, kern, h]; omega
    · have h1 := ih (E.take (E.length / 2)) (by simp; omega)
      have h2 := ih (E.drop (E.length / 2)) (by simp; omega)
      obtain ⟨l1, l2⟩ := kern_length fuel d (E.take (E.length / 2))
      obtain ⟨l3, l4⟩ := kern_length fuel d (E.drop (E.length / 2))
      have h4 := takeS_cost (E.length / 2) E
      have h5 := dropS_cost (E.length / 2) E
      set c := kern fuel d (E.take (E.length / 2)) with hc
      set u := kern fuel d (E.drop (E.length / 2)) with hu
      have m1 := mergeLS_cost c.1.1 (diagV u.1.1)
      have m2 := mergeLS_cost u.1.2 (diagV c.1.2)
      have p := antS_cost d 0 (mergeL c.1.1 (diagV u.1.1)) (mergeL u.1.2 (diagV c.1.2))
      rw [List.length_take] at l1 l2
      rw [List.length_drop] at l3 l4
      simp only [diagV, List.length_map] at m1 m2 p
      simp only [cost_takeL, cost_dropL] at h4 h5
      simp only [kernS, kern, h, ite_false, cost_bind, cost_tick, val_bind, val_tick, lenS_val, lenS_cost, takeS_val, dropS_val, kernS_val,
        cost_ite, diagS, diagV, mapS_val, mapS_cost, mergeLS_val, ← hc, ← hu]
      omega

/-! ### The counting structure -/

def mtBuildS : ℕ → List (ℕ × ℕ) → Steps (MTree × List ℕ)
  | 0, _ => do tick; return (MTree.nil, [])
  | fuel + 1, P => do
    tick
    match P with
    | [] => return (MTree.nil, [])
    | [p] => return (MTree.leaf p.1 p.2, [p.2])
    | p :: q :: P' =>
      let n ← lenS (p :: q :: P')
      let P1 ← takeS (n / 2) (p :: q :: P')
      let Q ← dropS (n / 2) (p :: q :: P')
      let L ← mtBuildS fuel P1
      let R ← mtBuildS fuel Q
      let rv ← toArrayS R.2
      let vs ← mergeS (fun x y => decide (x ≤ y)) L.2 R.2
      return (MTree.node ((Q.head?.map Prod.fst).getD 0) rv L.1 R.1, vs)

theorem mtBuildS_val (fuel : ℕ) (P : List (ℕ × ℕ)) : (mtBuildS fuel P).val = (mtBuild fuel P).1 := by
  induction fuel generalizing P with
  | zero => rfl
  | succ fuel ih =>
    match P with
    | [] => rfl
    | [p] => rfl
    | p :: q :: P' =>
      simp only [mtBuildS, mtBuild, val_bind, val_pure, lenS_val, takeS_val, dropS_val, ih, toArrayS_val, mergeS_val]

theorem mtBuild_len (fuel : ℕ) (P : List (ℕ × ℕ)) : (mtBuild fuel P).1.2.length ≤ P.length := by
  induction fuel generalizing P with
  | zero => simp [mtBuild]
  | succ fuel ih =>
    match P with
    | [] => simp [mtBuild]
    | [p] => simp [mtBuild]
    | p :: q :: P' =>
      have h1 := ih ((p :: q :: P').take ((p :: q :: P').length / 2))
      have h2 := ih ((p :: q :: P').drop ((p :: q :: P').length / 2))
      rw [List.length_take] at h1
      rw [List.length_drop] at h2
      simp only [mtBuild, List.length_merge]
      omega

theorem mtBuildS_cost (fuel : ℕ) (P : List (ℕ × ℕ)) : (mtBuildS fuel P).cost ≤ 3 * (mtBuild fuel P).2 := by
  induction fuel generalizing P with
  | zero => simp [mtBuildS, mtBuild]
  | succ fuel ih =>
    match P with
    | [] => simp [mtBuildS, mtBuild]
    | [p] => simp [mtBuildS, mtBuild]
    | p :: q :: P' =>
      have hn : 2 ≤ (p :: q :: P').length := by simp
      simp only [mtBuildS, mtBuild, cost_bind, cost_tick, cost_pure, val_tick, lenS_val, lenS_cost, takeS_val, dropS_val, mtBuildS_val,
        toArrayS_cost]
      generalize p :: q :: P' = P at hn ⊢
      have h1 := ih (P.take (P.length / 2))
      have h2 := ih (P.drop (P.length / 2))
      have l1 := mtBuild_len fuel (P.take (P.length / 2))
      have l2 := mtBuild_len fuel (P.drop (P.length / 2))
      have h3 := mergeS_cost (fun x y => decide (x ≤ y)) (mtBuild fuel (P.take (P.length / 2))).1.2
        (mtBuild fuel (P.drop (P.length / 2))).1.2
      have h4 := takeS_cost (P.length / 2) P
      have h5 := dropS_cost (P.length / 2) P
      rw [List.length_take] at l1
      rw [List.length_drop] at l2
      simp only [cost_takeL, cost_dropL] at h4 h5
      omega

def mtQueryS : MTree → ℕ → ℕ → Steps ℕ
  | MTree.nil, _, _ => do tick; return 0
  | MTree.leaf s v, l, t => do tick; return if l < s ∧ t < v then 1 else 0
  | MTree.node sp rv L R, l, t => do
    tick
    if l < sp then
      let b ← bsearchS (fun i => decide (t < rv.getD i 0)) 0 rv.size
      let q ← mtQueryS L l t
      return (rv.size - b) + q
    else mtQueryS R l t

@[simp] theorem mtQueryS_val (T : MTree) (l t : ℕ) : (mtQueryS T l t).val = (mtQuery T l t).1 := by
  induction T with
  | nil => rfl
  | leaf s v => rfl
  | node sp rv L R ihL ihR => by_cases h : l < sp <;> simp [mtQueryS, mtQuery, h, ihL, ihR]

theorem mtQueryS_cost (T : MTree) (l t : ℕ) : (mtQueryS T l t).cost ≤ 2 * (mtQuery T l t).2 := by
  induction T with
  | nil => simp [mtQueryS, mtQuery]
  | leaf s v => simp [mtQueryS, mtQuery]
  | node sp rv L R ihL ihR => by_cases h : l < sp <;> simp [mtQueryS, mtQuery, h] <;> omega

/-! ### The static oracle -/

def sPtsS (a : Arr) : Steps (List Pt) := do
  tick
  let z ← zipIdxS a 0
  filterMapS (fun x => x.1.map (fun v => (x.2, v))) z

@[simp] theorem sPtsS_val (a : Arr) : (sPtsS a).val = (sPts a).1 := by simp [sPtsS, sPts]
@[simp] theorem sPtsS_cost (a : Arr) : (sPtsS a).cost = (sPts a).2 + 2 := by simp [sPtsS, sPts]; omega

def sKernelS (a : Arr) : Steps (View × View) := do
  tick
  let P ← sPtsS a
  let m ← lenS P
  let S ← msortS keyLe m P
  let E ← mapS (fun p => p.1 + 1) S
  let e ← lenS E
  let n ← lenS a
  let l ← logS n
  let w ← pow2S (l + 1)
  kernS (l + 1) w e E

@[simp] theorem sKernelS_val (a : Arr) : (sKernelS a).val = (sKernel a).1 := by
  simp [sKernelS, sKernel, kernS_val]

theorem log_le_self (n : ℕ) : Nat.log 2 n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact (Nat.log_lt_self 2 h.ne').le

theorem kern_pos (fuel d : ℕ) (E : List ℕ) : 1 ≤ (kern fuel d E).2 := by
  cases fuel with
  | zero => simp [kern]
  | succ fuel => by_cases h : E.length ≤ 1 <;> simp [kern, h]

theorem msort_pos {α : Type} (le : α → α → Bool) (fuel : ℕ) (L : List α) : 1 ≤ (msort le fuel L).2 := by
  cases fuel with
  | zero => simp [msort]
  | succ fuel => by_cases h : L.length ≤ 1 <;> simp [msort, h]

theorem sPts_len (a : Arr) : (sPts a).1.length ≤ a.length := by
  simpa [sPts] using List.length_filterMap_le (fun x : Option ℤ × ℕ => x.1.map (fun v => (x.2, v))) a.zipIdx

theorem sKernelS_cost (a : Arr) : (sKernelS a).cost ≤ 7 * (sKernel a).2 := by
  have h0 := sPts_len a
  have h1 := msortS_cost keyLe (sPts a).1.length (sPts a).1
  have l1 := msort_length keyLe (sPts a).1.length (sPts a).1
  have h2 := kernS_cost ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1)).length (Nat.log 2 a.length + 1)
    ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1)) le_rfl
  have h3 := log_le_self a.length
  have p1 := msort_pos keyLe (sPts a).1.length (sPts a).1
  have p2 := kern_pos ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1)).length (Nat.log 2 a.length + 1)
    ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1))
  have p3 : (sPts a).2 = 2 * a.length + 1 := rfl
  simp only [List.length_map] at h2 p2
  simp only [sKernelS, sKernel, cost_bind, cost_tick, val_tick, sPtsS_val, sPtsS_cost, lenS_val, lenS_cost, msortS_val, mapS_val,
    mapS_cost, logS_val, logS_cost, pow2S_val, pow2S_cost, List.length_map]
  omega

def sBuildS (a : Arr) : Steps SIdx := do
  tick
  let n ← lenS a
  let k ← sKernelS a
  let V ← mapS (fun e => (e.1, e.2.getD (n + 1))) k.1
  let m ← lenS V
  let T ← mtBuildS m V
  return ⟨n, T.1⟩

@[simp] theorem sBuildS_val (a : Arr) : (sBuildS a).val = (sBuild a).1 := by simp [sBuildS, sBuild, mtBuildS_val]

theorem sKernel_len (a : Arr) : (sKernel a).1.1.length ≤ a.length := by
  have h := (kern_length ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1)).length (Nat.log 2 a.length + 1)
    ((msort keyLe (sPts a).1.length (sPts a).1).1.map (fun p => p.1 + 1))).1
  have : (sKernel a).1.1.length = (sPts a).1.length := by
    simpa [sKernel, msort_length] using h
  exact this.trans_le (sPts_len a)

theorem sBuildS_cost (a : Arr) : (sBuildS a).cost ≤ 7 * (sBuild a).2 := by
  have h1 := sKernelS_cost a
  have h2 := sKernel_len a
  have h3 := mtBuildS_cost ((sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1)))).length
    ((sKernel a).1.1.map (fun e => (e.1, e.2.getD (a.length + 1))))
  simp only [List.length_map] at h3
  simp only [sBuildS, sBuild, cost_bind, cost_tick, val_tick, cost_pure, lenS_val, lenS_cost, sKernelS_val, mapS_val, mapS_cost,
    List.length_map]
  omega

def sQueryS (idx : SIdx) (l r : ℕ) : Steps ℕ := do
  tick
  let t := min (r + 1) idx.n
  let x ← mtQueryS idx.tree l t
  let y ← mtQueryS idx.tree t t
  return x - y

@[simp] theorem sQueryS_val (idx : SIdx) (l r : ℕ) : (sQueryS idx l r).val = (sQuery idx l r).1 := by simp [sQueryS, sQuery]

theorem sQueryS_cost (idx : SIdx) (l r : ℕ) : (sQueryS idx l r).cost ≤ 2 * (sQuery idx l r).2 := by
  have h1 := mtQueryS_cost idx.tree l (min (r + 1) idx.n)
  have h2 := mtQueryS_cost idx.tree (min (r + 1) idx.n) (min (r + 1) idx.n)
  simp only [sQueryS, sQuery, cost_bind, cost_tick, cost_pure]
  omega

def t12PiS (a : Arr) : Steps (List (ℕ × ℕ)) := do
  tick
  let k ← sKernelS a
  filterMapS (fun e => e.2.map (fun q => (e.1, q))) k.1

@[simp] theorem t12PiS_val (a : Arr) : (t12PiS a).val = (t12Pi a).1 := by simp [t12PiS, t12Pi]

theorem t12PiS_cost (a : Arr) : (t12PiS a).cost ≤ 7 * (t12Pi a).2 := by
  have h1 := sKernelS_cost a
  simp only [t12PiS, t12Pi, cost_bind, cost_tick, val_tick, sKernelS_val, filterMapS_cost]
  omega

/-! ### The index of a product -/

def rawS (q : ℕ) (vs : List ℕ) : Steps View := do
  let z ← zipIdxS vs 0
  mapS (fun x => (KP.label q x.1 x.2, some x.2)) z

@[simp] theorem rawS_val (q : ℕ) (vs : List ℕ) : (rawS q vs).val = KP.rawL q vs := by simp [rawS, KP.rawL]
@[simp] theorem rawS_cost (q : ℕ) (vs : List ℕ) : (rawS q vs).cost = 2 * vs.length + 2 := by simp [rawS]; omega

def pBuildS (Ls Ds : List ℕ) : Steps KP.PIdx := do
  tick
  let q ← lenS Ls
  let l ← logS q
  let w ← pow2S (l + 1)
  let a ← rawS q Ls
  let A ← msortS KP.fstLe q a
  let b ← rawS q Ds
  let B ← msortS KP.fstLe q b
  let p ← antS (l + 1) w 0 A B
  let V ← mapS KP.treePt p.1
  let m ← lenS V
  let T ← mtBuildS m V
  let S ← msortS (fun x y => decide (x ≤ y)) q Ds
  let dv ← toArrayS S
  return ⟨q, dv, T.1⟩

@[simp] theorem pBuildS_val (Ls Ds : List ℕ) : (pBuildS Ls Ds).val = (KP.pBuild Ls Ds).1 := by
  simp [pBuildS, KP.pBuild, antS_val, mtBuildS_val]

theorem ant_pos (d lo : ℕ) (A B : View) : 1 ≤ (ant d lo A B).2 := by
  cases d <;> by_cases h : (A.isEmpty || B.isEmpty) = true <;> simp only [ant, h, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem mtBuild_pos (fuel : ℕ) (P : List (ℕ × ℕ)) : 1 ≤ (mtBuild fuel P).2 := by
  cases fuel with
  | zero => simp [mtBuild]
  | succ fuel =>
    match P with
    | [] => simp [mtBuild]
    | [p] => simp [mtBuild]
    | p :: q :: P' => simp only [mtBuild]; omega

theorem pBuildS_cost (Ls Ds : List ℕ) (h : Ds.length = Ls.length) : (pBuildS Ls Ds).cost ≤ 7 * (KP.pBuild Ls Ds).2 := by
  have h1 := msortS_cost KP.fstLe Ls.length (KP.rawL Ls.length Ls)
  have h2 := msortS_cost KP.fstLe Ls.length (KP.rawL Ls.length Ds)
  have h3 := msortS_cost (fun x y => decide (x ≤ y)) Ls.length Ds
  have l1 := msort_length KP.fstLe Ls.length (KP.rawL Ls.length Ls)
  have l3 := msort_length (fun x y => decide (x ≤ y)) Ls.length Ds
  have r1 : (KP.rawL Ls.length Ls).length = Ls.length := by simp [KP.rawL]
  have h4 := antS_cost (Nat.log 2 Ls.length + 1) 0 (msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1
    (msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1
  have l4 := (ant_length (Nat.log 2 Ls.length + 1) 0 (msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1
    (msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1).1
  set p := ant (Nat.log 2 Ls.length + 1) 0 (msort KP.fstLe Ls.length (KP.rawL Ls.length Ls)).1
    (msort KP.fstLe Ls.length (KP.rawL Ls.length Ds)).1 with hp
  have h5 := mtBuildS_cost (p.1.1.map KP.treePt).length (p.1.1.map KP.treePt)
  have q1 := msort_pos KP.fstLe Ls.length (KP.rawL Ls.length Ls)
  have q2 := msort_pos KP.fstLe Ls.length (KP.rawL Ls.length Ds)
  have q3 := msort_pos (fun x y => decide (x ≤ y)) Ls.length Ds
  have q4 : 1 ≤ p.2 := ant_pos _ _ _ _
  have q5 := mtBuild_pos (p.1.1.map KP.treePt).length (p.1.1.map KP.treePt)
  have h6 := log_le_self Ls.length
  simp only [List.length_map] at h5 q5
  simp only [pBuildS, KP.pBuild, cost_bind, cost_tick, val_tick, cost_pure, lenS_val, lenS_cost, logS_val, logS_cost, pow2S_val,
    pow2S_cost, rawS_val, rawS_cost, msortS_val, antS_val, mapS_val, mapS_cost, toArrayS_cost, List.length_map, ← hp]
  omega

def pQueryS (I : KP.PIdx) (a b : ℕ) : Steps ℤ := do
  tick
  let i := (a + 1) * (I.q + 1)
  let k := (b + 1) * (I.q + 1)
  let x ← mtQueryS I.tree (i - 1) 0
  let y ← mtQueryS I.tree (i - 1) k
  let c ← bsearchS (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
  return (c : ℤ) - ((x - y : ℕ) : ℤ)

@[simp] theorem pQueryS_val (I : KP.PIdx) (a b : ℕ) : (pQueryS I a b).val = (KP.pQuery I a b).1 := by simp [pQueryS, KP.pQuery]

theorem pQueryS_cost (I : KP.PIdx) (a b : ℕ) : (pQueryS I a b).cost ≤ 2 * (KP.pQuery I a b).2 := by
  have h1 := mtQueryS_cost I.tree ((a + 1) * (I.q + 1) - 1) 0
  have h2 := mtQueryS_cost I.tree ((a + 1) * (I.q + 1) - 1) ((b + 1) * (I.q + 1))
  simp only [pQueryS, KP.pQuery, cost_bind, cost_tick, cost_pure, bsearchS_cost]
  omega

end RangeLIS.Charges
