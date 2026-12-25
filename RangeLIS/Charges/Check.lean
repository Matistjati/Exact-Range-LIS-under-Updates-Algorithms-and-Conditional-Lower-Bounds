import RangeLIS.Charges.Final

/-!
# Checks of the stepwise versions (a script, not part of the library)

`lake env lean RangeLIS/Charges/Check.lean`. (1) Axioms. (2) The definitions reachable from the stepwise operations: none may use `Steps.ofPair`,
write a `Steps` by hand, read `Steps.val`, `Steps.cost`, or call
`build`, `assign` of the original √N structure; every library function in them is printed. (3) Measured ratio of the stepwise to
the hand-written count, and that the values agree with brute force, on pseudo-random arrays with empty cells and equal values.
-/

open RangeLIS RangeLIS.Charges RangeLIS.Steps

#print axioms TT_stepwise
#print axioms R6_stepwise
#print axioms TTi_stepwise
#print axioms R6i_stepwise
#print axioms sBuildS_cost
#print axioms sBuildS_val
#print axioms pBuildS_cost
#print axioms pBuildS_val
#print axioms sQueryS_cost
#print axioms pQueryS_cost
#print axioms t12PiS_cost
#print axioms msortS_cost
#print axioms bsearchS_eq
#print axioms lenS_eq
#print axioms toArrayS_eq
#print axioms dropS_cost

open Lean Meta Elab Command in
elab "#stepwise" ns:ident* : command => liftTermElabM do
  let env ← getEnv
  let body := fun (n : Name) => match env.find? n with
    | some (.defnInfo d) => some d.value
    | some (.opaqueInfo d) => some d.value
    | _ => none
  let mine := fun (n : Name) => ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.getRoot == `RangeLIS).getD true
  let model := fun (n : Name) => ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]! == `RangeLIS.CostModel).getD false
  let mut todo := ns.toList.map (·.getId)
  let mut seen : NameSet := {}
  let mut libs : NameSet := {}
  let mut count := 0
  let mut users : Array (Name × Name) := #[]
  repeat
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n || model n then continue
      seen := seen.insert n
      -- the type `Piv (sqrtAlgB b)` mentions the original structure; of its operations only `ask` may be called (checked below)
      if n == `RangeLIS.SqrtAlg.sqrtAlgB then
        todo := `RangeLIS.SqrtAlg.askS :: todo
        continue
      let some e := body n | continue
      if (env.find? n).any fun c => c.type.getForallBody.isProp then continue
      count := count + 1
      for x in e.getUsedConstants do
        if [`RangeLIS.Steps.ofPair, `RangeLIS.Steps.mk, `RangeLIS.Steps.val, `RangeLIS.Steps.cost, `RangeLIS.Steps.casesOn,
            `RangeLIS.PrefixAlg.build, `RangeLIS.PrefixAlg.assign].contains x then
          throwError "{n} uses {x}"
        if mine x then todo := x :: todo
        else if let some c := env.find? x then
          if c matches .defnInfo _ | .opaqueInfo _ then
            let inst ← forallTelescopeReducing c.type fun _ b => return (← isClass? b).isSome || (← whnf b).isSort || (← isProp b)
            unless inst || env.isProjectionFn x || (← isMatcher x) || isCasesOnRecursor env x do
              libs := libs.insert x
              if x == `List.length || x == `List.toArray then users := users.push (n, x)
  logInfo s!"{count} definitions, no count written by hand; library functions: {libs.toList}; list functions used by: {users}"

#stepwise RangeLIS.Charges.tcBuildS RangeLIS.Charges.tcAssignS RangeLIS.TreeAlg.tcQuery RangeLIS.Charges.tpBuildS RangeLIS.Charges.tpAssignS
  RangeLIS.TreePivot.tpQuery RangeLIS.Charges.ttiStartS RangeLIS.Charges.ttiStepS RangeLIS.Gap.ttiQuery RangeLIS.Charges.tpiBuildS
  RangeLIS.Charges.tpiStepS RangeLIS.Gap.tpiQuery RangeLIS.Charges.t12PiS

/-- Pseudo-random cells; about one in eight is empty. -/
def cells (n vals : ℕ) : ℕ → List (Option ℤ)
  | seed => ((List.range n).foldl (fun (p : List (Option ℤ) × ℕ) _ =>
      let s := (p.2 * 1103515245 + 12345) % 2147483648
      ((if (s / 65536) % 8 = 0 then none else some (((s / 524288) % vals : ℕ) : ℤ)) :: p.1, s)) ([], seed)).1

def ratio (a b : ℕ) : String := s!"{a}/{b} = {(100 * a / b)}%"

/-- Longest increasing subsequence by the quadratic recursion. -/
def brute (l : List ℤ) : ℕ :=
  ((l.foldl (fun (t : List (ℤ × ℕ)) x => (x, ((t.filter (·.1 < x)).map (·.2)).foldl max 0 + 1) :: t) []).map (·.2)).foldl max 0

#eval do
  let mut out := []
  for (n, v) in [(1, 3), (2, 3), (3, 3), (8, 5), (64, 1000), (500, 7), (1000, 1000000)] do
    let a := cells n v (n + v)
    let b := sBuildS a
    let mut wrong := 0
    let mut q := 0
    for l in [0, n / 3, n / 2] do
      for r in [n / 4, n / 2, n - 1] do
        q := q + 1
        if (sQueryS b.val l r).val != brute (((a.take (r + 1)).drop l).filterMap id) then wrong := wrong + 1
    let Ls := (a.map fun (o : Option ℤ) => (o.getD 0).toNat % (n + 1))
    let s := s!"n = {n}: sBuild {ratio b.cost (sBuild a).2}, sQuery {ratio (sQueryS b.val 0 (n - 1)).cost (sQuery b.val 0 (n - 1)).2}, " ++
      s!"pBuild {ratio (pBuildS Ls Ls.reverse).cost (KP.pBuild Ls Ls.reverse).2}; {wrong} of {q} answers wrong"
    out := s :: out
  IO.println ("\n".intercalate out.reverse)

/-- The whole structures: original and stepwise steps of preprocessing and of 40 assignments, and the answers afterwards. -/
def whole (n τ : ℕ) : String := Id.run do
  let a := cells n 50 7
  let mut S := (tcBuildS τ a).val
  let mut Q := (initSS (Nat.sqrt n + 1) a).val
  let mut A := a.toArray
  let mut c := (0, 0, 0, 0)
  let mut wrong := 0
  for (v, i) in (cells 40 50 99).zipIdx do
    let x := (i * 37 + 5) % n
    let s := tcAssignS τ S x v
    let q := assignSS Q x v
    c := (c.1 + s.cost, c.2.1 + (TreeAlg.tcAssign τ S x v).cost, c.2.2.1 + q.cost, c.2.2.2 + (SqrtAlg.assignS Q x v).cost)
    S := s.val; Q := q.val; A := A.setIfInBounds x v
    let l := i % (n / 2)
    if (TreeAlg.tcQuery S l (n - 1 - l)).val != min (brute (((A.toList.take (n - l)).drop l).filterMap id)) τ then wrong := wrong + 1
    if (SqrtAlg.askS Q (n - 1 - l)).val != brute ((A.toList.take (n - l)).filterMap id) then wrong := wrong + 1
  return s!"n = {n}, cap {τ}: tree build {ratio (tcBuildS τ a).cost (TreeAlg.tcBuild τ a).cost}, assign {ratio c.1 c.2.1}; " ++
    s!"√n structure build {ratio (initSS (Nat.sqrt n + 1) a).cost (SqrtAlg.initS (Nat.sqrt n + 1) a).cost}, " ++
    s!"assign {ratio c.2.2.1 c.2.2.2}; {wrong} of 80 answers wrong"

#eval whole 20 5
#eval whole 60 4
#eval whole 150 30
