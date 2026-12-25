import RangeLIS

/-!
# The computational closure of TT, R6, TTi, R6i (a script, not part of the library)

Run with `lake env lean RangeLIS/Charges/Audit.lean`. Written without `Smoke/Charges.lean`. From the operations in the four final theorems it
follows every constant that is used in a definition, and prints each project definition that computes something, with its file and line and
* `ofPair`: the functions whose own count is taken over; `HAND` marks a definition that returns `value × steps` itself;
* `prim`: the primitives of `CostModel.lean` in it;
* `lib`: every library function in it (no list of allowed ones: all are shown, instances and proofs apart);
* `drops`: it reads `Steps.val` or `Steps.cost`, or takes a `Steps` apart;
* `pure`: it does not return `Steps`. `pure REC`: and recurses.
At the end, all library functions together.
-/

open Lean Meta Elab Command

namespace ChargesAudit

def body (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.defnInfo d) => some d.value
  | some (.opaqueInfo d) => some d.value
  | _ => none

def mod (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous

def mine (env : Environment) (n : Name) : Bool := (mod env n).getRoot == `RangeLIS || (mod env n).getRoot == `DynLIS

partial def base : Name → Name
  | .str p s => if (Name.str p s).isInternalDetail || s == "_unary" then base p else .str p s
  | .num p _ => base p
  | .anonymous => .anonymous

/-- Does it compute: neither a proof nor a type, constructor, recursor, projection, matcher. -/
def computes (n : Name) : MetaM Bool := do
  let env ← getEnv
  let some c := env.find? n | return false
  match c with
  | .defnInfo _ | .opaqueInfo _ | .recInfo _ => pure ()
  | _ => return false
  if env.isProjectionFn n || (← isMatcher n) || isCasesOnRecursor env n || isNoConfusion env n then return false
  forallTelescopeReducing c.type fun _ b => do
    if (← whnf b).isSort then return false
    return !(← isProp b)

def returnsSteps (n : Name) : MetaM Bool := do
  let some c := (← getEnv).find? n | return false
  forallTelescopeReducing c.type fun _ b => return (← whnfR b).getAppFn.isConstOf `RangeLIS.Steps

def isInst (n : Name) : MetaM Bool := do
  let some c := (← getEnv).find? n | return false
  forallTelescopeReducing c.type fun _ b => return (← isClass? b).isSome

partial def ofPairs (e : Expr) : NameSet := Id.run do
  let mut s : NameSet := {}
  if e.isAppOfArity `RangeLIS.Steps.ofPair 2 then
    s := s.insert ((e.getAppArgs[1]!.getAppFn.constName?).getD `NOT_A_CALL)
  match e with
  | .app f a => for x in (ofPairs f).toList ++ (ofPairs a).toList do s := s.insert x
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b | .forallE _ _ b _ => for x in (ofPairs b).toList do s := s.insert x
  | .letE _ _ v b _ => for x in (ofPairs v).toList ++ (ofPairs b).toList do s := s.insert x
  | _ => pure ()
  return s

partial def close (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: rest, seen =>
    if seen.contains n || !mine env n then close env rest seen
    else close env (((body env n).map (·.getUsedConstants.toList)).getD [] ++ rest) (seen.insert n)

structure Row where
  prim : NameSet := {}
  pairs : NameSet := {}
  lib : NameSet := {}
  drops : Bool := false
  recs : Bool := false

def show_ (s : NameSet) : String :=
  " ".intercalate ((s.toList.map fun n => n.toString.replace "RangeLIS." "").toArray.qsort (· < ·)).toList

elab "#audit" ns:ident* : command => liftTermElabM do
  let env ← getEnv
  let roots := ns.toList.map (·.getId)
  for r in roots do unless (body env r).isSome do throwError "no definition {r}"
  let mut rows : NameMap Row := {}
  let mut libs : NameSet := {}
  for n in (close env roots {}).toList do
    if mod env n == `RangeLIS.CostModel then continue
    let some e := body env n | continue
    unless ← computes n do continue
    let o := base n
    let mut r := (rows.find? o).getD {}
    r := { r with pairs := (ofPairs e).foldl (·.insert ·) r.pairs }
    for x in e.getUsedConstants do
      if mod env x == `RangeLIS.CostModel then
        if x == `RangeLIS.Steps.val || x == `RangeLIS.Steps.cost || x == `RangeLIS.Steps.casesOn || x == `RangeLIS.Steps.mk then
          r := { r with drops := true }
        else unless ← isInst x do r := { r with prim := r.prim.insert x }
      else if (x.toString.splitOn "brecOn").length > 1 || (x.toString.splitOn "WellFounded").length > 1 || x.getString! == "rec" then
        r := { r with recs := true }
      else if !mine env x then
        if ← computes x then unless ← isInst x do
          r := { r with lib := r.lib.insert x }; libs := libs.insert x
    rows := rows.insert o r
  let mut out : Array (String × ℕ × String) := #[]
  for (n, r) in rows.toList do
    let line := ((← findDeclarationRanges? n).map (·.range.pos.line)).getD 0
    let s ← returnsSteps n
    let some c := env.find? n | continue
    let hand ← forallTelescopeReducing c.type fun _ b => do
      let b ← whnfR b
      return b.isAppOfArity ``Prod 2 && b.getAppArgs[1]!.isConstOf ``Nat
    let kind := if s then "" else if hand then (if r.recs then " HAND REC" else " HAND") else if r.recs then " pure REC" else " pure"
    out := out.push ((mod env n).toString.replace "RangeLIS." "", line,
      s!"{(mod env n).toString.replace "RangeLIS." ""}:{line} {n.toString.replace "RangeLIS." ""}{kind}{if r.drops then " DROPS" else ""} | ofPair: {show_ r.pairs} | prim: {(show_ r.prim).replace "Steps." ""} | lib: {show_ r.lib}")
  let sorted := out.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  logInfo s!"{sorted.size} definitions\n{"\n".intercalate (sorted.toList.map (·.2.2))}\nALL LIBRARY FUNCTIONS: {show_ libs}"

end ChargesAudit

#audit RangeLIS.TreeAlg.tcBuild RangeLIS.TreeAlg.tcAssign RangeLIS.TreeAlg.tcQuery RangeLIS.TreeAlg.treeCap
  RangeLIS.TreeAlg.tcTotal RangeLIS.TreeAlg.tcMemory RangeLIS.TreePivot.tpBuild RangeLIS.TreePivot.tpAssign RangeLIS.TreePivot.tpQuery
  RangeLIS.TreePivot.tpState RangeLIS.TreePivot.tpAns RangeLIS.TreePivot.tpAssignTotal RangeLIS.TreePivot.tpMemory
  RangeLIS.SqrtAlg.sqrtAlgB RangeLIS.Gap.ttiStart RangeLIS.Gap.ttiStep RangeLIS.Gap.ttiQuery RangeLIS.Gap.ttiTotal RangeLIS.Gap.ttiMemory
  RangeLIS.Gap.tpiBuild RangeLIS.Gap.tpiStep RangeLIS.Gap.tpiQuery
