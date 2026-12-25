import RangeLIS.Charges.SimTree
import RangeLIS.SqrtAlgDefs

/-!
# The √N structure with every charge step by step

As `SimTree.lean`, for `WaveletDefs.lean` and `SqrtAlgDefs.lean`: the definitions that reach `bsearch`, `msort` or `sKernel` are repeated with
the routines of `Static.lean`, up to `assignSS` and `initSS`. Each simulates the original with `c = 7`. The prefix query `askS` uses no such routine.
-/

namespace RangeLIS.Charges

open Steps SqrtAlg

/-! ### Functions with a window oracle as argument -/

section Q

variable {Q' Q : ℤ → ℤ → Steps ℤ} (h : ∀ a b, Sim 7 (Q' a b) (Q a b))
include h

theorem evalS_sim (t : QTree) (v : ℤ) : Sim 7 (evalS Q' t v) (evalS Q t v) := by
  induction t with
  | leaf u G => unfold evalS; sim; exact h _ _
  | node a b thr tag l r ihl ihr => unfold evalS; sim

theorem queryS_sim (t : QTree) (lo hi v : ℤ) : Sim 7 (queryS Q' t lo hi v) (queryS Q t lo hi v) := by
  induction t with
  | leaf u G => unfold queryS; sim; exact h _ _
  | node a b thr tag l r ihl ihr => unfold queryS; sim; exact evalS_sim h _ _

omit h in
theorem firstS_sim {p' p : ℤ → Steps Bool} (hp : ∀ x, Sim 7 (p' x) (p x)) (lo : ℤ) (t : Ordnode ℤ) :
    Sim 7 (firstS p' lo t) (firstS p lo t) := by
  induction t with
  | nil => exact Sim.r7 _
  | node s l y r ihl ihr => unfold firstS; sim; exact hp _

omit h in
theorem lastS_sim {p' p : ℤ → Steps Bool} (hp : ∀ x, Sim 7 (p' x) (p x)) (lo : ℤ) (t : Ordnode ℤ) :
    Sim 7 (lastS p' lo t) (lastS p lo t) := by
  induction t with
  | nil => exact Sim.r7 _
  | node s l y r ihl ihr => unfold lastS; sim; exact hp _

theorem thrS_sim (W : Ordnode ℤ) (l r : QTree) : Sim 7 (thrS Q' W l r) (thrS Q W l r) := by
  have e := evalS_sim h
  unfold thrS
  sim
  · exact e _ _
  · exact e _ _
  · refine firstS_sim (fun c => ?_) _ _
    sim <;> exact e _ _

theorem rangeAddS_sim (W : Ordnode ℤ) (lo hi δ : ℤ) (t : QTree) : Sim 7 (rangeAddS Q' W lo hi δ t) (rangeAddS Q W lo hi δ t) := by
  induction t with
  | leaf u G => exact Sim.r7 _
  | node a b thr tag l r ihl ihr => unfold rangeAddS; sim; exact thrS_sim h _ _ _

theorem buildS_sim (W : Ordnode ℤ) (A : Array (ℤ × ℤ)) (lo len : ℕ) : Sim 7 (buildS Q' W A lo len) (buildS Q W A lo len) := by
  rw [buildS.eq_def Q', buildS.eq_def Q]
  refine Sim.bind (Sim.r7 _) ?_
  by_cases hl : len ≤ 1
  · simp only [hl]; exact Sim.r7 _
  · simp only [hl]
    refine Sim.bind (buildS_sim W A lo (len / 2)) (Sim.bind (buildS_sim W A _ _) (Sim.bind (thrS_sim h _ _ _) (Sim.r7 _)))
termination_by len
decreasing_by all_goals omega

end Q

/-! ### The window oracle -/

def wBuildS (a : Arr) : Steps WIdx := do
  tick
  let n ← lenL a
  let k ← sKernelS a
  let L ← fillS (n + 1) k.1 0 n
  let T ← wavBuild 0 (n + 2) L
  return ⟨n, T⟩

theorem wBuild_sim (a : Arr) : Sim 7 (wBuildS a) (wBuild a) := by unfold wBuildS wBuild; sim; exact sKernel_sim _

def mkWinS (A : Array (Option ℤ)) (lo len : ℕ) : Steps WinNode := do
  tick
  let ps ← cellPts A lo len
  let m ← lenL ps
  let srt ← msortS keyLe m ps
  let ks ← mapL key srt
  let ka ← toArrayL ks
  let tr ← mapL (fun p : Pt => (some (p.1 : ℤ) : Option ℤ)) srt
  let ix ← wBuildS tr
  return ⟨ka, ix⟩

theorem mkWin_sim (A : Array (Option ℤ)) (lo len : ℕ) : Sim 7 (mkWinS A lo len) (mkWin A lo len) := by
  unfold mkWinS mkWin
  sim
  · exact msort_sim _ _ _
  · exact wBuild_sim _

def rankNS (nd : WinNode) (v : ℤ) : Steps ℕ := do
  tick
  bsearchS (fun i => decide (v < (ofLex (nd.keys.getD i (toLex (v, 0)))).1)) 0 nd.keys.size

/-- The one place where the extra step of `bsearchS` is paid by the `tick` in front of the search. -/
theorem rankN_sim (nd : WinNode) (v : ℤ) : Sim 7 (rankNS nd v) (rankN nd v) := by
  constructor
  · simp [rankNS, rankN]
  · simp [rankNS, rankN]; omega

def winNS (nd : Option WinNode) (u v : ℤ) : Steps ℤ := do
  tick
  match nd with
  | none => return 0
  | some nd =>
    let i ← rankNS nd u
    let j ← rankNS nd v
    if i < j then
      let a ← wQuery nd.idx i (j - 1)
      return (a : ℤ)
    else return 0

theorem winN_sim (nd : Option WinNode) (u v : ℤ) : Sim 7 (winNS nd u v) (winN nd u v) := by
  cases nd with
  | none => exact Sim.r7 _
  | some nd => unfold winNS winN; sim <;> exact rankN_sim _ _

/-! ### `SqrtAlgDefs.lean` -/

def buildTreeSS (nd : Option WinNode) (vs : List ℤ) (T : Ordnode ℤ) : Steps (Option QTree × Ordnode ℤ) := do
  tick
  let W ← insertAllS vs .nil
  let zs ← flatS W []
  let ls ← traverseL (fun z => do
    let g ← rankS (z - 1) T
    return (z - 1, (g : ℤ))) zs
  let A ← toArrayL ls
  if A.size = 0 then return (none, W)
  else
    let t ← buildS (winNS nd) W A 0 A.size
    return (some t, W)

theorem buildTreeS_sim (nd : Option WinNode) (vs : List ℤ) (T : Ordnode ℤ) :
    Sim 7 (buildTreeSS nd vs T) (buildTreeS nd vs T) := by
  unfold buildTreeSS buildTreeS; sim; exact buildS_sim (winN_sim nd) _ _ _ _

def probeSS (B : Block) (lo hi v : ℤ) : Steps (WithBot ℤ) := do
  tick
  if lo ≤ min hi v then
    let a ← match B.tr with
      | none => pure (⊥ : WithBot ℤ)
      | some t => queryS (winNS B.nd) t lo (min hi v) v
    let g ← rankS (min hi v) B.before
    let m ← winNS B.nd (min hi v) v
    return max a (((g : ℤ) + m : ℤ) : WithBot ℤ)
  else return ⊥

theorem probeS_sim (B : Block) (lo hi v : ℤ) : Sim 7 (probeSS B lo hi v) (probeS B lo hi v) := by
  have e := winN_sim B.nd
  unfold probeSS probeS
  cases B.tr <;> sim
  · exact e _ _
  · exact queryS_sim e _ _ _ _
  · exact e _ _

def ghatSS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps (WithBot ℤ) := do
  tick
  let g ← rankS v B.after
  if del then return ((g : ℤ) : WithBot ℤ)
  else
    let p ← probeSS B (max lo α) (match β with
      | ⊤ => v
      | (t : ℤ) => t - 1) v
    return max ((g : ℤ) : WithBot ℤ) (((1 : ℤ) : WithBot ℤ) + p)

theorem ghatS_sim (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 7 (ghatSS B lo del α β v) (ghatS B lo del α β v) := by
  unfold ghatSS ghatS; sim; exact probeS_sim _ _ _ _

def predLSS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps Bool := do
  tick
  let a ← probeSS B lo (α - 1) v
  let g ← ghatSS B lo del α β v
  return decide (a < g)

theorem predLS_sim (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 7 (predLSS B lo del α β v) (predLS B lo del α β v) := by
  unfold predLSS predLS
  sim
  · exact probeS_sim _ _ _ _
  · exact ghatS_sim _ _ _ _ _ _

def predRSS (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) : Steps Bool := do
  tick
  let a ← match β with
    | ⊤ => pure (⊥ : WithBot ℤ)
    | (t : ℤ) => probeSS B (max lo t) v v
  let g ← ghatSS B lo del α β v
  return decide (a < g)

theorem predRS_sim (B : Block) (lo : ℤ) (del : Bool) (α : ℤ) (β : WithTop ℤ) (v : ℤ) :
    Sim 7 (predRSS B lo del α β v) (predRS B lo del α β v) := by
  unfold predRSS predRS
  cases β using WithTop.recTopCoe <;> sim
  · exact ghatS_sim _ _ _ _ _ _
  · exact probeS_sim _ _ _ _
  · exact ghatS_sim _ _ _ _ _ _

theorem searchQ_sim (n : ℤ) {p' p q' q : ℤ → Steps Bool} (hp : ∀ x, Sim 7 (p' x) (p x)) (hq : ∀ x, Sim 7 (q' x) (q x))
    (lo top : ℤ) (wk : Ordnode ℤ) : Sim 7 (SqrtAlg.searchS n p' q' lo top wk) (SqrtAlg.searchS n p q lo top wk) := by
  unfold SqrtAlg.searchS
  refine Sim.bind (Sim.r7 _) (Sim.bind (firstS_sim (fun x => hp _) _ _) ?_)
  generalize (firstS (fun key => p (key / n)) (lo * n) wk).val = a
  cases a using WithTop.recTopCoe with
  | top => exact Sim.r7 _
  | coe i =>
    refine Sim.bind (hq _) (Sim.ite (fun _ => Sim.r7 _) (fun _ => ?_))
    exact Sim.bind (lastS_sim (fun x => hq _) _ _) (Sim.r7 _)

def waveFromSS (S : SqState) (lo top : ℤ) (del : Bool) :
    ℕ → ℕ → ℤ → WithTop ℤ → Steps (List (ℕ × ℤ × WithTop ℤ))
  | 0, _, _, _ => do tick; return []
  | fuel + 1, k, α, β => do
    tick
    if blocks S.arr.size S.b < k then return []
    else
      let B := S.block k
      let sr ← SqrtAlg.searchS S.arr.size (predLSS B lo del α β) (predRSS B lo del α β) lo top S.wk
      match sr with
      | none => return []
      | some (α', β') =>
        let rest ← waveFromSS S lo top del fuel (k + 1) α' β'
        return (k, α', β') :: rest

theorem waveFromS_sim (S : SqState) (lo top : ℤ) (del : Bool) (fuel k : ℕ) (α : ℤ) (β : WithTop ℤ) :
    Sim 7 (waveFromSS S lo top del fuel k α β) (waveFromS S lo top del fuel k α β) := by
  induction fuel generalizing k α β with
  | zero => exact Sim.r7 _
  | succ fuel ih =>
    unfold waveFromSS waveFromS
    refine Sim.bind (Sim.r7 _) (Sim.ite (fun _ => Sim.r7 _) (fun _ => ?_))
    dsimp only
    refine Sim.bind (searchQ_sim _ (predLS_sim _ _ _ _ _) (predRS_sim _ _ _ _ _) _ _ _) ?_
    generalize (SqrtAlg.searchS S.arr.size (predLS (S.block k) lo del α β) (predRS (S.block k) lo del α β) lo top S.wk).val = r
    rcases r with _ | ⟨a, b⟩
    · exact Sim.r7 _
    · exact Sim.bind (ih _ _ _) (Sim.r7 _)

def waveSS (S : SqState) (del : Bool) (k₀ : ℕ) (α β : WithTop ℤ) : Steps (List (ℕ × ℤ × WithTop ℤ)) := do
  tick
  match α with
  | ⊤ => return []
  | (α : ℤ) =>
    let n : ℤ := S.arr.size
    let mi ← minS S.wk
    let ma ← maxS S.wk
    let lo := match mi with
      | ⊤ => 0
      | (k : ℤ) => k / n - 1
    let top := match ma with
      | ⊥ => 0
      | (k : ℤ) => k / n + 1
    let w ← waveFromSS S lo top del (blocks S.arr.size S.b) (k₀ + 1) α β
    return (k₀, α, β) :: w

theorem waveS_sim (S : SqState) (del : Bool) (k₀ : ℕ) (α β : WithTop ℤ) : Sim 7 (waveSS S del k₀ α β) (waveS S del k₀ α β) := by
  unfold waveSS waveS
  cases α using WithTop.recTopCoe with
  | top => exact Sim.r7 _
  | coe α => sim; exact waveFromS_sim _ _ _ _ _ _ _ _

def addRecsSS (idx : Array (Option WinNode)) (bt : Array (Ordnode ℤ)) (del : Bool) :
    List (ℕ × ℤ × WithTop ℤ) → Array (Option QTree) → Steps (Array (Option QTree))
  | [], ts => do tick; return ts
  | r :: rs, ts => do
    tick
    match ts.getD (r.1 + 1) none with
    | none => addRecsSS idx bt del rs ts
    | some t =>
      let hi := match r.2.2 with
        | ⊤ => t.last
        | (u : ℤ) => u - 1
      let t' ← rangeAddS (winNS (idx.getD (r.1 + 1) none)) (bt.getD (r.1 + 1) .nil) r.2.1 hi
        (if del then -1 else 1) t
      let ts' ← writeA ts (r.1 + 1) (some t')
      addRecsSS idx bt del rs ts'

theorem addRecsS_sim (idx : Array (Option WinNode)) (bt : Array (Ordnode ℤ)) (del : Bool) (rs : List (ℕ × ℤ × WithTop ℤ))
    (ts : Array (Option QTree)) : Sim 7 (addRecsSS idx bt del rs ts) (addRecsS idx bt del rs ts) := by
  induction rs generalizing ts with
  | nil => exact Sim.r7 _
  | cons r rs ih =>
    unfold addRecsSS addRecsS
    refine Sim.bind (Sim.r7 _) ?_
    cases ts.getD (r.1 + 1) none with
    | none => exact ih _
    | some t => exact Sim.bind (rangeAddS_sim (winN_sim _) _ _ _ _ _) (Sim.bind (Sim.r7 _) (ih _))

def phaseSS (S : SqState) (x : ℕ) (new : Option ℤ) : Steps SqState := do
  tick
  let k := x / S.b
  let T := S.vers.getD k .nil
  let old ← cellVals S.arr (k * S.b) S.b
  let arr ← writeA S.arr x new
  let cur ← cellVals arr (k * S.b) S.b
  let ro ← replayS old T []
  let rn ← replayS cur T ro.2
  let del := new.isNone
  let α ← minDiffS (if del then ro.1 else rn.1) (if del then rn.1 else ro.1) rn.2
  let β ← minDiffS (if del then rn.1 else ro.1) (if del then ro.1 else rn.1) rn.2
  let recs ← waveSS ⟨S.b, arr, S.idx, S.trees, S.vers, S.wk, S.bt⟩ del (k + 1) α β
  let nd ← mkWinS arr (k * S.b) S.b
  let idx ← writeA S.idx (k + 1) (some nd)
  let trees ← addRecsSS idx S.bt del recs S.trees
  let vers ← changesS del recs S.vers
  let nb ← buildTreeSS (some nd) cur (vers.getD k .nil)
  let trees' ← writeA trees (k + 1) nb.1
  let bt ← writeA S.bt (k + 1) nb.2
  return ⟨S.b, arr, idx, trees', vers, S.wk, bt⟩

theorem phaseS_sim (S : SqState) (x : ℕ) (new : Option ℤ) : Sim 7 (phaseSS S x new) (SqrtAlg.phaseS S x new) := by
  unfold phaseSS SqrtAlg.phaseS
  sim
  · exact waveS_sim _ _ _ _ _
  · exact mkWin_sim _ _ _
  · exact addRecsS_sim _ _ _ _ _
  · exact buildTreeS_sim _ _ _

/-- An assignment. -/
def assignSS (S : SqState) (x : ℕ) (y : Option ℤ) : Steps SqState := do
  tick
  if x < S.arr.size then
    let n : ℤ := S.arr.size
    let old := S.arr.getD x none
    let wk ← match y with
      | some w => insertS (w * n + x) S.wk
      | none => pure S.wk
    let S0 : SqState := ⟨S.b, S.arr, S.idx, S.trees, S.vers, wk, S.bt⟩
    let S1 ← if old.isSome then phaseSS S0 x none else pure S0
    let S2 ← if y.isSome then phaseSS S1 x y else pure S1
    let wk' ← match old with
      | none => pure S2.wk
      | some z =>
        let same := match y with
          | some w => decide (w = z)
          | none => false
        if same then pure S2.wk else eraseS (z * n + x) S2.wk
    return ⟨S2.b, S2.arr, S2.idx, S2.trees, S2.vers, wk', S2.bt⟩
  else return S

theorem assignS_sim (S : SqState) (x : ℕ) (y : Option ℤ) : Sim 7 (assignSS S x y) (assignS S x y) := by
  unfold assignSS assignS
  refine Sim.bind (Sim.r7 _) (Sim.ite (fun _ => ?_) (fun _ => Sim.r7 _))
  cases S.arr.getD x none <;> cases y <;> sim <;> exact phaseS_sim _ _ _

def buildBlocksS (A : Array (Option ℤ)) (b : ℕ) : ℕ → ℕ → Ordnode ℤ → Steps (List Built)
  | _, 0, _ => do tick; return []
  | k, cnt + 1, T => do
    tick
    let vs ← cellVals A (k * b) b
    let nd ← mkWinS A (k * b) b
    let nb ← buildTreeSS (some nd) vs T
    let p ← replayS vs T []
    let r ← buildBlocksS A b (k + 1) cnt p.1
    return ⟨nd, nb.1, nb.2, p.1⟩ :: r

theorem buildBlocks_sim (A : Array (Option ℤ)) (b k cnt : ℕ) (T : Ordnode ℤ) :
    Sim 7 (buildBlocksS A b k cnt T) (buildBlocks A b k cnt T) := by
  induction cnt generalizing k T with
  | zero => exact Sim.r7 _
  | succ cnt ih =>
    unfold buildBlocksS buildBlocks
    sim
    · exact mkWin_sim _ _ _
    · exact buildTreeS_sim _ _ _
    · exact ih _ _

/-- Preprocessing with blocks of `b` cells. -/
def initSS (b : ℕ) (a : Arr) : Steps SqState := do
  tick
  let A ← toArrayL a
  let bs ← buildBlocksS A b 0 (blocks A.size b) .nil
  let nds ← mapL (fun B : Built => some B.nd) bs
  let idx ← toArrayL (none :: nds)
  let trs ← mapL Built.tr bs
  let trees ← toArrayL (none :: trs)
  let afs ← mapL Built.after bs
  let vers ← toArrayL (Ordnode.nil :: afs)
  let bts ← mapL Built.bt bs
  let bt ← toArrayL (Ordnode.nil :: bts)
  let wk ← keysS A 0 A.size .nil
  return ⟨b, A, idx, trees, vers, wk, bt⟩

theorem initS_sim (b : ℕ) (a : Arr) : Sim 7 (initSS b a) (initS b a) := by
  unfold initSS initS; sim; exact buildBlocks_sim _ _ _ _ _

end RangeLIS.Charges
