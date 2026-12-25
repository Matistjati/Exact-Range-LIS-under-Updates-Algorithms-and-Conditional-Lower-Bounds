import RangeLIS.Charges.Static
import RangeLIS.TreeAlgDefs

/-!
# The transposed kernel tree with every charge step by step

`Sim c m' m`: the computation `m'` returns the value of `m` and takes at most `c` times its steps. The definitions of
`TreeAlgDefs.lean` that use a routine with a hand-written charge are repeated with the routine of `Static.lean` in its place (`…S`, otherwise
word for word), up to `tcBuildS` and `tcAssignS`. Each simulates the original with `c = 7`. `tcQuery` uses no such routine.
-/

namespace RangeLIS.Charges

open Steps

/-- The same value, and at most `c` times the steps. -/
def Sim {α : Type} (c : ℕ) (m' m : Steps α) : Prop := m'.val = m.val ∧ m'.cost ≤ c * m.cost

namespace Sim

variable {α β : Type} {c : ℕ}

theorem refl (hc : 1 ≤ c) (m : Steps α) : Sim c m m := ⟨rfl, Nat.le_mul_of_pos_left _ hc⟩

theorem r7 (m : Steps α) : Sim 7 m m := refl (by norm_num) m

theorem mono {c' : ℕ} (h : c ≤ c') {m' m : Steps α} (s : Sim c m' m) : Sim c' m' m :=
  ⟨s.1, s.2.trans (Nat.mul_le_mul_right _ h)⟩

theorem bind {m' m : Steps α} {f' f : α → Steps β} (h : Sim c m' m) (hf : Sim c (f' m.val) (f m.val)) :
    Sim c (m' >>= f') (m >>= f) := by
  refine ⟨?_, ?_⟩
  · rw [val_bind, val_bind, h.1, hf.1]
  · rw [cost_bind, cost_bind, h.1, Nat.mul_add]; exact Nat.add_le_add h.2 hf.2

theorem ite {p : Prop} [Decidable p] {a' a b' b : Steps α} (h1 : p → Sim c a' a) (h2 : ¬p → Sim c b' b) :
    Sim c (if p then a' else b') (if p then a else b) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

theorem dite {p : Prop} [Decidable p] {a' a : p → Steps α} {b' b : ¬p → Steps α} (h1 : ∀ h, Sim c (a' h) (a h))
    (h2 : ∀ h, Sim c (b' h) (b h)) : Sim c (if h : p then a' h else b' h) (if h : p then a h else b h) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

end Sim

/-- Go through two computations of the same shape. What is left are the places where they differ. -/
macro "sim" : tactic => `(tactic| repeat' first
  | with_reducible exact Sim.r7 _
  | with_reducible assumption
  | with_reducible refine Sim.bind ?_ ?_
  | with_reducible refine Sim.ite (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Sim.dite (fun _ => ?_) (fun _ => ?_)
  | (fail_if_no_progress dsimp only))

/-! ### The routines -/

theorem msort_sim {α : Type} (le : α → α → Bool) (fuel : ℕ) (L : List α) : Sim 7 (msortS le fuel L) (ofPair (msort le fuel L)) :=
  Sim.mono (by norm_num) ⟨msortS_val le fuel L, msortS_cost le fuel L⟩

theorem sBuild_sim (a : Arr) : Sim 7 (sBuildS a) (ofPair (sBuild a)) := ⟨sBuildS_val a, sBuildS_cost a⟩

theorem sKernel_sim (a : Arr) : Sim 7 (sKernelS a) (ofPair (sKernel a)) := ⟨sKernelS_val a, sKernelS_cost a⟩

theorem sQuery_sim (ix : SIdx) (l r : ℕ) : Sim 7 (sQueryS ix l r) (ofPair (sQuery ix l r)) :=
  Sim.mono (by norm_num) ⟨sQueryS_val ix l r, sQueryS_cost ix l r⟩

theorem pBuild_sim (Ls Ds : List ℕ) (h : Ds.length = Ls.length) : Sim 7 (pBuildS Ls Ds) (ofPair (KP.pBuild Ls Ds)) :=
  ⟨pBuildS_val Ls Ds, pBuildS_cost Ls Ds h⟩

theorem pQuery_sim (I : KP.PIdx) (a b : ℕ) : Sim 7 (pQueryS I a b) (ofPair (KP.pQuery I a b)) :=
  Sim.mono (by norm_num) ⟨pQueryS_val I a b, pQueryS_cost I a b⟩

open TreeAlg

/-! ### Searches with a counted test -/

theorem searchS_sim {P' P : ℕ → Steps Bool} (h : ∀ i, Sim 7 (P' i) (P i)) (lo hi : ℕ) :
    Sim 7 (TreeAlg.searchS P' lo hi) (TreeAlg.searchS P lo hi) := by
  rw [TreeAlg.searchS.eq_def P', TreeAlg.searchS.eq_def P]
  sim
  · exact h _
  · exact searchS_sim h _ _
  · exact searchS_sim h _ _
termination_by hi - lo

theorem locate_sim (n K : ℕ) {Q' Q : ℕ → ℕ → Steps ℕ} (h : ∀ a b, Sim 7 (Q' a b) (Q a b)) (j : ℕ) (rs : List ℕ) (seen : Ordnode ℤ) :
    Sim 7 (locate n K Q' j rs seen) (locate n K Q j rs seen) := by
  induction rs generalizing j seen with
  | nil => exact Sim.r7 _
  | cons r rs ih =>
    refine Sim.bind (Sim.r7 _) (Sim.bind (searchS_sim (fun b => ?_) _ _) (Sim.bind (Sim.r7 _) (Sim.bind (ih _ _) (Sim.r7 _))))
    exact Sim.bind (h _ _) (Sim.bind (Sim.r7 _) (Sim.bind (h _ _) (Sim.r7 _)))

theorem locate_len (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) (j : ℕ) (rs : List ℕ) (seen : Ordnode ℤ) :
    (locate n K Q j rs seen).val.length = rs.length := by
  induction rs generalizing j seen with
  | nil => rfl
  | cons r rs ih => simp [locate, ih]

theorem newRows_sim (n k : ℕ) {F' F : ℕ → ℕ → Steps ℕ} (h : ∀ a b, Sim 7 (F' a b) (F a b)) (es : List (ℕ × Option ℕ)) (t : XT) :
    Sim 7 (newRows n k F' es t) (newRows n k F es t) := by
  induction es generalizing t with
  | nil => exact Sim.r7 _
  | cons e es ih =>
    obtain ⟨s, o⟩ := e
    exact Sim.bind (Sim.r7 _) (Sim.bind (searchS_sim (fun b => Sim.bind (h _ _) (Sim.bind (h _ _) (Sim.r7 _))) _ _)
      (Sim.bind (Sim.r7 _) (ih _)))

theorem newUnm_sim {F' F : ℕ → ℕ → Steps ℕ} (h : ∀ a b, Sim 7 (F' a b) (F a b)) (rs : List ℕ) :
    Sim 7 (newUnm F' rs) (newUnm F rs) := by
  induction rs with
  | nil => exact Sim.r7 _
  | cons r rs ih => exact Sim.bind (Sim.r7 _) (Sim.bind (h _ _) (Sim.bind (h _ _) (Sim.bind ih (Sim.r7 _))))

/-! ### The definitions of `TreeAlgDefs.lean` with the stepwise routines -/

def cellWinS (τ : ℕ) (ix : SIdx) (i j : ℕ) : Steps ℕ := do
  tick
  if i ≤ j then
    let v ← sQueryS ix i j
    return min v τ
  else return 0

theorem cellWin_sim (τ : ℕ) (ix : SIdx) (i j : ℕ) : Sim 7 (cellWinS τ ix i j) (cellWin τ ix i j) :=
  Sim.bind (Sim.r7 _) (Sim.ite (fun _ => Sim.bind (sQuery_sim _ _ _) (Sim.r7 _)) (fun _ => Sim.r7 _))

def mkRowsS (τ n : ℕ) (ix : SIdx) (pa : Array ℕ) : ℕ → List Pt → Steps KS
  | _, [] => do tick; return ⟨.nil, []⟩
  | j, p :: ps => do
    tick
    let S ← mkRowsS τ n ix pa (j + 1) ps
    let i ← TreeAlg.searchS (fun i => do
      let x ← cellWinS τ ix j i
      let y ← cellWinS τ ix (j + 1) i
      return decide (x ≤ y)) j pa.size
    let t ← moveX (n + 2) n (p.1 + 1) none (if i < pa.size then pa.getD i 0 + 1 else n + 1) S.pts
    let u ← if j = 0 then pure 0 else cellWinS τ ix 0 (j - 1)
    let v ← cellWinS τ ix 0 j
    return ⟨t, if u < v then (p.1 + 1) :: S.unm else S.unm⟩

theorem mkRows_sim (τ n : ℕ) (ix : SIdx) (pa : Array ℕ) (j : ℕ) (ps : List Pt) :
    Sim 7 (mkRowsS τ n ix pa j ps) (mkRows τ n ix pa j ps) := by
  induction ps generalizing j with
  | nil => exact Sim.r7 _
  | cons p ps ih =>
    have h := cellWin_sim τ ix
    unfold mkRowsS mkRows
    sim
    · exact ih _
    · refine searchS_sim (fun i => ?_) _ _
      sim <;> exact h _ _
    all_goals exact h _ _

def mkStoreS (τ n : ℕ) (L : List Pt) : Steps KS := do
  tick
  let m ← lenL L
  let D ← msortS posLe m L
  let vs ← mapL (fun p : Pt => some p.2) D
  let ix ← sBuildS vs
  let ps ← mapL Prod.fst D
  let pa ← toArrayL ps
  mkRowsS τ n ix pa 0 D

theorem mkStore_sim (τ n : ℕ) (L : List Pt) : Sim 7 (mkStoreS τ n L) (mkStore τ n L) :=
  Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (msort_sim _ _ _) (Sim.bind (Sim.r7 _) (Sim.bind (sBuild_sim _)
    (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (mkRows_sim _ _ _ _ _ _)))))))

def mkSideS (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) (cols : List (ℕ × ℕ)) : Steps KP.PIdx := do
  tick
  let m ← lenL cols
  let srt ← msortS fstLe m cols
  let rs ← mapL Prod.fst srt
  let ls ← mapL Prod.snd srt
  let ds ← locate n K Q 0 rs .nil
  pBuildS ls ds

theorem mkSide_sim (n K : ℕ) (Q : ℕ → ℕ → Steps ℕ) (cols : List (ℕ × ℕ)) :
    Sim 7 (mkSideS n K Q cols) (mkSide n K Q cols) :=
  Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (msort_sim _ _ _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _)
    (Sim.bind (Sim.r7 _) (pBuild_sim _ _ (by rw [locate_len]; simp)))))))

def newWinS (τ n k : ℕ) (I J : KP.PIdx) (old c u : KS) (a b : ℕ) : Steps ℕ := do
  tick
  if a < k ∧ k ≤ b then
    let x ← win n c a (k - 1)
    let y ← win n u (k - 1) b
    let e ← pQueryS I a b
    let f ← pQueryS J (n - b) (n - a)
    return min ((x : ℤ) + (y : ℤ) + max e f).toNat τ
  else win n old a b

theorem newWin_sim (τ n k : ℕ) (I J : KP.PIdx) (old c u : KS) (a b : ℕ) :
    Sim 7 (newWinS τ n k I J old c u a b) (newWin τ n k I J old c u a b) :=
  Sim.bind (Sim.r7 _) (Sim.ite (fun _ => Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (pQuery_sim _ _ _)
    (Sim.bind (pQuery_sim _ _ _) (Sim.r7 _))))) (fun _ => Sim.r7 _))

def nodeStepS (τ n k : ℕ) (old c u : KS) : Steps KS := do
  tick
  let cl ← colsLow n (k - 1) c
  let I ← mkSideS n (k - 1) (win n u) cl
  let cu ← colsUp n (k - 1) u
  let J ← mkSideS n (n - (k - 1)) (fun a b => win n c (n - b) (n - a)) cu
  let e ← crossX (n + 2) (k - 1) old.pts 1 n []
  let o ← getX k old.pts 1 n
  let rows ← mapL (fun e : ℕ × ℕ => (e.1, some e.2)) e
  let t ← newRows n k (newWinS τ n k I J old c u) ((k, o) :: rows) old.pts
  let ds ← mapL Prod.snd e
  let c1 ← appendL ds old.unm
  let c2 ← filterL (fun r => decide (r ≤ n ∧ r ≠ k)) (o.getD k :: c1)
  let un ← newUnm (newWinS τ n k I J old c u) (k :: c2)
  let m ← lenL un
  let srt ← msortS (fun x y => decide (x ≤ y)) m un
  return ⟨t, srt⟩

theorem nodeStep_sim (τ n k : ℕ) (old c u : KS) : Sim 7 (nodeStepS τ n k old c u) (nodeStep τ n k old c u) := by
  unfold nodeStepS nodeStep
  refine Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (mkSide_sim _ _ _ _) (Sim.bind (Sim.r7 _) (Sim.bind (mkSide_sim _ _ _ _)
    (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (newRows_sim _ _ (newWin_sim _ _ _ _ _ _ _ _) _ _)
    (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (newUnm_sim (newWin_sim _ _ _ _ _ _ _ _) _)
    (Sim.bind (Sim.r7 _) (Sim.bind (msort_sim _ _ _) (Sim.r7 _)))))))))))))))

def mkTS (τ n : ℕ) : ℕ → List Pt → Steps KT
  | 0, _ => do tick; return .leaf ⟨.nil, []⟩ none
  | fuel + 1, L => do
    tick
    let S ← mkStoreS τ n L
    let m ← lenL L
    let a ← takeL (m / 2) L
    let b ← dropL (m / 2) L
    match a, b with
    | p :: a', q :: b' =>
      let l ← mkTS τ n fuel (p :: a')
      let r ← mkTS τ n fuel (q :: b')
      return .node S m 0 (key q) l r
    | _, _ => return .leaf S L.head?

theorem mkT_sim (τ n fuel : ℕ) (L : List Pt) : Sim 7 (mkTS τ n fuel L) (mkT τ n fuel L) := by
  induction fuel generalizing L with
  | zero => exact Sim.r7 _
  | succ fuel ih =>
    unfold mkTS mkT
    refine Sim.bind (Sim.r7 _) (Sim.bind (mkStore_sim _ _ _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) ?_))))
    generalize (takeL ((lenL L).val / 2) L).val = a
    generalize (dropL ((lenL L).val / 2) L).val = b
    rcases a with _ | ⟨p, a⟩ <;> rcases b with _ | ⟨q, b⟩
    · exact Sim.r7 _
    · exact Sim.r7 _
    · exact Sim.r7 _
    · exact Sim.bind (ih _) (Sim.bind (ih _) (Sim.r7 _))

def remakeS (τ n : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) : Steps KT := do
  tick
  let L' ← editL κ o L
  let m ← lenL L'
  mkTS τ n m L'

theorem remake_sim (τ n : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) : Sim 7 (remakeS τ n κ o L) (remake τ n κ o L) :=
  Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (mkT_sim _ _ _ _)))

def phaseS (τ n x : ℕ) (κ : Key) (o : Option Pt) : KT → Steps KT
  | .leaf _ p => do tick; remakeS τ n κ o (consO p [])
  | .node S m c q l r => do
    tick
    if m < 4 * (c + 1) then
      let L ← flatT (.node S m c q l r) []
      remakeS τ n κ o L
    else if κ < q then
      let l' ← phaseS τ n x κ o l
      let S' ← nodeStepS τ n (x + 1) S l'.ker r.ker
      return .node S' m (c + 1) q l' r
    else
      let r' ← phaseS τ n x κ o r
      let S' ← nodeStepS τ n (x + 1) S l.ker r'.ker
      return .node S' m (c + 1) q l r'

theorem phase_sim (τ n x : ℕ) (κ : Key) (o : Option Pt) (T : KT) : Sim 7 (phaseS τ n x κ o T) (phase τ n x κ o T) := by
  induction T with
  | leaf S p => exact Sim.bind (Sim.r7 _) (remake_sim _ _ _ _ _)
  | node S m c q l r ihl ihr =>
    unfold phaseS phase
    exact Sim.bind (Sim.r7 _) (Sim.ite (fun _ => Sim.bind (Sim.r7 _) (remake_sim _ _ _ _ _)) (fun _ => Sim.ite
      (fun _ => Sim.bind ihl (Sim.bind (nodeStep_sim _ _ _ _ _ _) (Sim.r7 _)))
      (fun _ => Sim.bind ihr (Sim.bind (nodeStep_sim _ _ _ _ _ _) (Sim.r7 _)))))

def freshS (τ : ℕ) (A : Array (Option ℤ)) : Steps TreeCap := do
  tick
  let ps ← cellPts A 0 A.size
  let m ← lenL ps
  let L ← msortS keyLe m ps
  let t ← mkTS τ A.size m L
  return ⟨A, t, 0⟩

theorem fresh_sim (τ : ℕ) (A : Array (Option ℤ)) : Sim 7 (freshS τ A) (fresh τ A) :=
  Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (Sim.bind (msort_sim _ _ _) (Sim.bind (mkT_sim _ _ _ _) (Sim.r7 _)))))

/-- Preprocessing. -/
def tcBuildS (τ : ℕ) (a : Arr) : Steps TreeCap := do
  tick
  let A ← toArrayL a
  freshS τ A

theorem tcBuild_sim (τ : ℕ) (a : Arr) : Sim 7 (tcBuildS τ a) (tcBuild τ a) :=
  Sim.bind (Sim.r7 _) (Sim.bind (Sim.r7 _) (fresh_sim _ _))

/-- `A[x] := v`. -/
def tcAssignS (τ : ℕ) (S : TreeCap) (x : ℕ) (v : Option ℤ) : Steps TreeCap := do
  tick
  let old := S.arr.getD x none
  let A ← writeA S.arr x v
  if period τ A.size ≤ S.clock + 1 then freshS τ A
  else if x < A.size then
    let t ← match old with
      | some w => phaseS τ A.size x (key (x, w)) none S.tree
      | none => pure S.tree
    let t' ← match v with
      | some y => phaseS τ A.size x (key (x, y)) (some (x, y)) t
      | none => pure t
    return ⟨A, t', S.clock + 1⟩
  else return ⟨A, S.tree, S.clock + 1⟩

theorem tcAssign_sim (τ : ℕ) (S : TreeCap) (x : ℕ) (v : Option ℤ) : Sim 7 (tcAssignS τ S x v) (tcAssign τ S x v) := by
  unfold tcAssignS tcAssign
  sim
  · exact fresh_sim _ _
  · cases S.arr.getD x none <;> cases v <;> sim <;> exact phase_sim _ _ _ _ _ _

end RangeLIS.Charges
