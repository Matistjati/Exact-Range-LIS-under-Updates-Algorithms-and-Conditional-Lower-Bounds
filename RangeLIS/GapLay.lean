import RangeLIS.GapDefs
import RangeLIS.SqrtIndelEdit
import RangeLIS.InstanceRun

/-!
# The slots of `GapDefs.lean`: what the tree stores, building it, writing it

`elems` and `slots` are the elements and the cells of a tree, `Good s j t` the invariant for height `j`: right numbers, and at
most `2^i (s − i)` elements below a node of height `i`. `pot` is the potential for the amortised number of moves.
-/

namespace RangeLIS.Gap

open Steps SqrtIndel

def elems : Lay → List ℤ
  | .leaf _ xs => xs
  | .node _ l r => elems l ++ elems r

/-- The cells of a leaf. -/
def leafCells (k : ℕ) (xs : List ℤ) : Arr := xs.map some ++ List.replicate (k - xs.length) none

def slots (s : ℕ) : Lay → Arr
  | .leaf _ xs => leafCells s xs
  | .node _ l r => slots s l ++ slots s r

def Good (s : ℕ) : ℕ → Lay → Prop
  | 0, .leaf m xs => m = xs.length ∧ m ≤ s
  | j + 1, .node m l r => m = l.cnt + r.cnt ∧ m ≤ 2 ^ (j + 1) * (s - (j + 1)) ∧ Good s j l ∧ Good s j r
  | _, _ => False

/-- How much the nodes below the root have above an even distribution of a full parent. -/
def pot (s : ℕ) : ℕ → Lay → ℕ
  | j + 1, .node _ l r =>
    (l.cnt - 2 ^ j * (s - (j + 1))) + (r.cnt - 2 ^ j * (s - (j + 1))) + pot s j l + pot s j r
  | _, _ => 0

theorem Good.cap {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → t.cnt ≤ 2 ^ j * (s - j)
  | 0, .leaf m xs, h => by simpa [Lay.cnt] using h.2
  | j + 1, .node m l r, h => h.2.1
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

theorem Good.cnt_eq {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → t.cnt = (elems t).length
  | 0, .leaf m xs, h => h.1
  | j + 1, .node m l r, h => by
    rw [elems, List.length_append, ← h.2.2.1.cnt_eq, ← h.2.2.2.cnt_eq]; exact h.1
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

theorem length_leafCells {k : ℕ} {xs : List ℤ} (h : xs.length ≤ k) : (leafCells k xs).length = k := by
  simp [leafCells]; omega

theorem Good.length_slots {s : ℕ} : ∀ {j : ℕ} {t : Lay}, Good s j t → (slots s t).length = s * 2 ^ j
  | 0, .leaf m xs, h => by
    have := h.1 ▸ h.2
    simpa [slots] using length_leafCells this
  | j + 1, .node m l r, h => by
    rw [slots, List.length_append, h.2.2.1.length_slots, h.2.2.2.length_slots]; ring
  | 0, .node .., h => h.elim
  | j + 1, .leaf .., h => h.elim

theorem vals_append (a b : Arr) : vals (a ++ b) = vals a ++ vals b := List.filterMap_append

theorem vals_map_some (xs : List ℤ) : vals (xs.map some) = xs := by simp [vals]

theorem vals_replicate (k : ℕ) : vals (List.replicate k none) = [] := by simp [vals]

theorem vals_slots (s : ℕ) : ∀ t : Lay, vals (slots s t) = elems t
  | .leaf _ xs => by simp [slots, leafCells, vals_append, vals_map_some, vals_replicate, elems]
  | .node _ l r => by rw [slots, vals_append, vals_slots s l, vals_slots s r, elems]

/-! ### Building -/

theorem mkLay_spec {s : ℕ} : ∀ (j m : ℕ) (xs : List ℤ), m ≤ xs.length → m ≤ 2 ^ j * (s - j) →
    Good s j (mkLay j m xs).val.1 ∧ elems (mkLay j m xs).val.1 = xs.take m ∧ (mkLay j m xs).val.2 = xs.drop m ∧
      (mkLay j m xs).val.1.cnt = m ∧ pot s j (mkLay j m xs).val.1 = 0 ∧ (mkLay j m xs).cost + 1 ≤ 2 * m + 4 * 2 ^ j
  | 0, m, xs, h, h' => by
    simp only [mkLay, val_bind, val_pure, cost_bind, cost_tick, cost_pure, val_takeL, val_dropL, cost_takeL, cost_dropL]
    refine ⟨⟨by simp [h], by simpa using h'⟩, by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial, by first | rfl | trivial, by omega⟩
  | j + 1, m, xs, h, h' => by
    have hc : m - m / 2 ≤ 2 ^ j * (s - (j + 1)) := by
      have : 2 ^ (j + 1) * (s - (j + 1)) = 2 * (2 ^ j * (s - (j + 1))) := by ring
      omega
    have hc' : 2 ^ j * (s - (j + 1)) ≤ 2 ^ j * (s - j) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := mkLay_spec (s := s) j (m / 2) xs (by omega) (by omega)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := mkLay_spec (s := s) j (m - m / 2) (xs.drop (m / 2)) (by simp; omega) (by omega)
    simp only [mkLay, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a3]
    refine ⟨⟨by rw [a4, b4]; omega, h', a1, b1⟩, ?_, ?_, rfl, ?_, ?_⟩
    · rw [elems, a2, b2, ← List.take_add]; congr 1; omega
    · rw [b3, List.drop_drop]; congr 1; omega
    · simp only [pot, a4, b4, a5, b5]; omega
    · have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega

theorem flatLay_spec {s : ℕ} : ∀ {j : ℕ} {t : Lay} (acc : List ℤ), Good s j t →
    (flatLay t acc).val = elems t ++ acc ∧ (flatLay t acc).cost + 1 ≤ t.cnt + 3 * 2 ^ j
  | 0, .leaf m xs, acc, h => by
    simp only [flatLay, val_bind, cost_bind, cost_tick, val_appendL, cost_appendL, elems, Lay.cnt, h.1]
    exact ⟨trivial, by omega⟩
  | j + 1, .node m l r, acc, h => by
    obtain ⟨a1, a2⟩ := flatLay_spec acc h.2.2.2
    obtain ⟨b1, b2⟩ := flatLay_spec (elems r ++ acc) h.2.2.1
    simp only [flatLay, val_bind, cost_bind, cost_tick, a1, b1, elems, List.append_assoc, true_and]
    have h1 : (Lay.node m l r).cnt = l.cnt + r.cnt := h.1
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    omega
  | 0, .node .., _, h => h.elim
  | j + 1, .leaf .., _, h => h.elim

/-! ### Writing -/

/-- Write the cells `cs` from number `off` on. -/
def wr : ℕ → Arr → Moves
  | _, [] => []
  | off, c :: cs => (off, c) :: wr (off + 1) cs

@[simp] theorem length_wr (off : ℕ) (cs : Arr) : (wr off cs).length = cs.length := by
  induction cs generalizing off with
  | nil => rfl
  | cons c cs ih => simp [wr, ih]

theorem wr_append (off : ℕ) (a b : Arr) : wr off (a ++ b) = wr off a ++ wr (off + a.length) b := by
  induction a generalizing off with
  | nil => simp [wr]
  | cons c a ih => simp only [List.cons_append, wr, ih, List.length_cons]; congr 3; omega

theorem opsApply_wr (new : Arr) : ∀ (A old B : Arr), old.length = new.length →
    opsApply (A ++ old ++ B) (wr A.length new) = A ++ new ++ B := by
  induction new with
  | nil => intro A old B h; rw [List.length_eq_zero_iff.1 h]; rfl
  | cons c new ih =>
    intro A old B h
    cases old with
    | nil => simp at h
    | cons d old =>
      have h1 : opsApply (A ++ d :: old ++ B) (wr A.length (c :: new)) =
          opsApply ((A ++ [c]) ++ old ++ B) (wr (A ++ [c]).length new) := by
        simp [wr, opsApply]
      rw [h1, ih _ _ _ (by simpa using h)]; simp

theorem blankS_spec (off k : ℕ) (acc : Moves) :
    (blankS off k acc).val = wr off (List.replicate k none) ++ acc ∧ (blankS off k acc).cost = k + 1 := by
  induction k generalizing off with
  | zero => simp [blankS, wr]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (off + 1)
    simp only [blankS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2, List.replicate_succ, wr, List.cons_append,
      true_and]
    omega

theorem leafS_spec (xs : List ℤ) : ∀ (off k : ℕ) (acc : Moves), xs.length ≤ k →
    (leafS off k xs acc).val = wr off (leafCells k xs) ++ acc ∧ (leafS off k xs acc).cost = k + 2 := by
  induction xs with
  | nil =>
    intro off k acc _
    obtain ⟨h1, h2⟩ := blankS_spec off k acc
    simp only [leafS, val_bind, cost_bind, cost_tick, h1, h2, leafCells]
    exact ⟨by simp, by omega⟩
  | cons x xs ih =>
    intro off k acc h
    simp only [List.length_cons] at h
    obtain ⟨h1, h2⟩ := ih (off + 1) (k - 1) acc (by omega)
    simp only [leafS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    refine ⟨?_, by omega⟩
    have : k - 1 - xs.length = k - (xs.length + 1) := by omega
    simp [leafCells, wr, this]

theorem writeLay_spec {s : ℕ} : ∀ {j : ℕ} {t : Lay} (off : ℕ) (acc : Moves), Good s j t →
    (writeLay s (2 ^ j) off t acc).val = wr off (slots s t) ++ acc ∧
      (writeLay s (2 ^ j) off t acc).cost + 1 ≤ (s + 4) * 2 ^ j
  | 0, .leaf m xs, off, acc, h => by
    obtain ⟨h1, h2⟩ := leafS_spec xs off s acc (h.1 ▸ h.2)
    simp only [writeLay, val_bind, cost_bind, cost_tick, h1, h2, slots, true_and]
    omega
  | j + 1, .node m l r, off, acc, h => by
    have hw : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
    obtain ⟨a1, a2⟩ := writeLay_spec (off + s * 2 ^ j) acc h.2.2.2
    obtain ⟨b1, b2⟩ := writeLay_spec off (wr (off + s * 2 ^ j) (slots s r) ++ acc) h.2.2.1
    simp only [writeLay, val_bind, cost_bind, cost_tick, hw, a1, b1, slots, wr_append, h.2.2.1.length_slots,
      List.append_assoc, true_and]
    have : (s + 4) * 2 ^ (j + 1) = 2 * ((s + 4) * 2 ^ j) := by ring
    omega
  | 0, .node .., _, _, h => h.elim
  | j + 1, .leaf .., _, _, h => h.elim

theorem cellsLeaf_spec : ∀ (k : ℕ) (xs : List ℤ) (acc : Arr), xs.length ≤ k →
    (cellsLeaf k xs acc).val = leafCells k xs ++ acc ∧ (cellsLeaf k xs acc).cost = k + 1
  | 0, xs, acc, h => by
    have : xs = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [cellsLeaf, leafCells]
  | k + 1, [], acc, _ => by
    obtain ⟨h1, h2⟩ := cellsLeaf_spec k [] acc (by simp)
    simp only [cellsLeaf, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    exact ⟨by simp [leafCells, List.replicate_succ], by omega⟩
  | k + 1, x :: xs, acc, h => by
    obtain ⟨h1, h2⟩ := cellsLeaf_spec k xs acc (by simpa using h)
    simp only [cellsLeaf, val_bind, val_pure, cost_bind, cost_tick, cost_pure, h1, h2]
    exact ⟨by simp [leafCells], by omega⟩

theorem cellsLay_spec {s : ℕ} : ∀ {j : ℕ} {t : Lay} (acc : Arr), Good s j t →
    (cellsLay s t acc).val = slots s t ++ acc ∧ (cellsLay s t acc).cost + 1 ≤ (s + 3) * 2 ^ j
  | 0, .leaf m xs, acc, h => by
    obtain ⟨h1, h2⟩ := cellsLeaf_spec s xs acc (h.1 ▸ h.2)
    simp only [cellsLay, val_bind, cost_bind, cost_tick, h1, h2, slots, true_and]
    omega
  | j + 1, .node m l r, acc, h => by
    obtain ⟨a1, a2⟩ := cellsLay_spec acc h.2.2.2
    obtain ⟨b1, b2⟩ := cellsLay_spec (slots s r ++ acc) h.2.2.1
    simp only [cellsLay, val_bind, cost_bind, cost_tick, a1, b1, slots, List.append_assoc, true_and]
    have : (s + 3) * 2 ^ (j + 1) = 2 * ((s + 3) * 2 ^ j) := by ring
    omega
  | 0, .node .., _, h => h.elim
  | j + 1, .leaf .., _, h => h.elim

theorem powS_spec (H : ℕ) : (powS H).val = 2 ^ H ∧ (powS H).cost = H + 1 := by
  induction H with
  | zero => exact ⟨rfl, rfl⟩
  | succ H ih =>
    simp only [powS, val_bind, val_pure, cost_bind, cost_tick, cost_pure, ih.1, ih.2]
    exact ⟨by ring, by omega⟩

/-! ### Changing one part of the cells -/

/-- The assignments `ws` change the cells `S`, the first of which has number `off`, to `S'`. -/
def Turns (off : ℕ) (S S' : Arr) (ws : Moves) : Prop :=
  ∃ A old new B, S = A ++ old ++ B ∧ S' = A ++ new ++ B ∧ old.length = new.length ∧ ws = wr (off + A.length) new

theorem Turns.all {off : ℕ} {S S' : Arr} (h : S.length = S'.length) : Turns off S S' (wr off S') :=
  ⟨[], S, S', [], by simp, by simp, h, by simp⟩

theorem Turns.left {off : ℕ} {S S' : Arr} {ws : Moves} (h : Turns off S S' ws) (X : Arr) :
    Turns off (S ++ X) (S' ++ X) ws := by
  obtain ⟨A, o, n, B, rfl, rfl, h3, h4⟩ := h
  exact ⟨A, o, n, B ++ X, by simp, by simp, h3, h4⟩

theorem Turns.right {off : ℕ} {S S' : Arr} {ws : Moves} (X : Arr) (h : Turns (off + X.length) S S' ws) :
    Turns off (X ++ S) (X ++ S') ws := by
  obtain ⟨A, o, n, B, rfl, rfl, h3, h4⟩ := h
  exact ⟨X ++ A, o, n, B, by simp, by simp, h3, by rw [h4, List.length_append, Nat.add_assoc]⟩

theorem Turns.apply {S S' : Arr} {ws : Moves} (h : Turns 0 S S' ws) : opsApply S ws = S' := by
  obtain ⟨A, o, n, B, rfl, rfl, h3, rfl⟩ := h
  rw [Nat.zero_add]; exact opsApply_wr n A o B h3

end RangeLIS.Gap
