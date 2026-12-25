import RangeLIS.TreeAlgTree

/-!
# The transposed kernel tree with stored points: its shape

The weight `wt` of a node is the number `m` of its cells when it was made plus the number `c` of phases through it
since; the weight of a leaf is 1. `Shape` bounds at every node the weights of its two parts by `⌈m/2⌉ + c`, their sum
by `m + c`, and `c` by `m/4`. A new tree has this shape (`mkT_shape`) and a phase keeps it (`phase_shape`): it adds at
most 1 to the weight of the part it goes through and 1 to `c`. So
* a tree has at most `wt` leaves (`leaves_le`);
* on every step down the weight falls by a factor `3/4`, and the depth is `O(log n)` (`depth_le`).
-/

namespace RangeLIS.TreeAlg

open Steps

/-! ### The logarithm -/

theorem lgn_ge_two (n : ℕ) : 2 ≤ lgn n := by
  have : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos Nat.one_lt_two (by omega)
  unfold lgn; omega

theorem lt_two_pow_lgn (n : ℕ) : n + 2 < 2 ^ lgn n := Nat.lt_pow_succ_log_self Nat.one_lt_two _

/-! ### Weights -/

/-- Cells when the node was made, and phases since; 1 for a leaf. -/
def wt : KT → ℕ
  | .leaf _ _ => 1
  | .node _ m c _ _ _ => m + c

/-- Cells when the root was made; 1 for a leaf. -/
def top : KT → ℕ
  | .leaf _ _ => 1
  | .node _ m _ _ _ _ => m

theorem wt_leaf (S : KS) (p : Option Pt) : wt (.leaf S p) = 1 := rfl
theorem wt_node (S : KS) (m c : ℕ) (q : Key) (l r : KT) : wt (.node S m c q l r) = m + c := rfl
theorem top_leaf (S : KS) (p : Option Pt) : top (.leaf S p) = 1 := rfl
theorem top_node (S : KS) (m c : ℕ) (q : Key) (l r : KT) : top (.node S m c q l r) = m := rfl

def leavesT : KT → ℕ
  | .leaf _ _ => 1
  | .node _ _ _ _ l r => leavesT l + leavesT r

def depthT : KT → ℕ
  | .leaf _ _ => 0
  | .node _ _ _ _ l r => max (depthT l) (depthT r) + 1

/-- The shape invariant. -/
def Shape : KT → Prop
  | .leaf _ _ => True
  | .node _ m c _ l r => 2 ≤ m ∧ 4 * c ≤ m ∧ wt l ≤ (m + 1) / 2 + c ∧ wt r ≤ (m + 1) / 2 + c ∧
      wt l + wt r ≤ m + c ∧ Shape l ∧ Shape r

theorem cells_le_leaves : ∀ t : KT, (cellsT t).length ≤ leavesT t
  | .leaf _ p => by cases p <;> simp [cellsT, leavesT]
  | .node _ _ _ _ l r => by
    have := cells_le_leaves l
    have := cells_le_leaves r
    simp only [cellsT, leavesT, List.length_append]; omega

theorem leaves_le : ∀ t : KT, Shape t → leavesT t ≤ wt t
  | .leaf _ _, _ => le_rfl
  | .node _ _ _ _ l r, h => by
    obtain ⟨-, -, -, -, h5, hl, hr⟩ := h
    have := leaves_le l hl
    have := leaves_le r hr
    simp only [leavesT, wt_node]; omega

theorem flatT_cost : ∀ (t : KT) (acc : List Pt), (flatT t acc).cost + 1 = 2 * leavesT t
  | .leaf _ none, _ => rfl
  | .leaf _ (some _), _ => rfl
  | .node _ _ _ _ l r, acc => by
    have h1 := flatT_cost r acc
    have h2 := flatT_cost l (flatT r acc).val
    simp only [flatT, cost_bind, cost_tick, leavesT]; omega

/-! ### A new tree, and a phase -/

theorem mkT_shape (τ n : ℕ) : ∀ (f : ℕ) (L : List Pt), L.length ≤ f →
    Shape (mkT τ n f L).val ∧ wt (mkT τ n f L).val = max 1 L.length ∧ top (mkT τ n f L).val = max 1 L.length
  | 0, L, hf => by
    have : L.length = 0 := by omega
    simp [mkT, Shape, wt_leaf, top_leaf, this]
  | f + 1, L, hf => by
    rcases Nat.lt_or_ge L.length 2 with h | h
    · rw [(mkT_leaf τ n f (by omega : L.length ≤ 1)).1]
      simp only [Shape, wt_leaf, top_leaf, true_and]; omega
    · obtain ⟨q, b, -, hv, -⟩ := mkT_node τ n f h
      have la : (L.take (L.length / 2)).length = L.length / 2 := by rw [List.length_take]; omega
      have lb : (L.drop (L.length / 2)).length = L.length - L.length / 2 := List.length_drop ..
      obtain ⟨a1, a2, -⟩ := mkT_shape τ n f (L.take (L.length / 2)) (by omega)
      obtain ⟨b1, b2, -⟩ := mkT_shape τ n f (L.drop (L.length / 2)) (by omega)
      rw [la] at a2
      rw [lb] at b2
      rw [hv]
      simp only [Shape, wt_node, top_node]
      exact ⟨⟨h, by omega, by omega, by omega, by omega, a1, b1⟩, by omega, by omega⟩

theorem remake_shape (τ n : ℕ) (κ : Key) (o : Option Pt) (L : List Pt) :
    Shape (remake τ n κ o L).val ∧ wt (remake τ n κ o L).val = max 1 (ed κ o L).length ∧
      top (remake τ n κ o L).val = max 1 (ed κ o L).length := by
  simp only [remake, val_bind, val_lenL]
  exact mkT_shape τ n _ _ le_rfl

/-- **A phase keeps the shape**, and adds at most 1 to the weight. -/
theorem phase_shape (τ n x : ℕ) (κ : Key) (o : Option Pt) : ∀ t : KT, Shape t →
    Shape (phase τ n x κ o t).val ∧ wt (phase τ n x κ o t).val ≤ wt t + 1 ∧
      top (phase τ n x κ o t).val ≤ max (top t) (ed κ o (cellsT t)).length
  | .leaf S p, _ => by
    simp only [phase, val_bind, consO_eq, List.append_nil]
    obtain ⟨h1, h2, h3⟩ := remake_shape τ n κ o p.toList
    have := ed_length κ o p.toList
    have : p.toList.length ≤ 1 := by cases p <;> simp
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]; simp only [wt_leaf]; omega
    · rw [h3]; exact le_rfl
  | .node S m c q l r, hs => by
    have hc := (cells_le_leaves _).trans (leaves_le _ hs)
    obtain ⟨g1, g2, g3, g4, g5, hl, hr⟩ := hs
    simp only [phase, val_bind, val_ite, val_pure, flatT_val, List.append_nil]
    split_ifs with h1 h2
    · obtain ⟨r1, r2, r3⟩ := remake_shape τ n κ o (cellsT (.node S m c q l r))
      have := ed_length κ o (cellsT (.node S m c q l r))
      refine ⟨r1, by rw [r2]; simp only [wt_node] at hc ⊢; omega, ?_⟩
      rw [r3]; simp only [top_node]; omega
    · obtain ⟨i1, i2, -⟩ := phase_shape τ n x κ o l hl
      simp only [Shape, wt_node, top_node]
      exact ⟨⟨g1, by omega, by omega, by omega, by omega, i1, hr⟩, by omega, le_max_left _ _⟩
    · obtain ⟨i1, i2, -⟩ := phase_shape τ n x κ o r hr
      simp only [Shape, wt_node, top_node]
      exact ⟨⟨g1, by omega, by omega, by omega, by omega, hl, i1⟩, by omega, le_max_left _ _⟩

/-! ### Depth -/

theorem wt_pos : ∀ t : KT, Shape t → 1 ≤ wt t
  | .leaf _ _, _ => le_rfl
  | .node _ _ _ _ _ _, h => by have := h.1; simp only [wt_node]; omega

theorem pow_depth : ∀ t : KT, Shape t → 4 ^ depthT t ≤ 3 ^ depthT t * wt t
  | .leaf _ _, _ => by simp [depthT, wt_leaf]
  | .node S m c q l r, h => by
    obtain ⟨h1, h2, h3, h4, -, hl, hr⟩ := h
    have il := pow_depth l hl
    have ir := pow_depth r hr
    have key : ∀ d w : ℕ, 4 ^ d ≤ 3 ^ d * w → w ≤ (m + 1) / 2 + c → 4 ^ (d + 1) ≤ 3 ^ (d + 1) * (m + c) := by
      intro d w h5 h6
      have h7 : 4 * w ≤ 3 * (m + c) := by omega
      calc 4 ^ (d + 1) = 4 * 4 ^ d := by ring
        _ ≤ 4 * (3 ^ d * w) := Nat.mul_le_mul_left _ h5
        _ = 3 ^ d * (4 * w) := by ring
        _ ≤ 3 ^ d * (3 * (m + c)) := Nat.mul_le_mul_left _ h7
        _ = 3 ^ (d + 1) * (m + c) := by ring
    simp only [depthT, wt_node]
    rcases le_total (depthT l) (depthT r) with h5 | h5
    · rw [max_eq_right h5]; exact key _ _ ir h4
    · rw [max_eq_left h5]; exact key _ _ il h3

theorem depth_lt {d w k : ℕ} (h : 4 ^ d ≤ 3 ^ d * w) (hw : w < 2 ^ k) : d < 3 * k := by
  by_contra hc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hc)
  have h1 : 3 ^ (3 * k) * 2 ^ k ≤ 4 ^ (3 * k) := by
    rw [pow_mul, pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : 3 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by norm_num) _
  have h3 : 3 ^ (3 * k + e) * w < 3 ^ (3 * k + e) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hw (by positivity)
  have h4 : 3 ^ (3 * k + e) * 2 ^ k ≤ 4 ^ (3 * k + e) := by
    calc 3 ^ (3 * k + e) * 2 ^ k = 3 ^ (3 * k) * 2 ^ k * 3 ^ e := by ring
      _ ≤ 4 ^ (3 * k) * 4 ^ e := Nat.mul_le_mul h1 h2
      _ = 4 ^ (3 * k + e) := by ring
  omega

theorem wt_le_top : ∀ t : KT, Shape t → 4 * wt t ≤ 5 * top t
  | .leaf _ _, _ => by simp [wt_leaf, top_leaf]
  | .node _ _ _ _ _ _, h => by have := h.2.1; simp only [wt_node, top_node]; omega

/-- **The depth is `O(log n)`.** -/
theorem depth_le {n : ℕ} {t : KT} (h : Shape t) (ht : top t ≤ n + 1) : depthT t + 1 ≤ 5 * lgn n := by
  have h1 := wt_le_top t h
  have h2 := lt_two_pow_lgn n
  have h3 : wt t < 2 ^ (lgn n + 1) := by rw [pow_succ]; omega
  have h4 := depth_lt (pow_depth t h) h3
  have := lgn_ge_two n
  omega

end RangeLIS.TreeAlg
