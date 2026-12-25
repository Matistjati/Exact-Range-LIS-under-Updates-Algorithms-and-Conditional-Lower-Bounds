import RangeLIS.Lower.Weighted

/-!
# Proof tools: the grid skeleton shared by the GJ embedding and the min gadget

Both gadgets list their weighted points in the same position order: left columns (an `a`
point, a column of chain points going up, a column of turn points going down), the centre
(toggles, going down), right columns (a column going up, an `a'` point). `GP` names the
points, `slab` lists those inside query `j`, `Before` is the position order, and
`pairwise_before_slab` says the list is in that order. No registry statement lives here.
-/

namespace RangeLIS.Lower

/-- Monotone facts about a product, with the product as an opaque atom for `omega`. -/
def gmul (a b : ℕ) : ℕ := a * b

theorem gmul_facts (a x y : ℕ) :
    (x ≤ y → gmul a x ≤ gmul a y) ∧ (x < y → gmul a x + a ≤ gmul a y) := by
  refine ⟨fun h => Nat.mul_le_mul_left a h, fun h => ?_⟩
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  simp only [gmul, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at *
  exact this

theorem gmul_succ (a x : ℕ) : gmul a (x + 1) = gmul a x + a := by simp [gmul, Nat.mul_add]
theorem gmul_zero (a : ℕ) : gmul a 0 = 0 := by simp [gmul]

/-- `tri k = 3·(1 + 2 + … + k)`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + 3 * (k + 1)

theorem tri_mono {k k' : ℕ} (h : k ≤ k') : tri k ≤ tri k' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans (by simp [tri])

/-- `k < k'` gives `tri k + 3k' ≤ tri k'`. -/
theorem tri_strict {k k' : ℕ} (h : k < k') : tri k + 3 * k' ≤ tri k' := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
  have := tri_mono (show k ≤ m by omega)
  simp only [tri]; omega

theorem tri_facts (k k' : ℕ) :
    (k ≤ k' → tri k ≤ tri k') ∧ (k < k' → tri k + 3 * k' ≤ tri k') :=
  ⟨tri_mono, tri_strict⟩

theorem tri_sq (k : ℕ) : tri k + tri (k + 1) = 3 * ((k + 1) * (k + 1)) := by
  induction k with
  | zero => simp [tri]
  | succ k ih => simp only [tri] at *; nlinarith

/-- Levels: `b·B + o` with `o < B` compare lexicographically. -/
theorem lvl_lt_iff {B b o b' o' : ℕ} (ho : o < B) (ho' : o' < B) :
    b * B + o < b' * B + o' ↔ b < b' ∨ (b = b' ∧ o < o') := by
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_trichotomy b b' with h1 | h1 | h1
    · exact hc (Or.inl h1)
    · subst h1; exact hc (Or.inr ⟨rfl, by omega⟩)
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h1)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
      omega
    · omega

theorem lvl_eq_iff {B b o b' o' : ℕ} (ho : o < B) (ho' : o' < B) :
    b * B + o = b' * B + o' ↔ b = b' ∧ o = o' := by
  constructor
  · intro h
    have h1 := (lvl_lt_iff (b := b) (b' := b') ho ho').not
    have h2 := (lvl_lt_iff (b := b') (b' := b) ho' ho).not
    omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- A cell of a block at level `y` below a cell of a block at level `y'` (width `W`, the
second block of weight `w' ≤ W`) forces `y < y'`, or `y = y'` with `2 ≤ w'`. -/
theorem lvlbase_lt {y y' W w' : ℕ} (hw : w' ≤ W)
    (h : ((y * W : ℕ) : ℤ) < ((y' * W : ℕ) : ℤ) + (w' : ℤ) - 1) :
    y < y' ∨ (y = y' ∧ 2 ≤ w') := by
  by_contra hc
  rcases Nat.lt_trichotomy y y' with h1 | h1 | h1
  · exact hc (Or.inl h1)
  · rw [h1] at h
    exact hc (Or.inr ⟨h1, by omega⟩)
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h1)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
    push_cast at h
    have h2 : ((y' * W + W : ℕ) : ℤ) ≤ ((y * W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2
    omega

/-- A block of weight `w ≤ W` at a lower level lies entirely below. -/
theorem lvlbase_le {y y' W w : ℕ} (hw : w ≤ W) (h : y < y') :
    ((y * W : ℕ) : ℤ) + (w : ℤ) ≤ ((y' * W : ℕ) : ℤ) := by
  have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this
  have h2 : ((y * W + W : ℕ) : ℤ) ≤ ((y' * W : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h2 ⊢
  omega

theorem toNat_le_one (x : Bool) : x.toNat ≤ 1 := by cases x <;> simp

theorem toNat_not (x : Bool) : (!x).toNat + x.toNat = 1 := by cases x <;> simp

theorem maxPlus_mono {m m' : ℕ} (h : m ≤ m') (row' v' : ℕ → Bool) :
    maxPlus m row' v' ≤ maxPlus m' row' v' :=
  maxPlus_le row' v' (fun i hi => le_maxPlus row' v' (lt_of_lt_of_le hi h))

theorem pairwise_range_iff {S : ℕ → ℕ → Prop} {n : ℕ} :
    (List.range n).Pairwise S ↔ ∀ i i', i < i' → i' < n → S i i' := by
  constructor
  · intro h i i' hii' hi'
    rw [List.pairwise_iff_getElem] at h
    have := h i i' (by simp; omega) (by simpa using hi') hii'
    simpa using this
  · intro h
    exact (List.pairwise_lt_range (n := n)).imp_of_mem
      (fun {a b} _ hb hab => h a b hab (List.mem_range.1 hb))

theorem pairwise_range'_iff {S : ℕ → ℕ → Prop} {s n : ℕ} :
    (List.range' s n).Pairwise S ↔ ∀ i i', s ≤ i → i < i' → i' < s + n → S i i' := by
  rw [List.range'_eq_map_range, List.pairwise_map, pairwise_range_iff]
  constructor
  · intro h i i' hs hii' hi'
    have := h (i - s) (i' - s) (by omega) (by omega)
    rwa [show s + (i - s) = i by omega, show s + (i' - s) = i' by omega] at this
  · intro h i i' hii' hi'
    exact h _ _ (by omega) (by omega) (by omega)

theorem range_split {j C : ℕ} (hj : j ≤ C) :
    List.range C = List.range j ++ List.range' j (C - j) := by
  rw [List.range_eq_range', List.range_eq_range']
  have := List.range'_append (s := 0) (m := j) (n := C - j) (step := 1)
  simp only [Nat.zero_add, Nat.one_mul] at this
  rw [this]; congr 1; omega

/-- The weighted points of a grid gadget. `l i j`/`t i j`: chain/turn point of row `i` in
left column `j`; `b i`, `b' i`: the two blocks of toggle `i`; `r i j`: row `i` of right
column `j`; `a j`, `a' j`: the end points below left column `j` / above right column `j`. -/
inductive GP where
  | a (j : ℕ)
  | l (i j : ℕ)
  | t (i j : ℕ)
  | b (i : ℕ)
  | b' (i : ℕ)
  | r (i j : ℕ)
  | a' (j : ℕ)
  deriving DecidableEq

namespace GP

def leftCol (R j : ℕ) : List GP :=
  [a j] ++ (List.range R).map (fun i => l i j) ++ (List.range R).reverse.map (fun i => t i j)

def mid (R : ℕ) : List GP := (List.range R).reverse.flatMap (fun i => [b i, b' i])

def rightCol (R j : ℕ) : List GP := (List.range R).map (fun i => r i j) ++ [a' j]

/-- The points inside query `j`: left columns `j … C−1`, the centre, right columns
`0 … C−1−j`. -/
def slab (R C j : ℕ) : List GP :=
  (List.range' j (C - j)).flatMap (leftCol R) ++ mid R ++ (List.range (C - j)).flatMap (rightCol R)

/-- Position key (compared lexicographically). -/
def ord (R C : ℕ) : GP → ℕ × ℕ × ℕ
  | a j => (j, 0, 0)
  | l i j => (j, 1, i)
  | t i j => (j, 2, R - i)
  | b i => (C, R - i, 0)
  | b' i => (C, R - i, 1)
  | r i j => (C + 1 + j, 0, i)
  | a' j => (C + 1 + j, 1, 0)

/-- `p` is before `q` in position order. -/
def Before (R C : ℕ) (p q : GP) : Prop :=
  (ord R C p).1 < (ord R C q).1 ∨ ((ord R C p).1 = (ord R C q).1 ∧
    ((ord R C p).2.1 < (ord R C q).2.1 ∨
      ((ord R C p).2.1 = (ord R C q).2.1 ∧ (ord R C p).2.2 < (ord R C q).2.2)))

/-- The index ranges of the points of `slab R C j`. -/
def Valid (R C j : ℕ) : GP → Prop
  | a c => j ≤ c ∧ c < C
  | l i c => i < R ∧ j ≤ c ∧ c < C
  | t i c => i < R ∧ j ≤ c ∧ c < C
  | b i => i < R
  | b' i => i < R
  | r i d => i < R ∧ d < C - j
  | a' d => d < C - j

theorem valid_of_mem {R C j : ℕ} {p : GP} (hp : p ∈ slab R C j) : Valid R C j p := by
  simp only [slab, leftCol, mid, rightCol, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_range', List.mem_reverse, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with (⟨c, ⟨k, hk, rfl⟩, (rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩⟩ |
    ⟨i, hi, rfl | rfl⟩) | ⟨d, hd, ⟨i, hi, rfl⟩ | rfl⟩ <;> simp only [Valid] <;> omega

theorem pairwise_before_slab (R C j : ℕ) : (slab R C j).Pairwise (Before R C) := by
  simp only [slab, leftCol, mid, rightCol, List.pairwise_append, List.pairwise_flatMap,
    List.pairwise_map, List.pairwise_reverse, pairwise_range_iff, pairwise_range'_iff,
    List.pairwise_cons, List.Pairwise.nil, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.forall_mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_range'_1, List.not_mem_nil, Before, ord, false_imp_iff, implies_true, and_true,
    true_and]
  repeat' (first | apply And.intro | intro _)
  all_goals omega

end GP

end RangeLIS.Lower
