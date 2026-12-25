import RangeLIS.Lower.MinBProof

/-!
# Min gadget, upper bound: the potential of `HANDOFF_lower.md` §5.2

`Φ p` bounds the weight of every chain of the slab of query `j` ending at `p`
(`ω = Q − j`, `M₀ = M[j]`, `K = minK + max_i (M₀[i] + v_i)`; `gl i c = gL ω i (c−j)` and
`gr i d = gL ω (T−1−i) (ω−1−d)` are the sums `g`, `gR` of §5.2, see `MinBSums.lean`):

| `p` | `Φ p` |
|---|---|
| `a_c` | `1` |
| `l i c` | `1 + 3·gl i c + [c ≠ j]·M₀[i]` |
| `t i c` | `1 + 3·gl i j + M₀[i]` if `c = j`, else `3·gl i c` |
| `b i`, `b' i` | `2 + 3ω(i+1) + M₀[i]` if `v_i`, else `1` |
| `r i d` | `K − 1 − 3·gr i d + 3·min(d+1, T−i)` |
| `a' d` | `K` |

Products are kept opaque (`gmul`); `min_rel` checks `Φ p + w q ≤ Φ q` for every pair `p`
before `q` with `p` below `q` by cases on the 49 pairs of point kinds (`rel_a` … `rel_a2`,
one lemma per kind of `p`), from the facts `SF` (one point, by kind), `PF` (two left or two
right points) and `RowF` (two rows), proved from `facts1`, `factsPair` and `MinBSums.lean`.
-/

namespace RangeLIS.Lower.MinB
open RangeLIS.Lower GP

/-- `g` of §5.2 at row `i`, column `c` (left side). -/
def gl (Q j i c : ℕ) : ℕ := gL (Q - j) i (c - j)

/-- `gR` of §5.2 at row `i`, column `d` (right side). -/
def gr (Q T j i d : ℕ) : ℕ := gL (Q - j) (T - 1 - i) (Q - j - 1 - d)

/-- The potential (see the table above). -/
def Φ (Q T : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (j : ℕ) : GP → ℤ
  | a _ => 1
  | l i c => 1 + 3 * (gl Q j i c : ℤ) + (if c = j then 0 else ((M j i).toNat : ℤ))
  | t i c => if c = j then 1 + 3 * (gl Q j i c : ℤ) + ((M j i).toNat : ℤ)
      else 3 * (gl Q j i c : ℤ)
  | b i => if v i then 2 + 3 * (gmul (Q - j) (i + 1) : ℤ) + ((M j i).toNat : ℤ) else 1
  | b' i => if v i then 2 + 3 * (gmul (Q - j) (i + 1) : ℤ) + ((M j i).toNat : ℤ) else 1
  | r i d => (minK Q T j : ℤ) + (maxPlus T (M j) v : ℤ) - 1 - 3 * (gr Q T j i d : ℤ) +
      3 * ((min (d + 1) (T - i) : ℕ) : ℤ)
  | a' _ => (minK Q T j : ℤ) + (maxPlus T (M j) v : ℤ)

/-- row index of a point (0 for the end points) -/
def row : GP → ℕ
  | a _ => 0
  | l i _ => i
  | t i _ => i
  | b i => i
  | b' i => i
  | r i _ => i
  | a' _ => 0

/-- column index of a point (0 for the toggles) -/
def col : GP → ℕ
  | a c => c
  | l _ c => c
  | t _ c => c
  | b _ => 0
  | b' _ => 0
  | r _ d => d
  | a' d => d

/-- Turns a Boolean test into an arithmetic one, so that `split_ifs` feeds `omega`. -/
theorem ite_toNat {α : Type} (x : Bool) (p q : α) :
    (if x = true then p else q) = (if x.toNat = 1 then p else q) := by
  cases x <;> simp

variable {Q T S : ℕ} {M : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

theorem minK_eq : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1) := by
  simp only [minK, gmul, Nat.mul_assoc]

/-- The facts about one point (row `x`, column `c`) that a case may need. -/
def Facts1 (Q T j : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (x c : ℕ) : Prop :=
  (x < T → j ≤ c → c < Q → min (Q - c) (x + 1) ≤ gl Q j x c) ∧
  (x < T → j < c → c < Q → min (Q - c) (x + 1) + 1 ≤ gl Q j x c) ∧
  (x < T → j ≤ c → c < Q → gl Q j x c ≤ gmul (Q - j) (x + 1)) ∧
  (x < T → c < Q - j → min (c + 1) (T - x) ≤ gr Q T j x c) ∧
  (x < T → c < Q - j → gr Q T j x c ≤ gmul (Q - j) (T - x)) ∧
  (x < T → gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (T + 1)) ∧
  (x < T → gmul (Q - j) (x + 1) + gmul (Q - j) (T - x) ≤ gmul (Q - j) (T + 1)) ∧
  (x < T → (M j x).toNat + (v x).toNat ≤ maxPlus T (M j) v) ∧
  (M j x).toNat ≤ 1 ∧ (M c x).toNat ≤ 1 ∧ (v x).toNat ≤ 1

theorem gmul_add_le {ω x y z : ℕ} (h : x + y ≤ z) : gmul ω x + gmul ω y ≤ gmul ω z := by
  simp only [gmul, ← Nat.mul_add]; exact Nat.mul_le_mul_left ω h

theorem facts1 (hj : j < Q) (x c : ℕ) : Facts1 Q T j M v x c := by
  have hω : 1 ≤ Q - j := by omega
  refine ⟨fun hx h1 h2 => ?_, fun hx h1 h2 => ?_, fun hx h1 h2 => ?_, fun hx h1 => ?_,
    fun hx h1 => ?_, fun hx => ?_, fun hx => gmul_add_le (by omega), fun hx => le_maxPlus _ _ hx,
    toNat_le_one _, toNat_le_one _, toNat_le_one _⟩
  · have := (gL_ge (Q - j) x (c - j) hω).1
    rwa [show Q - j - (c - j) = Q - c by omega] at this
  · have := (gL_ge (Q - j) x (c - j) hω).2 (by omega)
    rwa [show Q - j - (c - j) = Q - c by omega] at this
  · exact gL_le_top _ _ _ hω (by omega)
  · have := (gL_ge (Q - j) (T - 1 - x) (Q - j - 1 - c) hω).1
    rwa [show Q - j - (Q - j - 1 - c) = c + 1 by omega,
      show T - 1 - x + 1 = T - x by omega] at this
  · have := gL_le_top (Q - j) (T - 1 - x) (Q - j - 1 - c) hω (by omega)
    rwa [show T - 1 - x + 1 = T - x by omega] at this
  · have := gmul_add_le (ω := Q - j) (x := x + 1) (y := 1) (z := T + 1) (by omega)
    simp only [gmul, Nat.mul_one] at this ⊢; omega

/-- The facts relating two points (rows `x`, `y`, columns `c`, `c'`). -/
def FactsPair (Q T j : ℕ) (x c y c' : ℕ) : Prop :=
  (x < y → y < T → j ≤ c → c ≤ c' → c' < Q →
    gl Q j x c + min (Q - c') (y + 1) + (c' - j) ≤ gl Q j y c') ∧
  (x = y → x < T → j ≤ c → c < c' → c' < Q → gl Q j x c + min (Q - c') (y + 1) ≤ gl Q j y c') ∧
  (x < y → y < T → c ≤ c' → c' < Q - j → gr Q T j y c' + min (c + 1) (T - x) ≤ gr Q T j x c) ∧
  (x = y → x < T → c < c' → c' < Q - j → gr Q T j y c' + min (c + 1) (T - x) ≤ gr Q T j x c) ∧
  (x ≤ y → y < T → gmul (Q - j) (x + 1) + gmul (Q - j) (T - y) ≤ gmul (Q - j) (T + 1)) ∧
  (x < y → gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (y + 1))

theorem factsPair (x c y c' : ℕ) : FactsPair Q T j x c y c' := by
  refine ⟨fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 h5 => ?_, fun h1 h2 h3 h4 => ?_,
    fun h1 h2 h3 h4 => ?_, fun h1 h2 => gmul_add_le (by omega),
    fun h => (gmul_facts _ _ _).2 (by omega)⟩
  · have := gL_pair_row (ω := Q - j) h1 (show c - j ≤ c' - j by omega) (show c' - j < Q - j by omega)
    rwa [show Q - j - (c' - j) = Q - c' by omega] at this
  · subst h1
    have := gL_pair_col (ω := Q - j) (i := x) (show c - j < c' - j by omega)
    rwa [show Q - j - (c' - j) = Q - c' by omega] at this
  · have := gL_pair_row (ω := Q - j) (show T - 1 - y < T - 1 - x by omega)
      (show Q - j - 1 - c' ≤ Q - j - 1 - c by omega) (show Q - j - 1 - c < Q - j by omega)
    rw [show Q - j - (Q - j - 1 - c) = c + 1 by omega,
      show T - 1 - x + 1 = T - x by omega] at this
    simp only [gr]; omega
  · subst h1
    have := gL_pair_col (ω := Q - j) (i := T - 1 - x)
      (show Q - j - 1 - c' < Q - j - 1 - c by omega)
    rw [show Q - j - (Q - j - 1 - c) = c + 1 by omega,
      show T - 1 - x + 1 = T - x by omega] at this
    simp only [gr]; omega

/-! ### Facts per point kind, with the validity premises discharged

Giving `omega` only premise-free facts (plus four implications whose premises are the
relation between the two points) keeps the case analysis small. -/

/-- The facts about one point, by kind. -/
def SF (Q T j : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) : GP → Prop
  | a _ => True
  | l x c => min (Q - c) (x + 1) ≤ gl Q j x c ∧ (j < c → min (Q - c) (x + 1) + 1 ≤ gl Q j x c) ∧
      gl Q j x c ≤ gmul (Q - j) (x + 1) ∧ gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (T + 1) ∧
      (M j x).toNat + (v x).toNat ≤ maxPlus T (M j) v ∧ (M j x).toNat ≤ 1
  | t x c => min (Q - c) (x + 1) ≤ gl Q j x c ∧ (j < c → min (Q - c) (x + 1) + 1 ≤ gl Q j x c) ∧
      gl Q j x c ≤ gmul (Q - j) (x + 1) ∧ gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (T + 1) ∧
      (M j x).toNat + (v x).toNat ≤ maxPlus T (M j) v ∧ (M j x).toNat ≤ 1 ∧ (M c x).toNat ≤ 1
  | b x => gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (T + 1) ∧
      (M j x).toNat + (v x).toNat ≤ maxPlus T (M j) v ∧ (M j x).toNat ≤ 1 ∧ (v x).toNat ≤ 1
  | b' x => gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (T + 1) ∧
      (M j x).toNat + (v x).toNat ≤ maxPlus T (M j) v ∧ (M j x).toNat ≤ 1 ∧ (v x).toNat ≤ 1
  | r x d => min (d + 1) (T - x) ≤ gr Q T j x d ∧ gr Q T j x d ≤ gmul (Q - j) (T - x) ∧
      gmul (Q - j) (T - x) ≤ gmul (Q - j) (T + 1)
  | a' _ => True

theorem sf (hj : j < Q) {p : GP} (hp : Valid T Q j p) : SF Q T j M v p := by
  cases p with
  | a c => trivial
  | l x c =>
    obtain ⟨hx, hc, hc'⟩ := hp
    obtain ⟨f1, f2, f3, -, -, f6, -, f8, f9, -, -⟩ := facts1 (T := T) (M := M) (v := v) hj x c
    exact ⟨f1 hx hc hc', fun h => f2 hx h hc', f3 hx hc hc', f6 hx, f8 hx, f9⟩
  | t x c =>
    obtain ⟨hx, hc, hc'⟩ := hp
    obtain ⟨f1, f2, f3, -, -, f6, -, f8, f9, f10, -⟩ := facts1 (T := T) (M := M) (v := v) hj x c
    exact ⟨f1 hx hc hc', fun h => f2 hx h hc', f3 hx hc hc', f6 hx, f8 hx, f9, f10⟩
  | b x =>
    obtain ⟨-, -, -, -, -, f6, -, f8, f9, -, f11⟩ := facts1 (T := T) (M := M) (v := v) hj x 0
    exact ⟨f6 hp, f8 hp, f9, f11⟩
  | b' x =>
    obtain ⟨-, -, -, -, -, f6, -, f8, f9, -, f11⟩ := facts1 (T := T) (M := M) (v := v) hj x 0
    exact ⟨f6 hp, f8 hp, f9, f11⟩
  | r x d =>
    obtain ⟨hx, hd⟩ := hp
    obtain ⟨-, -, -, f4, f5, -, f7, -, -, -, -⟩ := facts1 (T := T) (M := M) (v := v) hj x d
    exact ⟨f4 hx hd, f5 hx hd, by have := f7 hx; omega⟩
  | a' d => trivial

/-- Two left points. -/
def LLF (Q j x c y c' : ℕ) : Prop :=
  (x < y → c ≤ c' → gl Q j x c + min (Q - c') (y + 1) + (c' - j) ≤ gl Q j y c') ∧
  (x = y → c < c' → gl Q j x c + min (Q - c') (y + 1) ≤ gl Q j y c')

/-- Two right points. -/
def RRF (Q T j x d y d' : ℕ) : Prop :=
  (x < y → d ≤ d' → gr Q T j y d' + min (d + 1) (T - x) ≤ gr Q T j x d) ∧
  (x = y → d < d' → gr Q T j y d' + min (d + 1) (T - x) ≤ gr Q T j x d)

/-- Two rows. -/
def RowF (Q T j x y : ℕ) : Prop :=
  (x ≤ y → gmul (Q - j) (x + 1) + gmul (Q - j) (T - y) ≤ gmul (Q - j) (T + 1)) ∧
  (x < y → gmul (Q - j) (x + 1) + (Q - j) ≤ gmul (Q - j) (y + 1))

/-- The facts about two points, by kinds. -/
def PF (Q T j : ℕ) : GP → GP → Prop
  | l x c, l y c' => LLF Q j x c y c'
  | l x c, t y c' => LLF Q j x c y c'
  | t x c, l y c' => LLF Q j x c y c'
  | t x c, t y c' => LLF Q j x c y c'
  | r x d, r y d' => RRF Q T j x d y d'
  | _, _ => True

theorem llf {x c y c' : ℕ} (hy : y < T) (hc : j ≤ c) (hc' : c' < Q) : LLF Q j x c y c' := by
  obtain ⟨f1, f2, -, -, -, -⟩ := factsPair (Q := Q) (T := T) (j := j) x c y c'
  exact ⟨fun h1 h2 => f1 h1 hy hc h2 hc', fun h1 h2 => f2 h1 (by omega) hc h2 hc'⟩

theorem rrf {x d y d' : ℕ} (hy : y < T) (hd' : d' < Q - j) : RRF Q T j x d y d' := by
  obtain ⟨-, -, f3, f4, -, -⟩ := factsPair (Q := Q) (T := T) (j := j) x d y d'
  exact ⟨fun h1 h2 => f3 h1 hy h2 hd', fun h1 h2 => f4 h1 (by omega) h2 hd'⟩

theorem pf {p q : GP} (hp : Valid T Q j p) (hq : Valid T Q j q) : PF Q T j p q := by
  cases p <;> cases q <;> simp only [PF, Valid] at hp hq ⊢ <;>
    first
      | trivial
      | (refine llf (T := T) ?_ ?_ ?_ <;> omega)
      | (refine rrf ?_ ?_ <;> omega)

theorem rowf (hT : 0 < T) {p q : GP} (hq : Valid T Q j q) : RowF Q T j (row p) (row q) := by
  have hy : row q < T := by cases q <;> simp only [row, Valid] at hq ⊢ <;> omega
  obtain ⟨-, -, -, -, f5, f6⟩ := factsPair (Q := Q) (T := T) (j := j) (row p) 0 (row q) 0
  exact ⟨fun h => f5 h hy, f6⟩

-- The case analysis of `min_rel`, for a fixed kind `P` of `p`: all kinds of `q`, split by the
-- order of the two rows (so that equal rows are one variable for `omega`).
set_option hygiene false in
macro "min_rel_tac" P:term : tactic => `(tactic| (
  revert hf
  rcases Nat.lt_trichotomy (row $P) (row q) with hr | hr | hr <;>
  cases q <;> simp only [Valid, Before, ord, blk, off, wt, Φ, row, col, ite_toNat, true_and,
    and_true, false_and, and_false, or_false, false_or, lt_self_iff_false] at hr hp hq hb h ⊢ <;>
  (try subst hr) <;>
  first
    | (exfalso; omega)
    | (intro hf; simp only [SF, PF, LLF, RRF, RowF, row, true_implies, lt_self_iff_false,
        false_implies, le_refl, true_and, and_true] at hf; (try split_ifs at *) <;>
        (try subst_vars) <;> omega)))

set_option maxHeartbeats 4000000 in
theorem rel_a {c : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (a c))
    (hq : Valid T Q j q) (hb : Before T Q (a c) q)
    (h : blk T v (a c) < blk T v q ∨ (blk T v (a c) = blk T v q ∧
      (off Q (a c) < off Q q ∨ (off Q (a c) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (a c) ∧ SF Q T j M v q ∧ PF Q T j (a c) q ∧ RowF Q T j (row (a c)) (row q)) :
    Φ Q T M v j (a c) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (a c)

set_option maxHeartbeats 4000000 in
theorem rel_l {i c : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (l i c))
    (hq : Valid T Q j q) (hb : Before T Q (l i c) q)
    (h : blk T v (l i c) < blk T v q ∨ (blk T v (l i c) = blk T v q ∧
      (off Q (l i c) < off Q q ∨ (off Q (l i c) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (l i c) ∧ SF Q T j M v q ∧ PF Q T j (l i c) q ∧ RowF Q T j (row (l i c)) (row q)) :
    Φ Q T M v j (l i c) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (l i c)

set_option maxHeartbeats 4000000 in
theorem rel_t {i c : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (t i c))
    (hq : Valid T Q j q) (hb : Before T Q (t i c) q)
    (h : blk T v (t i c) < blk T v q ∨ (blk T v (t i c) = blk T v q ∧
      (off Q (t i c) < off Q q ∨ (off Q (t i c) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (t i c) ∧ SF Q T j M v q ∧ PF Q T j (t i c) q ∧ RowF Q T j (row (t i c)) (row q)) :
    Φ Q T M v j (t i c) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (t i c)

set_option maxHeartbeats 4000000 in
theorem rel_b {i : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (b i))
    (hq : Valid T Q j q) (hb : Before T Q (b i) q)
    (h : blk T v (b i) < blk T v q ∨ (blk T v (b i) = blk T v q ∧
      (off Q (b i) < off Q q ∨ (off Q (b i) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (b i) ∧ SF Q T j M v q ∧ PF Q T j (b i) q ∧ RowF Q T j (row (b i)) (row q)) :
    Φ Q T M v j (b i) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (b i)

set_option maxHeartbeats 4000000 in
theorem rel_b2 {i : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (b' i))
    (hq : Valid T Q j q) (hb : Before T Q (b' i) q)
    (h : blk T v (b' i) < blk T v q ∨ (blk T v (b' i) = blk T v q ∧
      (off Q (b' i) < off Q q ∨ (off Q (b' i) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (b' i) ∧ SF Q T j M v q ∧ PF Q T j (b' i) q ∧ RowF Q T j (row (b' i)) (row q)) :
    Φ Q T M v j (b' i) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (b' i)

set_option maxHeartbeats 4000000 in
theorem rel_r {i d : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (r i d))
    (hq : Valid T Q j q) (hb : Before T Q (r i d) q)
    (h : blk T v (r i d) < blk T v q ∨ (blk T v (r i d) = blk T v q ∧
      (off Q (r i d) < off Q q ∨ (off Q (r i d) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (r i d) ∧ SF Q T j M v q ∧ PF Q T j (r i d) q ∧ RowF Q T j (row (r i d)) (row q)) :
    Φ Q T M v j (r i d) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (r i d)

set_option maxHeartbeats 4000000 in
theorem rel_a2 {d : ℕ} (hj : j < Q) (q : GP) (hp : Valid T Q j (a' d))
    (hq : Valid T Q j q) (hb : Before T Q (a' d) q)
    (h : blk T v (a' d) < blk T v q ∨ (blk T v (a' d) = blk T v q ∧
      (off Q (a' d) < off Q q ∨ (off Q (a' d) = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v (a' d) ∧ SF Q T j M v q ∧ PF Q T j (a' d) q ∧ RowF Q T j (row (a' d)) (row q)) :
    Φ Q T M v j (a' d) + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  min_rel_tac (a' d)

theorem min_rel_core (hj : j < Q) (p q : GP) (hp : Valid T Q j p)
    (hq : Valid T Q j q) (hb : Before T Q p q)
    (h : blk T v p < blk T v q ∨ (blk T v p = blk T v q ∧
      (off Q p < off Q q ∨ (off Q p = off Q q ∧ 2 ≤ wt Q T M q))))
    (hK : minK Q T j = 2 + 3 * gmul (Q - j) (T + 1))
    (hf : SF Q T j M v p ∧ SF Q T j M v q ∧ PF Q T j p q ∧ RowF Q T j (row p) (row q)) :
    Φ Q T M v j p + (wt Q T M q : ℤ) ≤ Φ Q T M v j q := by
  cases p
  · exact rel_a hj q hp hq hb h hK hf
  · exact rel_l hj q hp hq hb h hK hf
  · exact rel_t hj q hp hq hb h hK hf
  · exact rel_b hj q hp hq hb h hK hf
  · exact rel_b2 hj q hp hq hb h hK hf
  · exact rel_r hj q hp hq hb h hK hf
  · exact rel_a2 hj q hp hq hb h hK hf

/-- **The potential inequality.** -/
theorem min_rel (hT : 0 < T) (hj : j < Q) (p q : GP) (hp : Valid T Q j p) (hq : Valid T Q j q)
    (hb : Before T Q p q)
    (h : blk T v p < blk T v q ∨ (blk T v p = blk T v q ∧
      (off Q p < off Q q ∨ (off Q p = off Q q ∧ 2 ≤ wt Q T M q)))) :
    Φ Q T M v j p + (wt Q T M q : ℤ) ≤ Φ Q T M v j q :=
  min_rel_core hj p q hp hq hb h minK_eq ⟨sf hj hp, sf hj hq, pf hp hq, rowf hT hq⟩

/-- `w p ≤ Φ p ≤ K` on the slab. -/
theorem min_bounds (hj : j < Q) (p : GP) (hp : Valid T Q j p) :
    (wt Q T M p : ℤ) ≤ Φ Q T M v j p ∧
      Φ Q T M v j p ≤ (minK Q T j : ℤ) + (maxPlus T (M j) v : ℤ) := by
  have hK := minK_eq (Q := Q) (T := T) (j := j)
  have hf := sf (M := M) (v := v) hj hp
  revert hf
  cases p <;> simp only [Valid, wt, Φ, SF, ite_toNat] at * <;>
    (intro hf; (try split_ifs) <;> (try subst_vars) <;> omega)

/-- **Upper bound.** -/
theorem min_upper (hT : 0 < T) (hj : j < Q) (hS : 3 * min Q T + 1 ≤ S) :
    (lis (expand (base Q T S v) (wt Q T M) (slab T Q j)) : ℤ) ≤
      (minK Q T j : ℤ) + (maxPlus T (M j) v : ℤ) := by
  refine lis_expand_le _ _ (Φ Q T M v j) _ (by positivity) _
    (fun p hp => min_bounds hj p (valid_of_mem hp)) ?_
  refine (pairwise_before_slab T Q j).imp_of_mem (fun {p q} hp hq hb hlt => ?_)
  have hvp := valid_of_mem hp
  have hvq := valid_of_mem hq
  refine min_rel hT hj p q hvp hvq hb ?_
  rcases base_lt hvp hvq hj (wt_le hvq hj hS) hlt with h | ⟨h, h2⟩
  · rcases (lvl_lt hvp hvq).1 h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl h'⟩
  · obtain ⟨h, h'⟩ := (lvl_eq_iff' hvp hvq).1 h
    exact Or.inr ⟨h, Or.inr ⟨h', h2⟩⟩

end RangeLIS.Lower.MinB
