import RangeLIS.Lower.GJProof

/-!
# GJ embedding, upper bound: the potential

`Φ p` bounds the weight of every chain of the slab of query `j` ending at `p`
(`ω = C − j`, `Σ = tri (ω−1) = 3(1 + … + (ω−1))`, `A₀ = A[j]`):

| `p` | `Φ p` |
|---|---|
| `a_c` | `1` |
| `l_{i,c}` | `1 + 3ω(i+1) + Σ − tri(C−c−1) + [c > j]·A₀[i]` |
| `l'_{i,c}` | `1 + 3ω(i+1) + Σ − tri(C−c−1) + (A₀[i] if c = j, else 2 − 3(c−j))` |
| `b_i` | `2 + 3ω(i+1) + Σ + A₀[i] + v_i` |
| `r_{i,d}` | `2 + 3ω(i+1) + Σ + tri(d+1) + max_{i' ≤ i} (A₀[i'] + v_{i'})` |
| `a'` | `K = gjK + max_i (A₀[i] + v_i)` |

`Σ − tri(C−c−1)` is the weight `3(ω−1) + … + 3(C−c)` of row `i` between columns `j+1` and
`c`. Products are kept opaque (`gmul`) so that `omega` can finish each case from the
monotonicity facts collected at the start of `gj_rel`.
-/

namespace RangeLIS.Lower.GJ
open RangeLIS.Lower GP

/-- The potential (see the table above). -/
def Φ (R C : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (j : ℕ) : GP → ℤ
  | a _ => 1
  | l i c => 1 + 3 * (gmul (C - j) (i + 1) : ℤ) + (tri (C - j - 1) : ℤ) - (tri (C - c - 1) : ℤ) +
      (if c = j then 0 else ((A j i).toNat : ℤ))
  | t i c => 1 + 3 * (gmul (C - j) (i + 1) : ℤ) + (tri (C - j - 1) : ℤ) - (tri (C - c - 1) : ℤ) +
      (if c = j then ((A j i).toNat : ℤ) else 2 - 3 * ((c : ℤ) - (j : ℤ)))
  | b i => 2 + 3 * (gmul (C - j) (i + 1) : ℤ) + (tri (C - j - 1) : ℤ) + ((A j i).toNat : ℤ) +
      ((v i).toNat : ℤ)
  | b' i => 2 + 3 * (gmul (C - j) (i + 1) : ℤ) + (tri (C - j - 1) : ℤ) + ((A j i).toNat : ℤ) +
      ((v i).toNat : ℤ)
  | r i d => 2 + 3 * (gmul (C - j) (i + 1) : ℤ) + (tri (C - j - 1) : ℤ) + (tri (d + 1) : ℤ) +
      (maxPlus (i + 1) (A j) v : ℤ)
  | a' _ => (gjK R C j : ℤ) + (maxPlus R (A j) v : ℤ)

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

variable {R C W : ℕ} {A : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

/-- `gjK` with the products opaque. -/
theorem gjK_eq (hR : 0 < R) (hj : j < C) :
    gjK R C j = 3 * gmul (C - j) R + tri (C - j - 1) + tri (C - j) + 3 := by
  obtain ⟨k, hk⟩ : ∃ k, C - j = k + 1 := ⟨C - j - 1, by omega⟩
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h := tri_sq k
  simp only [gjK, gmul, hk, Nat.add_sub_cancel] at *
  nlinarith

/-- The facts about one point (row `x`, column `c`) that a case may need. -/
def Facts1 (R C j : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (x c : ℕ) : Prop :=
  (x < R → gmul (C - j) (x + 1) ≤ gmul (C - j) R) ∧
  (C - j ≤ gmul (C - j) (x + 1)) ∧
  (j ≤ c → tri (C - c - 1) ≤ tri (C - j - 1)) ∧
  (j < c → c < C → tri (C - c - 1) + 3 * (C - c) ≤ tri (C - j - 1)) ∧
  (c < C - j → tri (c + 1) ≤ tri (C - j)) ∧
  3 * (c + 1) ≤ tri (c + 1) ∧
  (A j x).toNat + (v x).toNat ≤ maxPlus (x + 1) (A j) v ∧
  (x < R → maxPlus (x + 1) (A j) v ≤ maxPlus R (A j) v) ∧
  (A j x).toNat ≤ 1 ∧ (A c x).toNat ≤ 1 ∧ (v x).toNat ≤ 1 ∧ (!v x).toNat + (v x).toNat = 1

theorem facts1 (R C j : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (x c : ℕ) :
    Facts1 R C j A v x c := by
  refine ⟨fun h => (gmul_facts _ _ _).1 (by omega), ?_, fun h => tri_mono (by omega),
    fun h h' => ?_, fun h => tri_mono (by omega), ?_, le_maxPlus _ _ (by omega),
    fun h => maxPlus_mono (by omega) _ _, toNat_le_one _, toNat_le_one _, toNat_le_one _,
    toNat_not _⟩
  · have := (gmul_facts (C - j) 0 (x + 1)).2 (by omega); rw [gmul_zero] at this; omega
  · have := tri_strict (show C - c - 1 < C - j - 1 by omega); omega
  · have := tri_strict (show 0 < c + 1 by omega)
    have h0 : tri 0 = 0 := rfl
    omega

/-- The facts relating two rows `x`, `y`, packaged by trichotomy. -/
def FactsRow (C j : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (x y : ℕ) : Prop :=
  (x < y ∧ gmul (C - j) (x + 1) + (C - j) ≤ gmul (C - j) (y + 1) ∧
      maxPlus (x + 1) (A j) v ≤ maxPlus (y + 1) (A j) v) ∨
  (x = y ∧ gmul (C - j) (x + 1) = gmul (C - j) (y + 1) ∧
      maxPlus (x + 1) (A j) v = maxPlus (y + 1) (A j) v ∧
      (A j x).toNat = (A j y).toNat ∧ (v x).toNat = (v y).toNat) ∨
  (y < x ∧ gmul (C - j) (y + 1) + (C - j) ≤ gmul (C - j) (x + 1) ∧
      maxPlus (y + 1) (A j) v ≤ maxPlus (x + 1) (A j) v)

theorem factsRow (C j : ℕ) (A : ℕ → ℕ → Bool) (v : ℕ → Bool) (x y : ℕ) :
    FactsRow C j A v x y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact Or.inl ⟨h, (gmul_facts _ _ _).2 (by omega), maxPlus_mono (by omega) _ _⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨h, (gmul_facts _ _ _).2 (by omega), maxPlus_mono (by omega) _ _⟩)

/-- The facts relating two columns `c`, `d`, packaged by trichotomy. -/
def FactsCol (C : ℕ) (c d : ℕ) : Prop :=
  (c < d ∧ (d < C → tri (C - d - 1) + 3 * (C - d) ≤ tri (C - c - 1)) ∧
      tri (c + 1) + 3 * (d + 1) ≤ tri (d + 1)) ∨
  (c = d ∧ tri (C - d - 1) = tri (C - c - 1) ∧ tri (c + 1) = tri (d + 1)) ∨
  (d < c ∧ (c < C → tri (C - c - 1) + 3 * (C - c) ≤ tri (C - d - 1)) ∧
      tri (d + 1) + 3 * (c + 1) ≤ tri (c + 1))

theorem factsCol (C c d : ℕ) : FactsCol C c d := by
  rcases Nat.lt_trichotomy c d with h | h | h
  · refine Or.inl ⟨h, fun h' => ?_, tri_strict (by omega)⟩
    have := tri_strict (show C - d - 1 < C - c - 1 by omega); omega
  · subst h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · refine Or.inr (Or.inr ⟨h, fun h' => ?_, tri_strict (by omega)⟩)
    have := tri_strict (show C - c - 1 < C - d - 1 by omega); omega

theorem tri_top (hj : j < C) : tri (C - j) = tri (C - j - 1) + 3 * (C - j) := by
  obtain ⟨k, hk⟩ : ∃ k, C - j = k + 1 := ⟨C - j - 1, by omega⟩
  rw [hk]; simp [tri]

set_option maxHeartbeats 4000000 in
theorem gj_rel_core (hR : 0 < R) (hj : j < C) (p q : GP) (hp : Valid R C j p)
    (hq : Valid R C j q) (hb : Before R C p q)
    (h : blk R C p < blk R C q ∨ (blk R C p = blk R C q ∧
      (off R C p < off R C q ∨ (off R C p = off R C q ∧ 2 ≤ wt C A v q))))
    (hn : R + 1 ≤ gjN R C ∧ C + 1 ≤ gjN R C)
    (hK : gjK R C j = 3 * gmul (C - j) R + tri (C - j - 1) + tri (C - j) + 3)
    (hT : tri (C - j) = tri (C - j - 1) + 3 * (C - j))
    (hf : Facts1 R C j A v (row p) (col p) ∧ Facts1 R C j A v (row q) (col q) ∧
      FactsRow C j A v (row p) (row q) ∧ FactsCol C (col p) (col q)) :
    Φ R C A v j p + (wt C A v q : ℤ) ≤ Φ R C A v j q := by
  revert hf
  cases p <;> cases q <;>
    simp only [Valid, Before, ord, blk, off, wt, Φ, row, col, Facts1, FactsRow, FactsCol] at * <;>
    first
      | (exfalso; omega)
      | (intro hf; (try split_ifs) <;> (try subst_vars) <;> omega)

/-- **The potential inequality**: for `p` before `q` in the slab with `p`'s level below
`q`'s (or equal, with `q` of weight ≥ 2), `Φ p + w q ≤ Φ q`. -/
theorem gj_rel (hR : 0 < R) (hj : j < C) (p q : GP) (hp : Valid R C j p) (hq : Valid R C j q)
    (hb : Before R C p q)
    (h : blk R C p < blk R C q ∨ (blk R C p = blk R C q ∧
      (off R C p < off R C q ∨ (off R C p = off R C q ∧ 2 ≤ wt C A v q)))) :
    Φ R C A v j p + (wt C A v q : ℤ) ≤ Φ R C A v j q :=
  gj_rel_core hR hj p q hp hq hb h (gjN_ge R C) (gjK_eq hR hj) (tri_top hj)
    ⟨facts1 _ _ _ _ _ _ _, facts1 _ _ _ _ _ _ _, factsRow _ _ _ _ _ _, factsCol _ _ _⟩

/-- `w p ≤ Φ p ≤ K` on the slab. -/
theorem gj_bounds (hR : 0 < R) (hj : j < C) (p : GP) (hp : Valid R C j p) :
    (wt C A v p : ℤ) ≤ Φ R C A v j p ∧
      Φ R C A v j p ≤ (gjK R C j : ℤ) + (maxPlus R (A j) v : ℤ) := by
  have hK := gjK_eq (R := R) hR hj
  have hT := tri_top hj
  have hf := facts1 R C j A v (row p) (col p)
  cases p <;> simp only [Valid, wt, Φ, row, col, Facts1] at * <;> (try split_ifs) <;> omega

/-- **Upper bound.** -/
theorem gj_upper (hR : 0 < R) (hj : j < C) (hW : 3 * C + 1 ≤ W) :
    (lis (expand (base R C W) (wt C A v) (slab R C j)) : ℤ) ≤
      (gjK R C j : ℤ) + (maxPlus R (A j) v : ℤ) := by
  refine lis_expand_le _ _ (Φ R C A v j) _ (by positivity) _
    (fun p hp => gj_bounds hR hj p (valid_of_mem hp)) ?_
  refine (pairwise_before_slab R C j).imp_of_mem (fun {p q} hp hq hb hlt => ?_)
  have hvp := valid_of_mem hp
  have hvq := valid_of_mem hq
  refine gj_rel hR hj p q hvp hvq hb ?_
  rcases base_lt (wt_le hvq hj hW) hlt with h | ⟨h, h2⟩
  · rcases (lvl_lt hvp hvq).1 h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl h'⟩
  · obtain ⟨h, h'⟩ := (lvl_eq_iff' hvp hvq).1 h
    exact Or.inr ⟨h, Or.inr ⟨h', h2⟩⟩

end RangeLIS.Lower.GJ
