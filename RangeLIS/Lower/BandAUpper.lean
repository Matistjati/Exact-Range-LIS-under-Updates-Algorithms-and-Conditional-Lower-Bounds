import RangeLIS.Lower.BandAProof
import Mathlib.Tactic.Ring

/-!
# Band gadget, upper bound: the potential

For query `j` (`SL i m = Σ_{j ≤ m' < m} Lb m' i`, `SR` likewise):

| `p` | `Φ p` |
|---|---|
| left segment `(i, m)` | `3(i+1)(m+1−j) + SL i (m+1)` = weight of band `i` in rows `j … m` |
| centre `i` | `3(i+1)(C−j) + SL i C + 1 + v_i` |
| right segment `(i, m)` | `K − 3(R−i)(m−j) − SR i m` = `K` minus band `i` in the rows after `m` |

with `K = bandK + max_i (M[j][i] + v_i)`. The telescoping identity `sumRows_split` gives
`(left band i) + (right band i) = (C−j)(3R+4) + M[j][i]`.
-/

namespace RangeLIS.Lower.Band
open RangeLIS.Lower BP

def Φ (R C : ℕ) (M : ℕ → ℕ → Bool) (Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) (j : ℕ) : BP → ℤ
  | l i m => 3 * (gmul (i + 1) (m + 1 - j) : ℤ) + (sumRows (fun m' => Lb m' i) j (m + 1) : ℤ)
  | c i => 3 * (gmul (i + 1) (C - j) : ℤ) + (sumRows (fun m' => Lb m' i) j C : ℤ) + 1 +
      ((v i).toNat : ℤ)
  | c' i => 3 * (gmul (i + 1) (C - j) : ℤ) + (sumRows (fun m' => Lb m' i) j C : ℤ) + 1 +
      ((v i).toNat : ℤ)
  | r i m => (bandK R C j : ℤ) + (maxPlus R (M j) v : ℤ) - 3 * (gmul (R - i) (m - j) : ℤ) -
      (sumRows (fun m' => Rb m' i) j m : ℤ)

def row : BP → ℕ
  | l i _ => i
  | c i => i
  | c' i => i
  | r i _ => i

/-- the row index `m` of a segment (`j` for the centre, so that `j ≤ mm < C` always) -/
def mm (j : ℕ) : BP → ℕ
  | l _ m => m
  | c _ => j
  | c' _ => j
  | r _ m => m

variable {R C W : ℕ} {M Lb Rb : ℕ → ℕ → Bool} {v : ℕ → Bool} {j : ℕ}

theorem row_lt {p : BP} (hp : Valid R C j p) : row p < R := by
  cases p <;> simp only [row, Valid] at * <;> omega

theorem mm_bounds {p : BP} (hp : Valid R C j p) (hj : j < C) : j ≤ mm j p ∧ mm j p < C := by
  cases p <;> simp only [mm, Valid] at * <;> omega

theorem bandK_eq : bandK R C j = 3 * gmul (R + 1) (C - j) + (C - j) + 1 := by
  simp only [bandK, gmul]; ring

/-- Facts about one point with row `x` and segment row `m`. -/
def F1 (R C : ℕ) (M Lb Rb : ℕ → ℕ → Bool) (v : ℕ → Bool) (j x m : ℕ) : Prop :=
  gmul (x + 1) (C - j) + gmul (R - x) (C - j) = gmul (R + 1) (C - j) ∧
  sumRows (fun m' => Lb m' x) j C + sumRows (fun m' => Rb m' x) j C = (C - j) + (M j x).toNat ∧
  sumRows (fun m' => Lb m' x) j C ≤ C - j ∧ sumRows (fun m' => Rb m' x) j C ≤ C - j ∧
  (M j x).toNat + (v x).toNat ≤ maxPlus R (M j) v ∧
  (v x).toNat ≤ 1 ∧ (!v x).toNat + (v x).toNat = 1 ∧ (Lb m x).toNat ≤ 1 ∧ (Rb m x).toNat ≤ 1 ∧
  (M j x).toNat ≤ 1 ∧
  gmul (x + 1) (m + 1 - j) ≤ gmul (x + 1) (C - j) ∧
  x + 1 ≤ gmul (x + 1) (m + 1 - j) ∧
  sumRows (fun m' => Lb m' x) j (m + 1) = sumRows (fun m' => Lb m' x) j m + (Lb m x).toNat ∧
  sumRows (fun m' => Lb m' x) j (m + 1) ≤ sumRows (fun m' => Lb m' x) j C ∧
  sumRows (fun m' => Lb m' x) j (m + 1) ≤ m + 1 - j ∧
  gmul (R - x) (m + 1 - j) = gmul (R - x) (m - j) + (R - x) ∧
  gmul (R - x) (m + 1 - j) ≤ gmul (R - x) (C - j) ∧
  sumRows (fun m' => Rb m' x) j (m + 1) = sumRows (fun m' => Rb m' x) j m + (Rb m x).toNat ∧
  sumRows (fun m' => Rb m' x) j (m + 1) ≤ sumRows (fun m' => Rb m' x) j C ∧
  sumRows (fun m' => Rb m' x) j (m + 1) ≤ m + 1 - j

theorem f1 (hs : BandSplit R C M Lb Rb) (hj : j < C) {x m : ℕ} (hx : x < R) (hm : j ≤ m)
    (hmC : m < C) : F1 R C M Lb Rb v j x m := by
  refine ⟨?_, sumRows_split hs hx hj, sumRows_le _ hj.le, sumRows_le _ hj.le, le_maxPlus _ _ hx,
    toNat_le_one _, toNat_not _, toNat_le_one _, toNat_le_one _, toNat_le_one _,
    (gmul_facts _ _ _).1 (by omega), ?_, sumRows_succ _ hm, sumRows_mono _ (by omega) (by omega),
    sumRows_le _ (by omega), ?_, (gmul_facts _ _ _).1 (by omega), sumRows_succ _ hm,
    sumRows_mono _ (by omega) (by omega), sumRows_le _ (by omega)⟩
  · simp only [gmul]; rw [← Nat.add_mul]; congr 1; omega
  · have := (gmul_facts (x + 1) 0 (m + 1 - j)).2 (by omega); rw [gmul_zero] at this; omega
  · rw [show m + 1 - j = (m - j) + 1 by omega, gmul_succ]

/-- Facts about two points in rows `x < y` (segment rows `m`, `m'`). -/
def Flt (R C j x y m m' : ℕ) : Prop :=
  gmul (x + 1) (m + 1 - j) + (m + 1 - j) ≤ gmul (y + 1) (m + 1 - j) ∧
  gmul (x + 1) (C - j) + (C - j) ≤ gmul (y + 1) (C - j) ∧
  (m < m' → gmul (y + 1) (m + 1 - j) + (y + 1) ≤ gmul (y + 1) (m' + 1 - j)) ∧
  gmul (y + 1) (m + 1 - j) ≤ gmul (y + 1) (C - j) ∧
  gmul (R - y) (C - j) + (C - j) ≤ gmul (R - x) (C - j) ∧
  gmul (R - y) (m - j) + (m - j) ≤ gmul (R - x) (m - j) ∧
  (m' < m → gmul (R - y) (m' + 1 - j) ≤ gmul (R - y) (m - j))

theorem gmul_row_strict {a a' k : ℕ} (h : a < a') : gmul a k + k ≤ gmul a' k := by
  have := (gmul_facts k a a').2 h
  simp only [gmul] at *
  rw [Nat.mul_comm a k, Nat.mul_comm a' k]; exact this

theorem flt {x y m m' : ℕ} (hxy : x < y) (hy : y < R) (hm : j ≤ m) (hmC : m < C) :
    Flt R C j x y m m' :=
  ⟨gmul_row_strict (by omega), gmul_row_strict (by omega),
    fun h => (gmul_facts _ _ _).2 (by omega), (gmul_facts _ _ _).1 (by omega),
    gmul_row_strict (by omega), gmul_row_strict (by omega),
    fun h => (gmul_facts _ _ _).1 (by omega)⟩

/-- Facts about two points in the same row `x` (segment rows `m`, `m'`). -/
def Feq (R : ℕ) (Lb Rb : ℕ → ℕ → Bool) (j x m m' : ℕ) : Prop :=
  (m < m' → gmul (x + 1) (m + 1 - j) + (x + 1) ≤ gmul (x + 1) (m' + 1 - j) ∧
    sumRows (fun m'' => Lb m'' x) j (m + 1) ≤ sumRows (fun m'' => Lb m'' x) j m') ∧
  (m' < m → gmul (R - x) (m' + 1 - j) ≤ gmul (R - x) (m - j) ∧
    sumRows (fun m'' => Rb m'' x) j (m' + 1) ≤ sumRows (fun m'' => Rb m'' x) j m)

theorem feq {x m m' : ℕ} (hm : j ≤ m) (hm' : j ≤ m') : Feq R Lb Rb j x m m' :=
  ⟨fun h => ⟨(gmul_facts _ _ _).2 (by omega), sumRows_mono _ (by omega) (by omega)⟩,
    fun h => ⟨(gmul_facts _ _ _).1 (by omega), sumRows_mono _ (by omega) (by omega)⟩⟩

set_option maxHeartbeats 2000000 in
-- 16 pairs of point kinds, each closed by `omega` from the collected facts
theorem rel_lt (hj : j < C) (p q : BP) (hp : Valid R C j p) (hq : Valid R C j q)
    (hb : Before R C p q)
    (h : blk p < blk q ∨ (blk p = blk q ∧
      (off C p < off C q ∨ (off C p = off C q ∧ 2 ≤ wt R Lb Rb v q))))
    (hxy : row p < row q)
    (hK : bandK R C j = 3 * gmul (R + 1) (C - j) + (C - j) + 1)
    (hf : F1 R C M Lb Rb v j (row p) (mm j p) ∧ F1 R C M Lb Rb v j (row q) (mm j q) ∧
      Flt R C j (row p) (row q) (mm j p) (mm j q)) :
    Φ R C M Lb Rb v j p + (wt R Lb Rb v q : ℤ) ≤ Φ R C M Lb Rb v j q := by
  revert hf
  cases p <;> cases q <;>
    simp only [Valid, Before, ord, blk, off, wt, Φ, row, mm, F1, Flt] at * <;>
    first
      | (exfalso; omega)
      | (intro hf; omega)

set_option maxHeartbeats 2000000 in
-- as `rel_lt`, for two points of the same row
theorem rel_eq (p q : BP) (hp : Valid R C j p) (hq : Valid R C j q)
    (hb : Before R C p q)
    (h : blk p < blk q ∨ (blk p = blk q ∧
      (off C p < off C q ∨ (off C p = off C q ∧ 2 ≤ wt R Lb Rb v q))))
    (hxy : row p = row q)
    (hK : bandK R C j = 3 * gmul (R + 1) (C - j) + (C - j) + 1)
    (hf : F1 R C M Lb Rb v j (row p) (mm j p) ∧ F1 R C M Lb Rb v j (row p) (mm j q) ∧
      Feq R Lb Rb j (row p) (mm j p) (mm j q)) :
    Φ R C M Lb Rb v j p + (wt R Lb Rb v q : ℤ) ≤ Φ R C M Lb Rb v j q := by
  revert hf
  cases p <;> cases q <;>
    simp only [Valid, Before, ord, blk, off, wt, Φ, row, mm, F1, Feq] at * <;>
    first
      | (exfalso; omega)
      | (subst hxy; intro hf; omega)

theorem rel_gt (p q : BP) (hp : Valid R C j p) (hq : Valid R C j q) (hb : Before R C p q)
    (h : blk p < blk q ∨ (blk p = blk q ∧
      (off C p < off C q ∨ (off C p = off C q ∧ 2 ≤ wt R Lb Rb v q))))
    (hxy : row q < row p) : False := by
  have h1 := toNat_le_one (v (row q))
  have h2 := toNat_not (v (row q))
  cases p <;> cases q <;> simp only [Valid, Before, ord, blk, off, wt, row] at * <;> omega

/-- **The potential inequality.** -/
theorem band_rel (hs : BandSplit R C M Lb Rb) (hj : j < C) (p q : BP) (hp : Valid R C j p)
    (hq : Valid R C j q) (hb : Before R C p q)
    (h : blk p < blk q ∨ (blk p = blk q ∧
      (off C p < off C q ∨ (off C p = off C q ∧ 2 ≤ wt R Lb Rb v q)))) :
    Φ R C M Lb Rb v j p + (wt R Lb Rb v q : ℤ) ≤ Φ R C M Lb Rb v j q := by
  have hmp := mm_bounds hp hj
  have hmq := mm_bounds hq hj
  rcases Nat.lt_trichotomy (row p) (row q) with hxy | hxy | hxy
  · exact rel_lt hj p q hp hq hb h hxy bandK_eq
      ⟨f1 hs hj (row_lt hp) hmp.1 hmp.2, f1 hs hj (row_lt hq) hmq.1 hmq.2,
        flt hxy (row_lt hq) hmp.1 hmp.2⟩
  · exact rel_eq p q hp hq hb h hxy bandK_eq
      ⟨f1 hs hj (row_lt hp) hmp.1 hmp.2, f1 hs hj (row_lt hp) hmq.1 hmq.2, feq hmp.1 hmq.1⟩
  · exact (rel_gt p q hp hq hb h hxy).elim

/-- `w p ≤ Φ p ≤ K` on the slab. -/
theorem band_bounds (hs : BandSplit R C M Lb Rb) (hj : j < C) (p : BP) (hp : Valid R C j p) :
    (wt R Lb Rb v p : ℤ) ≤ Φ R C M Lb Rb v j p ∧
      Φ R C M Lb Rb v j p ≤ (bandK R C j : ℤ) + (maxPlus R (M j) v : ℤ) := by
  have hmp := mm_bounds hp hj
  have hK := bandK_eq (R := R) (C := C) (j := j)
  have hf := f1 (v := v) hs hj (row_lt hp) hmp.1 hmp.2
  cases p <;> simp only [Valid, wt, Φ, row, mm, F1] at * <;> omega

/-- **Upper bound.** -/
theorem band_upper (hs : BandSplit R C M Lb Rb) (hR : 0 < R) (hj : j < C)
    (hW : 3 * R + 1 ≤ W) :
    (lis (expand (base C W) (wt R Lb Rb v) (slab R C j)) : ℤ) ≤
      (bandK R C j : ℤ) + (maxPlus R (M j) v : ℤ) := by
  refine lis_expand_le _ _ (Φ R C M Lb Rb v j) _ (by positivity) _
    (fun p hp => band_bounds hs hj p (valid_of_mem hp)) ?_
  refine (pairwise_before_slab R C j).imp_of_mem (fun {p q} hp hq hb hlt => ?_)
  have hvp := valid_of_mem hp
  have hvq := valid_of_mem hq
  refine band_rel hs hj p q hvp hvq hb ?_
  rcases lvlbase_lt (wt_le hvq hR hW) hlt with h | ⟨h, h2⟩
  · rcases (lvl_lt hvp hvq).1 h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl h'⟩
  · obtain ⟨h, h'⟩ := (lvl_eq_iff' hvp hvq).1 h
    exact Or.inr ⟨h, Or.inr ⟨h', h2⟩⟩

end RangeLIS.Lower.Band
