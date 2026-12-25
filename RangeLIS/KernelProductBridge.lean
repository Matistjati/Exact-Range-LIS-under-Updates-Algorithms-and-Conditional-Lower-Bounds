import RangeLIS.StaticAnt
import RangeLIS.StaticCost

/-!
# Theorem Z's prefix maximum is a proved steady-ant product

The middle labels are the original zero-based indices. Outer labels are
`value * (q+1) + index`, so equal values have distinct labels without any
assumption that the input values are distinct. Query thresholds are shifted
by a whole group. This also handles the finite grid's sentinel values.

The row/column views may be any permutations of `kpRaw`; sortedness is
required only by `AntHyp`. No correctness or product identity is assumed.
Sorting itself and dominance-query construction are outside this file's cost.
-/

namespace RangeLIS
namespace KP

/-- Encode a value and an original index; only indices below `q` are used. -/
def label (q v i : ℕ) : ℕ := v * (q + 1) + i

/-- Unsorted row/column view, carrying the original index as middle label. -/
def raw (q : ℕ) (v : ℕ → ℕ) : View :=
  (List.range q).map (fun i => (label q (v i) i, some i))

/-- Number of original indices satisfying a predicate. -/
def count (q : ℕ) (p : ℕ → Bool) : ℕ := ((List.range q).filter p).length

/-- The prefix-indicator expression, with a zero-based prefix of length `j`. -/
def score (q : ℕ) (L D : ℕ → ℕ) (a b j : ℕ) : ℤ :=
  (count q (fun i => decide (i < j ∧ D i ≤ b)) : ℤ) -
  (count q (fun i => decide (i < j ∧ a < L i)) : ℤ)

/-- The finite maximum includes the empty prefix. -/
def entry (q : ℕ) (L D : ℕ → ℕ) (a b : ℕ) : ℤ :=
  (Finset.range (q + 1)).sup' Finset.nonempty_range_add_one (score q L D a b)

theorem label_ge {q v i a : ℕ} (hi : i < q) :
    (a + 1) * (q + 1) ≤ label q v i ↔ a < v := by
  unfold label
  constructor
  · intro h
    by_contra hn
    have hmul := Nat.mul_le_mul_right (q + 1) (show v ≤ a by omega)
    nlinarith
  · intro h
    have := Nat.mul_le_mul_right (q + 1) (show a + 1 ≤ v by omega)
    omega

theorem label_lt {q v i b : ℕ} (hi : i < q) :
    label q v i < (b + 1) * (q + 1) ↔ v ≤ b := by
  have := label_ge (a := b) (v := v) hi
  omega

theorem count_congr {q : ℕ} {p r : ℕ → Bool}
    (h : ∀ i, i < q → p i = r i) : count q p = count q r := by
  unfold count
  congr 1
  exact List.filter_congr (fun i hi => h i (List.mem_range.mp hi))

theorem rsum_raw (q : ℕ) (L : ℕ → ℕ) (a j : ℕ) :
    rsum (raw q L) ((a + 1) * (q + 1)) j =
      count q (fun i => decide (i < j ∧ a < L i)) := by
  simp only [rsum, raw, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have h := label_ge (v := L i) (a := a) (List.mem_range.mp hi)
  simp [oLt, h, and_comm]

theorem csum_raw (q : ℕ) (D : ℕ → ℕ) (b j : ℕ) :
    csum (raw q D) j ((b + 1) * (q + 1)) =
      count q (fun i => decide (j ≤ i ∧ D i ≤ b)) := by
  simp only [csum, raw, List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have h := label_lt (v := D i) (b := b) (List.mem_range.mp hi)
  simp [oGe, h, Bool.and_comm]

theorem count_split (q j : ℕ) (D : ℕ → ℕ) (b : ℕ) :
    count q (fun i => decide (D i ≤ b)) =
      count q (fun i => decide (i < j ∧ D i ≤ b)) +
      count q (fun i => decide (j ≤ i ∧ D i ≤ b)) := by
  have h := SV.filter_len_split (List.range q) (fun i => decide (D i ≤ b))
    (fun i => decide (i < j))
  simpa [count, List.filter_filter, ← Bool.decide_and, ← decide_not, Nat.not_lt, Bool.and_comm, and_comm] using h

theorem score_clamp (q : ℕ) (L D : ℕ → ℕ) (a b j : ℕ) :
    score q L D a b (min j q) = score q L D a b j := by
  unfold score
  congr 1 <;> apply congrArg (fun n : ℕ => (n : ℤ)) <;> apply count_congr <;>
    intro i hi <;> simp only [decide_eq_decide] <;> omega

/-- Algebraic bridge: prefix gain = total good deaths minus the min-plus summand. -/
theorem score_eq (q : ℕ) (L D : ℕ → ℕ) (a b j : ℕ)
    {A B : View} (hA : A.Perm (raw q L)) (hB : B.Perm (raw q D)) :
    score q L D a b j = (count q (fun i => decide (D i ≤ b)) : ℤ) -
      ((rsum A ((a + 1) * (q + 1)) j +
        csum B j ((b + 1) * (q + 1)) : ℕ) : ℤ) := by
  have ha : rsum A ((a + 1) * (q + 1)) j =
      rsum (raw q L) ((a + 1) * (q + 1)) j := (hA.filter _).length_eq
  have hb : csum B j ((b + 1) * (q + 1)) =
      csum (raw q D) j ((b + 1) * (q + 1)) := (hB.filter _).length_eq
  rw [ha, hb, rsum_raw, csum_raw]
  have h := count_split q j D b
  unfold score
  omega

/-- Every min-plus product yields exactly the maximum in Theorem Z. -/
theorem entry_of_minPlus (q : ℕ) (L D : ℕ → ℕ) (a b v : ℕ)
    {A B : View} (hA : A.Perm (raw q L)) (hB : B.Perm (raw q D))
    (hp : MinPlusAt A B ((a + 1) * (q + 1)) ((b + 1) * (q + 1)) v) :
    entry q L D a b = (count q (fun i => decide (D i ≤ b)) : ℤ) - (v : ℤ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    rw [score_eq q L D a b j hA hB]
    have := hp.1 j
    omega
  · obtain ⟨j, hj⟩ := hp.2
    have hc := Finset.le_sup' (score q L D a b)
      (show min j q ∈ Finset.range (q + 1) by simp)
    change score q L D a b (min j q) ≤ entry q L D a b at hc
    rw [score_clamp, score_eq q L D a b j hA hB, ← hj] at hc
    exact hc

/-- The actual executable ant supplies the product; no quoted Monge theorem. -/
theorem entry_ant (q d : ℕ) (L D : ℕ → ℕ) (a b : ℕ)
    {A B : View} (hA : A.Perm (raw q L)) (hB : B.Perm (raw q D))
    (h : AntHyp d 0 A B) :
    entry q L D a b = (count q (fun i => decide (D i ≤ b)) : ℤ) -
      (rsum (ant d 0 A B).1.1 ((a + 1) * (q + 1)) ((b + 1) * (q + 1)) : ℤ) :=
  entry_of_minPlus q L D a b _ hA hB ((ant_correct h).2.2 _ _).1

/-- Product preprocessing cost. Label magnitude does not appear in the bound. -/
theorem ant_steps (q d : ℕ) (L D : ℕ → ℕ) {A B : View}
    (hA : A.Perm (raw q L)) (hB : B.Perm (raw q D)) :
    (ant d 0 A B).2 ≤ 24 * q * (d + 1) + 1 := by
  have ha : A.length = q := by simpa [raw] using hA.length_eq
  have hb : B.length = q := by simpa [raw] using hB.length_eq
  have h := ant_cost d 0 A B
  rw [ha, hb] at h
  nlinarith

end KP
end RangeLIS
