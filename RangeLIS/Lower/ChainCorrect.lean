import RangeLIS.Lower.ChainLoops

/-!
# HKNS15's chain: correctness at a fixed `n` (the block identity)

Proof file for `Chain.lean`. If `A` is correct on every block instance `(k1, k2, n)` with
exactly `n` pairs, `chainAlg` is correct for the `n × n` OMv instance, on any number of
vectors (`chainAlg_correct`).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

theorem chainAlg_pre (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (M : ℕ → ℕ → Bool) :
    ((chainAlg kb k1f k2f A).pre n M).1.1 = n := rfl

theorem chainAlg_step (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (bs : Blocks A)
    (v : ℕ → Bool) :
    (chainAlg kb k1f k2f A).step (n, bs) v =
      (((List.range n).map (fun i => (rowLoop A kb n (k1f n) (k2f n) v
          (List.range (nBlk n (k2f n))) (List.range (nBlk n (k1f n))) bs).1.1.contains i),
        (n, (rowLoop A kb n (k1f n) (k2f n) v (List.range (nBlk n (k2f n)))
          (List.range (nBlk n (k1f n))) bs).1.2)),
        (rowLoop A kb n (k1f n) (k2f n) v (List.range (nBlk n (k2f n)))
          (List.range (nBlk n (k1f n))) bs).2 + kb * (n + 1)) := rfl

/-- The witness predicate of local row `r` in block `(I, J)`. -/
def wb (n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (I J r : ℕ) : Bool :=
  decide (r < k1) && (List.range k2).any (fun c => blockM n k1 k2 M I J r c && blockV n k2 v J c)

theorem uMv_ind (k1 k2 : ℕ) (Mb : ℕ → ℕ → Bool) (S : List ℕ) (vJ : ℕ → Bool) :
    uMv k1 k2 Mb (ind S) vJ =
      S.any (fun r => decide (r < k1) && (List.range k2).any (fun c => Mb r c && vJ c)) := by
  rw [Bool.eq_iff_iff]
  simp only [uMv, ind, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.contains_iff_mem,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hS, h⟩; exact ⟨j, hS, hj, h⟩
  · rintro ⟨j, hS, hj, h⟩; exact ⟨j, hj, hS, h⟩

/-- Under the invariant and block correctness, the oracle of block `(I, J)` answers whether a
list contains a witness. -/
theorem askQ_truth (A : OuMvAlg) (kb n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (I J : ℕ)
    (hn : 1 ≤ n)
    (hA : ∀ ps : List Pair, ps.length ≤ n →
      (A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 ps).1 =
        ps.map (fun p => uMv k1 k2 (blockM n k1 k2 M I J) p.1 p.2)) :
    Truth (askQ A kb n k1 k2 v I J) (AllInv A n k1 k2 M) (wb n k1 k2 M v I J) := by
  intro bs S h
  rw [chainAsk_correct A kb n k1 k2 M bs I J _ _ hn h hA, uMv_ind]
  rfl

theorem askQ_pres (A : OuMvAlg) (kb n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (I J : ℕ)
    (hn : 1 ≤ n) : Pres (askQ A kb n k1 k2 v I J) (AllInv A n k1 k2 M) :=
  fun bs u h => chainAsk_inv A kb n k1 k2 M bs I J u _ hn h

theorem div_lt_nBlk {i n k : ℕ} (hi : i < n) (hk : 1 ≤ k) : i / k < nBlk n k := by
  unfold nBlk
  have h := Nat.div_mul_le_self i k
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  generalize i / k * k = t at h ⊢
  omega

/-- **The block identity**: row `i < n` is found iff `(Mv)_i = 1`. -/
theorem found_iff (n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (v : ℕ → Bool) (h1 : 1 ≤ k1) (h2 : 1 ≤ k2)
    (i : ℕ) (hi : i < n) :
    (∃ I ∈ List.range (nBlk n k1), ∃ r, i = I * k1 + r ∧ r ∈ candRows n k1 I ∧
        ∃ J ∈ List.range (nBlk n k2), wb n k1 k2 M v I J r = true) ↔
      (List.range n).any (fun j => M i j && v j) = true := by
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, candRows, List.mem_filter,
    decide_eq_true_eq, wb, blockM, blockV]
  constructor
  · rintro ⟨I, -, r, rfl, -, J, -, -, c, -, ⟨⟨⟨⟨-, -⟩, -⟩, hc⟩, hM⟩, ⟨-, -⟩, hv⟩
    exact ⟨J * k2 + c, hc, hM, hv⟩
  · rintro ⟨j, hj, hM, hv⟩
    have ei := Nat.div_add_mod' i k1
    have ej := Nat.div_add_mod' j k2
    have hr := Nat.mod_lt i (show 0 < k1 by omega)
    have hc := Nat.mod_lt j (show 0 < k2 by omega)
    refine ⟨i / k1, div_lt_nBlk hi h1, i % k1, ei.symm, ⟨hr, by omega⟩, j / k2, div_lt_nBlk hj h2,
      hr, j % k2, hc, ⟨⟨⟨⟨hr, hc⟩, by omega⟩, by omega⟩, by rw [ei, ej]; exact hM⟩,
      ⟨hc, by omega⟩, by rw [ej]; exact hv⟩

/-- One vector: the output is `Mv` and the invariant is kept. -/
theorem chainAlg_step_correct (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ)
    (M : ℕ → ℕ → Bool) (bs : Blocks A) (v : ℕ → Bool) (hn : 1 ≤ n) (h1 : 1 ≤ k1f n)
    (h2 : 1 ≤ k2f n) (h : AllInv A n (k1f n) (k2f n) M bs)
    (hA : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      (A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).1 =
        ps.map (fun p => uMv (k1f n) (k2f n) (blockM n (k1f n) (k2f n) M I J) p.1 p.2)) :
    ((chainAlg kb k1f k2f A).step (n, bs) v).1.1 = mv n M v ∧
      ((chainAlg kb k1f k2f A).step (n, bs) v).1.2.1 = n ∧
      AllInv A n (k1f n) (k2f n) M ((chainAlg kb k1f k2f A).step (n, bs) v).1.2.2 := by
  rw [chainAlg_step]
  have hq := fun I (_ : I ∈ List.range (nBlk n (k1f n))) J
    (_ : J ∈ List.range (nBlk n (k2f n))) => askQ_pres A kb n (k1f n) (k2f n) M v I J hn
  refine ⟨?_, rfl, rowLoop_P A kb n (k1f n) (k2f n) v _ _ _ hq bs h⟩
  unfold mv
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Bool.eq_iff_iff, List.contains_iff_mem,
    rowLoop_correct A kb n (k1f n) (k2f n) v _ _ (wb n (k1f n) (k2f n) M v) _ hq
      (fun I _ J _ => askQ_truth A kb n (k1f n) (k2f n) M v I J hn (hA I J)) bs h i]
  exact found_iff n (k1f n) (k2f n) M v h1 h2 i hi

theorem chainAlg_runFrom_correct (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ)
    (M : ℕ → ℕ → Bool) (hn : 1 ≤ n) (h1 : 1 ≤ k1f n) (h2 : 1 ≤ k2f n)
    (hA : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      (A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).1 =
        ps.map (fun p => uMv (k1f n) (k2f n) (blockM n (k1f n) (k2f n) M I J) p.1 p.2)) :
    ∀ (vs : List (ℕ → Bool)) (bs : Blocks A), AllInv A n (k1f n) (k2f n) M bs →
      ((chainAlg kb k1f k2f A).runFrom (n, bs) vs).1 = vs.map (mv n M)
  | [], _, _ => rfl
  | v :: vs, bs, h => by
    obtain ⟨ho, hs1, hs2⟩ := chainAlg_step_correct kb k1f k2f A n M bs v hn h1 h2 h hA
    have ih := chainAlg_runFrom_correct kb k1f k2f A n M hn h1 h2 hA vs _ hs2
    change ((chainAlg kb k1f k2f A).step (n, bs) v).1.1 ::
      ((chainAlg kb k1f k2f A).runFrom ((chainAlg kb k1f k2f A).step (n, bs) v).1.2 vs).1 = _
    generalize (chainAlg kb k1f k2f A).step (n, bs) v = r at ho hs1 ih ⊢
    obtain ⟨⟨o, m, bs'⟩, c⟩ := r
    simp only at ho hs1 ih ⊢
    subst hs1
    rw [ho, ih]; rfl

/-- **Correctness of `chainAlg` at `n`**: if `A` is correct on every block instance
`(k1, k2, n)` with exactly `n` pairs, the chain outputs `Mv` for every vector. -/
theorem chainAlg_correct (kb : ℕ) (k1f k2f : ℕ → ℕ) (A : OuMvAlg) (n : ℕ) (hn : 1 ≤ n)
    (h1 : 1 ≤ k1f n) (h2 : 1 ≤ k2f n)
    (hA : ∀ (Mb : ℕ → ℕ → Bool) (ps : List Pair), ps.length = n →
      (A.run (k1f n) (k2f n) n Mb ps).1 = ps.map (fun p => uMv (k1f n) (k2f n) Mb p.1 p.2))
    (M : ℕ → ℕ → Bool) (vs : List (ℕ → Bool)) :
    ((chainAlg kb k1f k2f A).runFrom ((chainAlg kb k1f k2f A).pre n M).1 vs).1 =
      vs.map (mv n M) := by
  have hA' : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      (A.runFrom (A.pre (k1f n) (k2f n) n (blockM n (k1f n) (k2f n) M I J)).1 ps).1 =
        ps.map (fun p => uMv (k1f n) (k2f n) (blockM n (k1f n) (k2f n) M I J) p.1 p.2) :=
    fun I J => out_of_full A _ _ n (hA _)
  exact chainAlg_runFrom_correct kb k1f k2f A n M hn h1 h2 hA' vs _ (allInv_pre A kb k1f k2f n M)

end RangeLIS.Lower.Infer
