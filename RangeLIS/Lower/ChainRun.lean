import RangeLIS.Lower.ChainDefs

/-!
# HKNS15's chain: runs of an OuMv algorithm, the restore invariant, one pair to a block

Proof file for `Chain.lean` (no trusted definitions). Online prefix lemmas for
`OuMvAlg.runFrom` (outputs of `ps ++ qs` start with those of `ps`, costs add), extending a short
run to exactly `n` pairs, the invariant of a block (`BInv`: its state is that of `A` after the
pairs since the last restore, `spent` is their cost, at most `n` of them), and `chainAsk`:
preserves the invariant, answers what `A` answers on a run of at most `n` pairs, and its cost is
paid by the potential `Ψ` (amortised).
-/

namespace RangeLIS.Lower.Infer

open RangeLIS RangeLIS.Lower

/-- The state after feeding the pairs. -/
def OuMvAlg.runSt (A : OuMvAlg) : A.State → List Pair → A.State
  | s, [] => s
  | s, p :: ps => A.runSt (A.step s p.1 p.2).1.2 ps

theorem OuMvAlg.runFrom_append (A : OuMvAlg) (s : A.State) (ps qs : List Pair) :
    A.runFrom s (ps ++ qs) = ((A.runFrom s ps).1 ++ (A.runFrom (A.runSt s ps) qs).1,
      (A.runFrom s ps).2 + (A.runFrom (A.runSt s ps) qs).2) := by
  induction ps generalizing s with
  | nil => simp [OuMvAlg.runFrom, OuMvAlg.runSt]
  | cons p ps ih => simp [OuMvAlg.runFrom, OuMvAlg.runSt, ih, Nat.add_assoc]

theorem OuMvAlg.runSt_append (A : OuMvAlg) (s : A.State) (ps qs : List Pair) :
    A.runSt s (ps ++ qs) = A.runSt (A.runSt s ps) qs := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem OuMvAlg.runFrom_length (A : OuMvAlg) (s : A.State) (ps : List Pair) :
    (A.runFrom s ps).1.length = ps.length := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => simp [OuMvAlg.runFrom, ih]

theorem OuMvAlg.runFrom_single (A : OuMvAlg) (s : A.State) (p : Pair) :
    A.runFrom s [p] = ([(A.step s p.1 p.2).1.1], (A.step s p.1 p.2).2) := by
  simp [OuMvAlg.runFrom]

/-- The padding pair. -/
def padPair : Pair := (fun _ => false, fun _ => false)

/-- A run of at most `n` pairs, extended to exactly `n`. -/
def padTo (n : ℕ) (ps : List Pair) : List Pair := ps ++ List.replicate (n - ps.length) padPair

theorem padTo_length {n : ℕ} {ps : List Pair} (h : ps.length ≤ n) : (padTo n ps).length = n := by
  simp [padTo]; omega

/-- Correct on every run of exactly `n` pairs ⇒ correct on every run of at most `n`. -/
theorem out_of_full (A : OuMvAlg) (s : A.State) (f : Pair → Bool) (n : ℕ)
    (h : ∀ ps : List Pair, ps.length = n → (A.runFrom s ps).1 = ps.map f)
    (ps : List Pair) (hps : ps.length ≤ n) : (A.runFrom s ps).1 = ps.map f := by
  have := h (padTo n ps) (padTo_length hps)
  rw [padTo, OuMvAlg.runFrom_append, List.map_append] at this
  exact List.append_inj_left this (by simp [OuMvAlg.runFrom_length])

/-- A run cut short costs at most a full one (costs are natural numbers). -/
theorem cost_of_full (A : OuMvAlg) (s : A.State) (T : ℝ) (n : ℕ)
    (h : ∀ ps : List Pair, ps.length = n → ((A.runFrom s ps).2 : ℝ) ≤ T)
    (ps : List Pair) (hps : ps.length ≤ n) : ((A.runFrom s ps).2 : ℝ) ≤ T := by
  have := h (padTo n ps) (padTo_length hps)
  rw [padTo, OuMvAlg.runFrom_append] at this
  push_cast at this
  have : (0 : ℝ) ≤ ((A.runFrom (A.runSt s ps) (List.replicate (n - ps.length) padPair)).2 : ℝ) :=
    Nat.cast_nonneg _
  linarith

/-! ### The restore invariant -/

/-- Block invariant: `s0` is `A`'s state after preprocessing the block, and since the last
restore there were `cnt ≤ n` pairs `seg`, after which the state is `s` and the steps `spent`. -/
def BInv (A : OuMvAlg) (n k1 k2 : ℕ) (Mb : ℕ → ℕ → Bool) (b : ChainBlk A) : Prop :=
  b.s0 = (A.pre k1 k2 n Mb).1 ∧ b.cnt ≤ n ∧
    ∃ seg : List Pair, seg.length = b.cnt ∧ b.s = A.runSt b.s0 seg ∧
      b.spent = (A.runFrom b.s0 seg).2

/-- Every block satisfies the invariant for its block of `M`. -/
def AllInv (A : OuMvAlg) (n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (bs : Blocks A) : Prop :=
  ∀ I J, BInv A n k1 k2 (blockM n k1 k2 M I J) (bs I J)

theorem allInv_pre (A : OuMvAlg) (kb : ℕ) (k1 k2 : ℕ → ℕ) (n : ℕ) (M : ℕ → ℕ → Bool) :
    AllInv A n (k1 n) (k2 n) M ((chainAlg kb k1 k2 A).pre n M).1.2 := by
  intro I J
  exact ⟨rfl, Nat.zero_le _, [], rfl, rfl, rfl⟩

theorem upd2_same {β : Type} (f : ℕ → ℕ → β) (I J : ℕ) (b : β) : upd2 f I J b I J = b := by
  simp [upd2]

theorem upd2_ne {β : Type} (f : ℕ → ℕ → β) (I J : ℕ) (b : β) (I' J' : ℕ)
    (h : ¬ (I' = I ∧ J' = J)) : upd2 f I J b I' J' = f I' J' := by
  simp [upd2, h]

/-- `chainAsk` with a roll back. -/
theorem chainAsk_of_le (A : OuMvAlg) (kb n k1 k2 : ℕ) (bs : Blocks A) (I J : ℕ) (u v : ℕ → Bool)
    (h : n ≤ (bs I J).cnt) : chainAsk A kb n k1 k2 bs I J u v =
      (((A.step (bs I J).s0 u v).1.1, upd2 bs I J ⟨(bs I J).s0, (A.step (bs I J).s0 u v).1.2, 1,
        (A.step (bs I J).s0 u v).2, (bs I J).total + 1⟩),
        (bs I J).spent + kb + (A.step (bs I J).s0 u v).2 + kb * (k1 + k2 + 1)) := by
  simp [chainAsk, h]

/-- `chainAsk` without a roll back. -/
theorem chainAsk_of_lt (A : OuMvAlg) (kb n k1 k2 : ℕ) (bs : Blocks A) (I J : ℕ) (u v : ℕ → Bool)
    (h : ¬ n ≤ (bs I J).cnt) : chainAsk A kb n k1 k2 bs I J u v =
      (((A.step (bs I J).s u v).1.1, upd2 bs I J ⟨(bs I J).s0, (A.step (bs I J).s u v).1.2,
        (bs I J).cnt + 1, (bs I J).spent + (A.step (bs I J).s u v).2, (bs I J).total + 1⟩),
        (A.step (bs I J).s u v).2 + kb * (k1 + k2 + 1)) := by
  simp [chainAsk, h]

/-- `chainAsk` preserves the invariant (`n ≥ 1`). -/
theorem chainAsk_inv (A : OuMvAlg) (kb n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (bs : Blocks A)
    (I J : ℕ) (u v : ℕ → Bool) (hn : 1 ≤ n) (h : AllInv A n k1 k2 M bs) :
    AllInv A n k1 k2 M (chainAsk A kb n k1 k2 bs I J u v).1.2 := by
  intro I' J'
  obtain ⟨h0, hc, seg, hl, hs, hsp⟩ := h I J
  by_cases e : I' = I ∧ J' = J
  · obtain ⟨rfl, rfl⟩ := e
    by_cases hr : n ≤ (bs I' J').cnt
    · rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr]; simp only [upd2_same]
      refine ⟨h0, hn, [(u, v)], rfl, rfl, ?_⟩
      simp [OuMvAlg.runFrom]
    · rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr]; simp only [upd2_same]
      refine ⟨h0, show (bs I' J').cnt + 1 ≤ n by omega, seg ++ [(u, v)], by simp [hl], ?_, ?_⟩
      · rw [OuMvAlg.runSt_append, ← hs]; rfl
      · rw [OuMvAlg.runFrom_append, ← hs, hsp]; simp [OuMvAlg.runFrom]
  · by_cases hr : n ≤ (bs I J).cnt
    · rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr]; simp only [upd2_ne _ _ _ _ _ _ e]; exact h I' J'
    · rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr]; simp only [upd2_ne _ _ _ _ _ _ e]; exact h I' J'

/-- The answer of `chainAsk` is the last output of `A` on a run of at most `n` pairs from the
block's state after preprocessing. -/
theorem chainAsk_out (A : OuMvAlg) (kb n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (bs : Blocks A)
    (I J : ℕ) (u v : ℕ → Bool) (hn : 1 ≤ n) (h : AllInv A n k1 k2 M bs) :
    ∃ seg : List Pair, seg.length + 1 ≤ n ∧
      (A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 (seg ++ [(u, v)])).1 =
        (A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 seg).1 ++
          [(chainAsk A kb n k1 k2 bs I J u v).1.1] := by
  obtain ⟨h0, hc, seg, hl, hs, _⟩ := h I J
  by_cases hr : n ≤ (bs I J).cnt
  · rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr]
    refine ⟨[], by simpa using hn, ?_⟩
    simp [OuMvAlg.runFrom, h0]
  · rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr]
    refine ⟨seg, by omega, ?_⟩
    rw [OuMvAlg.runFrom_append, OuMvAlg.runFrom_single, ← h0, ← hs]

/-- If `A` is correct on every run of at most `n` pairs of every block, `chainAsk` answers
`uᵀ M_IJ v`. -/
theorem chainAsk_correct (A : OuMvAlg) (kb n k1 k2 : ℕ) (M : ℕ → ℕ → Bool) (bs : Blocks A)
    (I J : ℕ) (u v : ℕ → Bool) (hn : 1 ≤ n) (h : AllInv A n k1 k2 M bs)
    (hA : ∀ ps : List Pair, ps.length ≤ n →
      (A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 ps).1 =
        ps.map (fun p => uMv k1 k2 (blockM n k1 k2 M I J) p.1 p.2)) :
    (chainAsk A kb n k1 k2 bs I J u v).1.1 = uMv k1 k2 (blockM n k1 k2 M I J) u v := by
  obtain ⟨seg, hl, he⟩ := chainAsk_out A kb n k1 k2 M bs I J u v hn h
  rw [hA _ (by simp; omega), hA _ (by omega), List.map_append] at he
  have := List.append_inj_right' he (by simp)
  simpa using this.symm

/-! ### The potential -/

/-- Potential of a block: `(2T + kb)·cnt − n·spent`. -/
noncomputable def blkPot {A : OuMvAlg} (kb n : ℕ) (T : ℝ) (b : ChainBlk A) : ℝ :=
  (2 * T + kb) * b.cnt - n * b.spent

/-- Potential of the instances: the sum over the `nb1 × nb2` blocks. -/
noncomputable def pot {A : OuMvAlg} (kb n nb1 nb2 : ℕ) (T : ℝ) (bs : Blocks A) : ℝ :=
  ∑ I ∈ Finset.range nb1, ∑ J ∈ Finset.range nb2, blkPot kb n T (bs I J)

theorem sum_upd2 {β : Type} (f : ℕ → ℕ → β) (φ : β → ℝ) (a b I J : ℕ) (hI : I < a)
    (hJ : J < b) (x : β) :
    ∑ I' ∈ Finset.range a, ∑ J' ∈ Finset.range b, φ (upd2 f I J x I' J') =
      ∑ I' ∈ Finset.range a, ∑ J' ∈ Finset.range b, φ (f I' J') + (φ x - φ (f I J)) := by
  have e : ∀ I' J', φ (upd2 f I J x I' J') =
      φ (f I' J') + if J' = J then (if I' = I then φ x - φ (f I J) else 0) else 0 := by
    intro I' J'
    by_cases h1 : I' = I <;> by_cases h2 : J' = J <;> simp [upd2, h1, h2]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, hJ, hI, ite_true]

/-- Amortised cost of one pair: `n·cost + Ψ' ≤ Ψ + D`, `D = 2T + kb + n·kb·(k1+k2+1)`, for a
block inside the `nb1 × nb2` grid whose runs of at most `n` pairs cost at most `T`. -/
theorem chainAsk_amort (A : OuMvAlg) (kb n k1 k2 nb1 nb2 : ℕ) (T : ℝ) (M : ℕ → ℕ → Bool)
    (bs : Blocks A) (I J : ℕ) (u v : ℕ → Bool) (hI : I < nb1) (hJ : J < nb2)
    (h : AllInv A n k1 k2 M bs)
    (hT : ∀ ps : List Pair, ps.length ≤ n →
      ((A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 ps).2 : ℝ) ≤ T) :
    (n : ℝ) * (chainAsk A kb n k1 k2 bs I J u v).2 +
        pot kb n nb1 nb2 T (chainAsk A kb n k1 k2 bs I J u v).1.2 ≤
      pot kb n nb1 nb2 T bs + (2 * T + kb + n * kb * (k1 + k2 + 1)) := by
  obtain ⟨h0, hc, seg, hl, hs, hsp⟩ := h I J
  have hspT : ((bs I J).spent : ℝ) ≤ T := by
    rw [hsp, h0]; exact hT seg (by omega)
  by_cases hr : n ≤ (bs I J).cnt
  · rw [chainAsk_of_le _ _ _ _ _ _ _ _ _ _ hr]
    unfold pot; rw [sum_upd2 _ (blkPot kb n T) _ _ _ _ hI hJ]; simp only [blkPot]
    have hcn : (bs I J).cnt = n := le_antisymm hc hr
    rw [hcn]
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hspT hn0]
  · rw [chainAsk_of_lt _ _ _ _ _ _ _ _ _ _ hr]
    unfold pot; rw [sum_upd2 _ (blkPot kb n T) _ _ _ _ hI hJ]; simp only [blkPot]
    push_cast
    ring_nf
    linarith

/-- The potential is at least `−n·B·T` under the invariant (`T ≥ 0`). -/
theorem pot_ge (A : OuMvAlg) (kb n k1 k2 nb1 nb2 : ℕ) (T : ℝ) (M : ℕ → ℕ → Bool)
    (bs : Blocks A) (h : AllInv A n k1 k2 M bs) (hT0 : 0 ≤ T)
    (hT : ∀ I J, ∀ ps : List Pair, ps.length ≤ n →
      ((A.runFrom (A.pre k1 k2 n (blockM n k1 k2 M I J)).1 ps).2 : ℝ) ≤ T) :
    -((n : ℝ) * (nb1 * nb2) * T) ≤ pot kb n nb1 nb2 T bs := by
  have hb : ∀ I J, -((n : ℝ) * T) ≤ blkPot kb n T (bs I J) := by
    intro I J
    obtain ⟨h0, _, seg, hl, _, hsp⟩ := h I J
    have hspT : ((bs I J).spent : ℝ) ≤ T := by rw [hsp, h0]; exact hT I J seg (by omega)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ (bs I J).cnt := Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ kb := Nat.cast_nonneg _
    unfold blkPot
    nlinarith [mul_le_mul_of_nonneg_left hspT hn0, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * T + kb) hc0]
  have := Finset.sum_le_sum (fun I (_ : I ∈ Finset.range nb1) =>
    Finset.sum_le_sum (fun J (_ : J ∈ Finset.range nb2) => hb I J))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  unfold pot
  nlinarith [this]

theorem pot_pre (A : OuMvAlg) (kb : ℕ) (k1 k2 : ℕ → ℕ) (n nb1 nb2 : ℕ) (T : ℝ)
    (M : ℕ → ℕ → Bool) : pot kb n nb1 nb2 T ((chainAlg kb k1 k2 A).pre n M).1.2 = 0 := by
  simp [pot, blkPot, chainAlg]

end RangeLIS.Lower.Infer
