import RangeLIS.GapRun
import RangeLIS.SqrtIndelComp
import RangeLIS.TreeAlg

/-!
# The capped structure `TT` under insertions and deletions: correctness, steps, memory
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg TreeAlg

theorem tcMoves_spec (τ : ℕ) (a : Arr) : ∀ (ws pre : Moves),
    (tcMoves τ (treeCap τ a pre) ws).val = treeCap τ a (pre ++ ws) ∧
      (tcMoves τ (treeCap τ a pre) ws).cost + tcTotal τ a pre = tcTotal τ a (pre ++ ws) + ws.length + 1
  | [], pre => by simp [tcMoves]; omega
  | m :: ws, pre => by
    have h1 := treeCap_append τ a pre m
    have h2 := tcTotal_append τ a pre m
    obtain ⟨a1, a2⟩ := tcMoves_spec τ a ws (pre ++ [m])
    simp only [tcMoves, val_bind, cost_bind, cost_tick, ← h1]
    rw [List.append_assoc, List.singleton_append] at a1 a2
    refine ⟨a1, ?_⟩
    simp only [List.length_cons]
    omega

/-- **A run**: the slots and the tree, each after its own operations; the steps. -/
theorem ttiRun_spec {τ n s H : ℕ} (hf : Fits n s H) (a : Arr) : ∀ (ops : List Op) {xs : List ℤ} {G : GapSt} (pre : Moves),
    GInv n s H xs G →
    ttiRun τ ⟨G, treeCap τ a pre⟩ ops = ⟨gapRun G ops, treeCap τ a (pre ++ gapMoves G ops)⟩ ∧
      ttiTotal τ ⟨G, treeCap τ a pre⟩ ops + tcTotal τ a pre ≤
        tcTotal τ a (pre ++ gapMoves G ops) + 17 * (gapMoves G ops).length + ops.length * (H + 3)
  | [], xs, G, pre, h => by simp [ttiRun, gapRun, gapMoves, ttiTotal]
  | o :: ops, xs, G, pre, h => by
    obtain ⟨a1, -, -, a4⟩ := gapStep_spec hf h o
    obtain ⟨b1, b2⟩ := tcMoves_spec τ a (gapStep G o).val.2 pre
    have hv : (ttiStep τ ⟨G, treeCap τ a pre⟩ o).val = ⟨(gapStep G o).val.1, treeCap τ a (pre ++ (gapStep G o).val.2)⟩ := by
      simp only [ttiStep, val_bind, val_pure, b1]
    have hc : (ttiStep τ ⟨G, treeCap τ a pre⟩ o).cost =
        1 + ((gapStep G o).cost + (tcMoves τ (treeCap τ a pre) (gapStep G o).val.2).cost) := by
      simp only [ttiStep, cost_bind, cost_tick, cost_pure]; omega
    obtain ⟨c1, c2⟩ := ttiRun_spec hf a ops (pre ++ (gapStep G o).val.2) a1
    rw [List.append_assoc] at c1 c2
    constructor
    · have : ttiRun τ ⟨G, treeCap τ a pre⟩ (o :: ops) = ttiRun τ (ttiStep τ ⟨G, treeCap τ a pre⟩ o).val ops := rfl
      rw [this, hv, c1]; rfl
    · rw [ttiTotal, hv, hc, gapMoves, List.length_append, List.length_cons, Nat.succ_mul ops.length]
      omega

section
variable (τ : ℕ) {n : ℕ} {xs : List ℤ}

/-- The slots after preprocessing. -/
def start (n : ℕ) (xs : List ℤ) : GapSt := (gapBuild n (slotS n) (slotH n) xs).val

theorem size_eq {m : ℕ} (h : 1 ≤ m) : Nat.size m = Nat.log 2 m + 1 := by
  refine le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) m)) ?_
  exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))

theorem slotNums_spec (n : ℕ) : (slotNums n).val = (slotS n, slotH n) ∧ (slotNums n).cost ≤ 2 * lg n + 5 := by
  obtain ⟨a1, a2⟩ := digitsS_spec (n + 2)
  have hL : Nat.size (n + 2) = lg n := size_eq (by omega)
  rw [hL] at a1 a2
  obtain ⟨b1, b2⟩ := digitsS_spec (n / lg n)
  have hs : max 1 (Nat.size (n / lg n)) = slotH n := by
    rcases Nat.eq_zero_or_pos (n / lg n) with h | h
    · simp [slotH, h]
    · rw [size_eq h]; unfold slotH; omega
  have h1 := slotH_le n
  simp only [slotNums, val_bind, val_pure, cost_bind, cost_tick, cost_pure, a1, b1, hs]
  exact ⟨rfl, by omega⟩

theorem gapStart_val (n : ℕ) (xs : List ℤ) : (gapStart n xs).val = start n xs := by
  simp only [gapStart, val_bind, (slotNums_spec n).1]; rfl

theorem start_s (n : ℕ) (xs : List ℤ) : (start n xs).s = slotS n := rfl

/-- The array after preprocessing. -/
def startArr (n : ℕ) (xs : List ℤ) : Arr := slots (slotS n) (start n xs).lay

theorem start_inv (hx : xs.length ≤ n) : GInv n (slotS n) (slotH n) xs (start n xs) := (gapBuild_spec (fits n) hx).1

theorem length_startArr (hx : xs.length ≤ n) : (startArr n xs).length = slotN n := slotLen (start_inv hx)

theorem cells_start (hx : xs.length ≤ n) : (cellsLay (slotS n) (start n xs).lay []).val = startArr n xs := by
  rw [(cellsLay_spec [] (start_inv hx).good).1, List.append_nil]; rfl

theorem moves_le (hx : xs.length ≤ n) (ops : List Op) :
    (gapMoves (start n xs) ops).length ≤ ops.length * (5 * lg n ^ 2) := by
  have h1 := (gapRun_spec (fits n) ops (start_inv hx)).2.2
  rw [show pot (slotS n) (slotH n) (start n xs).lay = 0 from (gapBuild_spec (fits n) hx).2.1] at h1
  have h2 := Nat.mul_le_mul_left ops.length (perOp_le n)
  omega

theorem ttiStart_val (hx : xs.length ≤ n) : (ttiStart τ n xs).val = ⟨start n xs, treeCap τ (startArr n xs) []⟩ := by
  have h := cells_start hx
  simp only [ttiStart, val_bind, val_pure, gapStart_val, start_s, h]
  rfl

/-- Preprocessing the slots and the array. -/
theorem prep_le (hx : xs.length ≤ n) :
    (gapStart n xs).cost + (cellsLay (slotS n) (start n xs).lay []).cost + 1 ≤ 3 * n + 9 * slotN n := by
  have h0 : (gapStart n xs).cost ≤ 2 * lg n + 6 + (gapBuild n (slotS n) (slotH n) xs).cost := by
    have := (slotNums_spec n).2
    simp only [gapStart, cost_bind, cost_tick, (slotNums_spec n).1]; omega
  have h7 : 2 * lg n ≤ slotN n := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := (gapBuild_spec (fits n) hx).2.2
  have h2 := (cellsLay_spec [] (start_inv hx).good).2
  have h3 := two_le_lg n
  have h4 : slotH n < 2 ^ slotH n := Nat.lt_two_pow_self
  have h5 : 4 * 2 ^ slotH n ≤ slotN n := Nat.mul_le_mul_right _ (by unfold slotS; omega)
  have h6 : (slotS n + 3) * 2 ^ slotH n = slotN n + 3 * 2 ^ slotH n := by unfold slotN; ring
  omega

theorem tti_exact (hx : xs.length ≤ n) (ops : List Op) (l r : ℕ) :
    (ttiQuery (ttiRun τ (ttiStart τ n xs).val ops) l r).val = min (listLis (applyOps n xs ops) l r) τ ∧
      (ttiQuery (ttiRun τ (ttiStart τ n xs).val ops) l r).cost ≤ 1000 * lg n ^ 2 := by
  obtain ⟨a1, a2, -⟩ := gapRun_spec (fits n) ops (start_inv hx)
  rw [ttiStart_val τ hx, (ttiRun_spec (fits n) _ ops [] (start_inv hx)).1, List.nil_append]
  obtain ⟨h, hc⟩ := gapRange_spec a1 l r
  have h2 := two_le_lg n
  have h3 := slotH_le n
  have h5 : 2 * lg n ≤ lg n ^ 2 := by nlinarith
  simp only [ttiQuery, val_bind, cost_bind, cost_tick]
  rcases h with ⟨h, h'⟩ | ⟨p, q, h, -, hq, h'⟩
  · rw [h, h']; exact ⟨by simp, by simp only [cost_pure]; omega⟩
  · rw [h]
    refine ⟨?_, ?_⟩
    · rw [treeCap_exact, ← h', ← a2]; rfl
    · have h6 := treeCap_query_cost τ (startArr n xs) (gapMoves (start n xs) ops) p q
      rw [length_startArr hx, lgn_slot] at h6
      have h7 : lg (slotN n) ^ 2 ≤ (3 * lg n) ^ 2 := Nat.pow_le_pow_left (lg_slotN n) 2
      have h8 : cWin + 1 = 101 := by decide
      rw [h8] at h6
      have h9 : (3 * lg n) ^ 2 = 9 * lg n ^ 2 := by ring
      dsimp only
      omega
where lgn_slot : lgn (slotN n) = lg (slotN n) := rfl

theorem pow_slot (n k : ℕ) : lg (slotN n) ^ k ≤ 3 ^ k * lg n ^ k := by
  rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (lg_slotN n) k

theorem tti_build (hx : xs.length ≤ n) : (ttiStart τ n xs).cost ≤ 10 ^ 9 * (n + 1) * lg n ^ 4 := by
  have h1 := prep_le hx
  have h2 := treeCap_build_cost τ (startArr n xs)
  rw [length_startArr hx] at h2
  have h3 := slotN_succ_le n
  have e : (ttiStart τ n xs).cost = 1 + ((gapStart n xs).cost +
      ((cellsLay (slotS n) (start n xs).lay []).cost + (tcBuild τ (startArr n xs)).cost)) := by
    rw [← cells_start hx]; simp only [ttiStart, cost_bind, cost_tick, cost_pure, gapStart_val, start_s, Nat.add_zero]
  have c1 : cBuild ≤ 300000 := by decide
  have h4 : cBuild * (slotN n + 1) * lgn (slotN n) ^ 4 ≤ 300000 * (9 * (n + 1)) * (3 ^ 4 * lg n ^ 4) := by
    gcongr; exact pow_slot n 4
  have h5 : 1 ≤ lg n ^ 4 := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have h6 : (n + 1) * 1 ≤ (n + 1) * lg n ^ 4 := Nat.mul_le_mul_left _ h5
  calc _ ≤ 100 * ((n + 1) * lg n ^ 4) + 300000 * (9 * (n + 1)) * (3 ^ 4 * lg n ^ 4) := by omega
    _ = 218700100 * ((n + 1) * lg n ^ 4) := by ring
    _ ≤ 10 ^ 9 * ((n + 1) * lg n ^ 4) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

theorem tti_total (hx : xs.length ≤ n) (ops : List Op) :
    ttiTotal τ (ttiStart τ n xs).val ops ≤ ops.length * (10 ^ 9 * (τ + 1) * lg n ^ 7) := by
  have h1 := (ttiRun_spec (τ := τ) (fits n) (startArr n xs) ops [] (start_inv hx)).2
  rw [List.nil_append, ← ttiStart_val τ hx] at h1
  have h2 := treeCap_total τ (startArr n xs) (gapMoves (start n xs) ops)
  rw [length_startArr hx] at h2
  have h3 := moves_le hx ops
  have c1 : cTotal ≤ 300000 := by decide
  have h4 : cTotal * (τ + 1) * lgn (slotN n) ^ 5 ≤ 300000 * (τ + 1) * (3 ^ 5 * lg n ^ 5) := by
    gcongr; exact pow_slot n 5
  have h5 : 1 ≤ (τ + 1) * lg n ^ 5 := Nat.mul_pos (by omega) (pow_pos (by have := two_le_lg n; omega) _)
  have h6 : slotH n + 3 ≤ lg n ^ 2 * 2 := by have := two_le_lg n; have := slotH_le n; nlinarith
  calc _ ≤ (gapMoves (start n xs) ops).length * (cTotal * (τ + 1) * lgn (slotN n) ^ 5 + 17) + ops.length * (slotH n + 3) := by
        rw [Nat.mul_add]; omega
    _ ≤ ops.length * (5 * lg n ^ 2) * (300000 * (τ + 1) * (3 ^ 5 * lg n ^ 5) + 17 * ((τ + 1) * lg n ^ 5)) +
        ops.length * (lg n ^ 2 * 2 * ((τ + 1) * lg n ^ 5)) := by
        refine Nat.add_le_add (Nat.mul_le_mul h3 (Nat.add_le_add h4 (by omega))) (Nat.mul_le_mul_left _ ?_)
        exact h6.trans (Nat.le_mul_of_pos_right _ h5)
    _ = ops.length * (364500087 * ((τ + 1) * lg n ^ 7)) := by ring
    _ ≤ ops.length * (10 ^ 9 * ((τ + 1) * lg n ^ 7)) := by gcongr; norm_num
    _ = _ := by ring

theorem lay_cells_le (hx : xs.length ≤ n) (ops : List Op) : (gapRun (start n xs) ops).lay.cells ≤ n + 2 * slotN n := by
  have h1 := (gapRun_spec (fits n) ops (start_inv hx)).1
  have h2 := cells_le h1.good
  have h3 := h1.cnt
  have h4 := h1.len
  have h5 : 4 * 2 ^ slotH n ≤ slotN n := Nat.mul_le_mul_right _ (by have := two_le_lg n; unfold slotS; omega)
  omega

theorem tti_memory (hx : xs.length ≤ n) (ops : List Op) : ttiMemory τ n xs ops ≤ 10 ^ 9 * (n + 1) * lg n ^ 5 := by
  have h1 := lay_cells_le hx ops
  have h2 := treeCap_memory τ (startArr n xs) (gapMoves (start n xs) ops)
  rw [length_startArr hx] at h2
  have h3 := slotN_succ_le n
  have e : ttiMemory τ n xs ops =
      tcMemory τ (startArr n xs) (gapMoves (start n xs) ops) + (gapRun (start n xs) ops).lay.cells := by
    simp only [ttiMemory, gapStart_val, start_s, cells_start hx]
  have c1 : cMemory ≤ 300000 := by decide
  have h4 : cMemory * (slotN n + 1) * lgn (slotN n) ^ 5 ≤ 300000 * (9 * (n + 1)) * (3 ^ 5 * lg n ^ 5) := by
    gcongr; exact pow_slot n 5
  have h5 : 1 ≤ lg n ^ 5 := Nat.one_le_pow _ _ (by have := two_le_lg n; omega)
  have h6 : (n + 1) * 1 ≤ (n + 1) * lg n ^ 5 := Nat.mul_le_mul_left _ h5
  calc _ ≤ 100 * ((n + 1) * lg n ^ 5) + 300000 * (9 * (n + 1)) * (3 ^ 5 * lg n ^ 5) := by omega
    _ = 656100100 * ((n + 1) * lg n ^ 5) := by ring
    _ ≤ 10 ^ 9 * ((n + 1) * lg n ^ 5) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

end

end RangeLIS.Gap
