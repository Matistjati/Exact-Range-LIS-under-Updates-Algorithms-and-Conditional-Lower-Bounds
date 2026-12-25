import RangeLIS.GapRateDefs
import RangeLIS.GapTT

/-!
# The structure of R4 and R6 under insertions and deletions: reduction to the array

A list `h` of operations on the list becomes a list `lowL G h` of operations on the array. For the operations that an adversary
asks for when all answers are exact it is a fixed list, so the theorem for arrays is used only for adversaries that do
not react (`fixedAdv`).
-/

namespace RangeLIS.Gap

open Steps SqrtIndel PivotAlg TreePivot Adaptive Headline Finset

variable (P : PrefixAlg) (τ R : ℕ)

/-! ### The operations on the array -/

def asAOp (m : ℕ × Option ℤ) : AOp := .upd m.1 m.2

/-- One operation on the list as operations on the array. -/
def low1 (G : GapSt) : LOp → List AOp
  | .upd o => (gapStep G o).val.2.map asAOp
  | .qry l r => match (gapRange G l r).val with
    | none => []
    | some pq => [.qry pq.1 pq.2]

def lowL (G : GapSt) : List LOp → List AOp
  | [] => []
  | o :: h => low1 G o ++ lowL (gapRun G (lups [o])) h

theorem ups_append (a b : List AOp) : ups (a ++ b) = ups a ++ ups b := List.filterMap_append

theorem lups_append (a b : List LOp) : lups (a ++ b) = lups a ++ lups b := List.filterMap_append

theorem gapRun_append (G : GapSt) (a b : List Op) : gapRun G (a ++ b) = gapRun (gapRun G a) b := by simp [gapRun]

theorem ups_asAOp (ws : Moves) : ups (ws.map asAOp) = ws := by
  induction ws with
  | nil => rfl
  | cons m ws ih => rw [List.map_cons, ← List.singleton_append, ups_append, ih]; rfl

theorem ups_low1 (G : GapSt) (o : LOp) : ups (low1 G o) = gapMoves G (lups [o]) := by
  cases o with
  | upd o => rw [low1, ups_asAOp]; simp [lups, LOp.asUpd, gapMoves]
  | qry l r => rw [low1]; split <;> rfl

theorem lowL_append (a b : List LOp) : ∀ G, lowL G (a ++ b) = lowL G a ++ lowL (gapRun G (lups a)) b := by
  induction a with
  | nil => intro G; rfl
  | cons o a ih =>
    intro G
    rw [List.cons_append, lowL, ih, lowL, List.append_assoc, ← gapRun_append, ← lups_append, List.singleton_append]

theorem ups_lowL (h : List LOp) : ∀ G, ups (lowL G h) = gapMoves G (lups h) := by
  induction h with
  | nil => intro G; rfl
  | cons o h ih =>
    intro G
    rw [lowL, ups_append, ups_low1, ih, ← gapMoves_append, ← lups_append, List.singleton_append]

theorem length_low1 (G : GapSt) (o : LOp) : (low1 G o).length ≤ (gapMoves G (lups [o])).length + 1 := by
  cases o with
  | upd o => rw [low1, List.length_map]; simp [lups, LOp.asUpd, gapMoves]
  | qry l r => rw [low1]; split <;> simp

theorem length_lowL (h : List LOp) : ∀ G, (lowL G h).length ≤ (gapMoves G (lups h)).length + h.length := by
  induction h with
  | nil => intro G; simp [lowL]
  | cons o h ih =>
    intro G
    have h1 := ih (gapRun G (lups [o]))
    have h2 := length_low1 G o
    rw [show lups (o :: h) = lups [o] ++ lups h from lups_append [o] h, gapMoves_append, lowL]
    simp only [List.length_append, List.length_cons]; omega

/-! ### The state of the array structure -/

/-- The steps of the assignments `ws`, one by one. -/
def tpSum : TPState P → Moves → ℕ
  | _, [] => 0
  | S, m :: ws => (tpAssign P τ S m.1 m.2).cost + tpSum (tpAssign P τ S m.1 m.2).val ws

def tpFold (S : TPState P) (ws : Moves) : TPState P := ws.foldl (fun S po => (tpAssign P τ S po.1 po.2).val) S

theorem tpMoves_spec : ∀ (ws : Moves) (S : TPState P),
    (tpMoves P τ S ws).val = tpFold P τ S ws ∧ (tpMoves P τ S ws).cost = tpSum P τ S ws + ws.length + 1
  | [], S => ⟨rfl, by simp [tpMoves, tpSum]⟩
  | m :: ws, S => by
    obtain ⟨a1, a2⟩ := tpMoves_spec ws (tpAssign P τ S m.1 m.2).val
    simp only [tpMoves, val_bind, cost_bind, cost_tick, a1, a2, tpSum, List.length_cons]
    exact ⟨rfl, by omega⟩

theorem tpFold_append (S : TPState P) (a b : Moves) : tpFold P τ S (a ++ b) = tpFold P τ (tpFold P τ S a) b := by
  simp [tpFold]

theorem tpSum_append (a b : Moves) : ∀ S : TPState P,
    tpSum P τ S (a ++ b) = tpSum P τ S a + tpSum P τ (tpFold P τ S a) b := by
  induction a with
  | nil => intro S; simp [tpSum, tpFold]
  | cons m a ih => intro S; rw [List.cons_append, tpSum, ih, tpSum, Nat.add_assoc]; rfl

theorem tpState_eq (a : Arr) (S : Finset ℕ) (h : List AOp) :
    tpState P τ R a S h = tpFold P τ (tpBuild P τ R (S.sort (· ≤ ·)) a).val (ups h) := rfl

section
variable {n : ℕ} {xs : List ℤ}

theorem tpiBuild_val (hx : xs.length ≤ n) (zs : List ℕ) : (tpiBuild P τ R n zs xs).val =
    ⟨start n xs, (tpBuild P τ R zs (startArr n xs)).val⟩ := by
  simp only [tpiBuild, val_bind, val_pure, gapStart_val, start_s, cells_start hx]

/-- **The state**: the slots after the operations on the list, the array structure after those on the array. -/
theorem tpiState_eq (hx : xs.length ≤ n) (S : Finset ℕ) (h : List LOp) : tpiState P τ R n xs S h =
    ⟨gapRun (start n xs) (lups h), tpState P τ R (startArr n xs) S (lowL (start n xs) h)⟩ := by
  rw [tpState_eq, ups_lowL, tpiState, tpiBuild_val P τ R hx]
  generalize (tpBuild P τ R (S.sort (· ≤ ·)) (startArr n xs)).val = B
  generalize start n xs = G
  generalize lups h = ops
  induction ops generalizing G B with
  | nil => rfl
  | cons o ops ih =>
    have : (tpiStep P τ ⟨G, B⟩ o).val = ⟨(gapStep G o).val.1, tpFold P τ B (gapStep G o).val.2⟩ := by
      simp only [tpiStep, val_bind, val_pure, (tpMoves_spec P τ _ _).1]
    rw [List.foldl_cons, this, ih, gapMoves, tpFold_append]; rfl

/-- The current array holds the current list. -/
theorem cur_low (hx : xs.length ≤ n) (h : List LOp) : cur (startArr n xs) (lowL (start n xs) h) =
    slots (slotS n) (gapRun (start n xs) (lups h)).lay := by
  rw [cur, ups_lowL]; exact (gapRun_spec (fits n) (lups h) (start_inv hx)).2.1

theorem run_inv (hx : xs.length ≤ n) (h : List LOp) :
    GInv n (slotS n) (slotH n) (applyOps n xs (lups h)) (gapRun (start n xs) (lups h)) :=
  (gapRun_spec (fits n) (lups h) (start_inv hx)).1

theorem valid_low1 (hx : xs.length ≤ n) (h : List LOp) (o : LOp) :
    ∀ a ∈ low1 (gapRun (start n xs) (lups h)) o, Valid5 (startArr n xs) a := by
  intro a ha
  cases o with
  | upd o => obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha; trivial
  | qry l r =>
    rcases (gapRange_spec (run_inv hx h) l r).1 with ⟨h1, -⟩ | ⟨p, q, h1, h2, h3, -⟩
    · simp [low1, h1] at ha
    · simp only [low1, h1, List.mem_singleton] at ha
      subst ha
      rw [slotLen (run_inv hx h)] at h3
      exact ⟨h2, by rwa [length_startArr hx]⟩

theorem valid_low (hx : xs.length ≤ n) (h : List LOp) : ∀ a ∈ lowL (start n xs) h, Valid5 (startArr n xs) a := by
  induction h using List.reverseRecOn with
  | nil => intro a ha; simp [lowL] at ha
  | append_singleton h o ih =>
    intro a ha
    rw [lowL_append, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ih a ha
    · refine valid_low1 hx h o a ?_
      simpa [lowL] using ha

/-- The answer to a query, from the array structure. -/
theorem tpiAns_qry (hx : xs.length ≤ n) (S : Finset ℕ) (h : List LOp) (l r : ℕ) :
    (low1 (gapRun (start n xs) (lups h)) (.qry l r) = [] ∧ tpiAns P τ R n xs S h (.qry l r) = loracle n xs h (.qry l r)) ∨
    ∃ p q, low1 (gapRun (start n xs) (lups h)) (.qry l r) = [.qry p q] ∧
      tpiAns P τ R n xs S h (.qry l r) = tpAns P τ R (startArr n xs) S (lowL (start n xs) h) (.qry p q) ∧
      loracle n xs h (.qry l r) = oracle (startArr n xs) (lowL (start n xs) h) (.qry p q) := by
  rcases (gapRange_spec (run_inv hx h) l r).1 with ⟨h1, h2⟩ | ⟨p, q, h1, h2, h3, h4⟩
  · left
    refine ⟨by simp [low1, h1], ?_⟩
    simp only [tpiAns, loracle, tpiState_eq P τ R hx, tpiQuery, val_bind, h1, h2, val_pure]
  · right
    refine ⟨p, q, by simp [low1, h1], ?_, ?_⟩
    · simp only [tpiAns, tpAns, tpiState_eq P τ R hx, tpiQuery, val_bind, h1]
    · simp only [loracle, oracle, cur_low hx, h4]

/-! ### An adversary that does not react -/

def fixedAdv (L : List AOp) (seen : List ℕ) : AOp := L.getD seen.length (.upd 0 none)

theorem fixed_hist (L : List AOp) (ans : List AOp → AOp → ℕ) : ∀ i ≤ L.length, hist (fixedAdv L) ans i = L.take i
  | 0, _ => rfl
  | i + 1, h => by
    have h1 := fixed_hist L ans i (by omega)
    have h2 : opAt (fixedAdv L) ans i = L[i] := by
      rw [opAt, fixedAdv, List.length_map, length_trace, List.getD_eq_getElem _ _ (by omega)]
    rw [hist, trace_succ, List.map_append, ← hist, h1, h2, List.take_succ_eq_append_getElem (by omega)]; rfl

theorem fixed_op (L : List AOp) (ans : List AOp → AOp → ℕ) {i : ℕ} (h : i < L.length) :
    opAt (fixedAdv L) ans i = L[i] := by
  rw [opAt, fixedAdv, List.length_map, length_trace, List.getD_eq_getElem _ _ h]

theorem fixed_valid (hx : xs.length ≤ n) (h : List LOp) (seen : List ℕ) :
    Valid5 (startArr n xs) (fixedAdv (lowL (start n xs) h) seen) := by
  unfold fixedAdv
  rcases Nat.lt_or_ge seen.length (lowL (start n xs) h).length with h1 | h1
  · rw [List.getD_eq_getElem _ _ h1]; exact valid_low hx h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ h1]; trivial

theorem hist_succ' (adv : List ℕ → LOp) (ans : List LOp → LOp → ℕ) (t : ℕ) :
    hist adv ans (t + 1) = hist adv ans t ++ [opAt adv ans t] := by
  rw [hist, trace_succ, List.map_append]; rfl

theorem hist_prefix (adv : List ℕ → LOp) (ans : List LOp → LOp → ℕ) {t u : ℕ} (h : t ≤ u) :
    hist adv ans t <+: hist adv ans u := by
  induction u, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ u _ ih => rw [hist_succ']; exact ih.trans (List.prefix_append _ _)

theorem length_hist' (adv : List ℕ → LOp) (ans : List LOp → LOp → ℕ) (t : ℕ) : (hist adv ans t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ', List.length_append, ih]; rfl

/-- **If the array structure answers the fixed operations right, the list structure answers the adversary right.** -/
theorem right_of_low (hx : xs.length ≤ n) (adv : List ℕ → LOp) (S : Finset ℕ) (T : ℕ)
    (hw : ¬ Wrong (fixedAdv (lowL (start n xs) (hist adv (loracle n xs) T))) (tpAns P τ R (startArr n xs))
      (oracle (startArr n xs)) S (lowL (start n xs) (hist adv (loracle n xs) T)).length) :
    ∀ t < T, tpiAns P τ R n xs S (hist adv (loracle n xs) t) (opAt adv (loracle n xs) t) =
      loracle n xs (hist adv (loracle n xs) t) (opAt adv (loracle n xs) t) := by
  intro t ht
  set H := hist adv (loracle n xs)
  set L := lowL (start n xs) (H T) with hL
  cases ho : opAt adv (loracle n xs) t with
  | upd o => rfl
  | qry l r =>
    rcases tpiAns_qry P τ R hx S (H t) l r with ⟨-, h2⟩ | ⟨p, q, h1, h2, h3⟩
    · exact h2
    · have h4 : lowL (start n xs) (H t) ++ [.qry p q] <+: L := by
        obtain ⟨Y, hY⟩ := hist_prefix adv (loracle n xs) (show t + 1 ≤ T from ht)
        refine ⟨lowL (gapRun (start n xs) (lups (H (t + 1)))) Y, ?_⟩
        rw [hL, show H T = H (t + 1) ++ Y from hY.symm, lowL_append, show H (t + 1) = H t ++ [opAt adv (loracle n xs) t] from
          hist_succ' _ _ _, lowL_append (H t), ho]
        simp [lowL, h1]
      obtain ⟨Y, hY⟩ := h4
      set A := lowL (start n xs) (H t) with hA
      have h5 : A.length < L.length := by rw [← hY]; simp
      have h6 : L.take A.length = A := by rw [← hY]; simp
      have h7 : L[A.length] = .qry p q := by simp [← hY]
      have h8 := not_exists.1 hw A.length
      rw [not_and, not_not] at h8
      have h9 := h8 h5
      rw [fixed_hist _ _ _ h5.le, fixed_op _ _ h5, h6, h7] at h9
      rw [h2, h3, h9]

/-! ### Steps -/

/-- The steps of the updates in a fixed list of operations. -/
def listSum (S : Finset ℕ) (n : ℕ) (xs : List ℤ) (h : List LOp) : ℕ :=
  ∑ i ∈ Finset.range h.length, tpiSteps P τ R n xs S (h.take i) (h.getD i (.qry 0 0))

theorem listSum_snoc (S : Finset ℕ) (h : List LOp) (o : LOp) :
    listSum P τ R S n xs (h ++ [o]) = listSum P τ R S n xs h + tpiSteps P τ R n xs S h o := by
  rw [listSum, List.length_append, List.length_singleton, sum_range_succ]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h1 := mem_range.1 hi
    rw [List.take_append_of_le_length h1.le, List.getD_append _ _ _ _ h1]
  · simp

theorem tpiTotal_eq (adv : List ℕ → LOp) (S : Finset ℕ) (t : ℕ) :
    tpiTotal P τ R n xs adv S t = listSum P τ R S n xs (hist adv (tpiAns P τ R n xs S) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ', listSum_snoc, ← ih, tpiTotal, sum_range_succ]; rfl

/-- **The steps for any operations**: those of the assignments to the array, and a little for each of them. -/
theorem listSum_le (hx : xs.length ≤ n) (S : Finset ℕ) (h : List LOp) : listSum P τ R S n xs h ≤
    tpSum P τ (tpBuild P τ R (S.sort (· ≤ ·)) (startArr n xs)).val (gapMoves (start n xs) (lups h)) +
      17 * (gapMoves (start n xs) (lups h)).length + (lups h).length * (slotH n + 3) := by
  induction h using List.reverseRecOn with
  | nil => simp [listSum]
  | append_singleton h o ih =>
    rw [listSum_snoc, lups_append, gapMoves_append, tpSum_append]
    cases o with
    | qry l r =>
      have : tpiSteps P τ R n xs S h (.qry l r) = 0 := rfl
      have h1 : lups [LOp.qry l r] = [] := rfl
      simp only [this, h1, gapMoves, List.length_append, List.length_nil, tpSum, Nat.add_zero]; exact ih
    | upd o =>
      have h1 := (gapStep_spec (fits n) (run_inv hx h) o).2.2.2
      have h2 := (tpMoves_spec P τ (gapStep (gapRun (start n xs) (lups h)) o).val.2
        (tpState P τ R (startArr n xs) S (lowL (start n xs) h))).2
      have h3 : tpiSteps P τ R n xs S h (.upd o) = 1 + ((gapStep (gapRun (start n xs) (lups h)) o).cost +
          (tpMoves P τ (tpState P τ R (startArr n xs) S (lowL (start n xs) h))
            (gapStep (gapRun (start n xs) (lups h)) o).val.2).cost) := by
        simp only [tpiSteps, tpiState_eq P τ R hx, tpiStep, cost_bind, cost_tick, cost_pure]; omega
      have h4 : gapMoves (gapRun (start n xs) (lups h)) (lups [.upd o]) =
          (gapStep (gapRun (start n xs) (lups h)) o).val.2 := by simp [lups, LOp.asUpd, gapMoves]
      have h5 : (lups [LOp.upd o]).length = 1 := rfl
      rw [tpState_eq, ups_lowL] at h2 h3
      rw [h3, h2, h4, List.length_append, List.length_append, h5, Nat.add_mul]
      omega

/-- The steps against a fixed adversary. -/
theorem fixed_total (a : Arr) (S : Finset ℕ) (L : List AOp) : ∀ i ≤ L.length, tpAssignTotal P τ R a (fixedAdv L) S i =
    tpSum P τ (tpBuild P τ R (S.sort (· ≤ ·)) a).val (ups (L.take i))
  | 0, _ => rfl
  | i + 1, h => by
    have h1 := fixed_total a S L i (by omega)
    rw [tpAssignTotal, sum_range_succ, ← tpAssignTotal, h1, fixed_hist _ _ _ (by omega), fixed_op _ _ (by omega),
      List.take_succ_eq_append_getElem (by omega), ups_append, tpSum_append]
    congr 1
    cases L[i] with
    | upd x v => simp [tpAssignSteps, ups, AOp.asUpd, tpSum, tpState_eq]
    | qry l r => rfl

theorem tpSum_le {a : Arr} {S : Finset ℕ} {C : ℕ}
    (hC : ∀ (h : List AOp) (x : ℕ) (v : Option ℤ), (tpAssign P τ (tpState P τ R a S h) x v).cost ≤ C) (ws : Moves) :
    tpSum P τ (tpBuild P τ R (S.sort (· ≤ ·)) a).val ws ≤ ws.length * C := by
  induction ws using List.reverseRecOn with
  | nil => simp [tpSum]
  | append_singleton ws m ih =>
    have h1 := hC (ws.map asAOp) m.1 m.2
    rw [tpState_eq, ups_asAOp] at h1
    rw [tpSum_append, List.length_append, List.length_singleton, Nat.succ_mul]
    simp only [tpSum]; omega

end

end RangeLIS.Gap
