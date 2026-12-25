import RangeLIS.WaveletDefs
import RangeLIS.T12SO

/-!
# The wavelet-tree oracle: correctness and cost

Definitions: `RangeLIS/WaveletDefs.lean`. For every array of `n` cells (equal values and absent cells allowed):
* `wQuery_correct`: `wQuery (wBuild a) l r = LIS(a[l..r])`, for all `l`, `r`;
* `wBuild_cost`: at most `110 (n + 1)(⌊log₂ n⌋ + 1)²` steps;
* `wQuery_cost`: at most `7 (⌊log₂ n⌋ + 1)` steps, worst case. The merge-sort tree of `StaticDefs.lean` needs
  `7 (⌊log₂ n⌋ + 1)²` (`sQuery_cost`).
-/

namespace RangeLIS

open Steps

namespace Wav

/-! ### The tree -/

/-- The number of elements `< t`. -/
def below (t : ℕ) (L : List ℕ) : ℕ := (L.filter fun x => decide (x < t)).length

theorem below_le (t : ℕ) (L : List ℕ) : below t L ≤ L.length := List.length_filter_le _ _

theorem lowS_val (mid : ℕ) : ∀ (L : List ℕ) (c i : ℕ), i ≤ L.length →
    (lowS mid L c).val.getD i 0 = c + below mid (L.take i)
  | [], c, i, h => by
    obtain rfl : i = 0 := by simpa using h
    simp [lowS, below]
  | x :: L, c, 0, _ => by simp [lowS, below]
  | x :: L, c, i + 1, h => by
    have ih := lowS_val mid L (if x < mid then c + 1 else c) i (by simpa using h)
    simp only [lowS, val_bind, val_pure, List.getD_cons_succ, ih, List.take_succ_cons, below, List.filter_cons]
    by_cases hx : x < mid
    · simp [hx]; omega
    · simp [hx]

theorem lowS_cost (mid : ℕ) : ∀ (L : List ℕ) (c : ℕ),
    (lowS mid L c).cost = L.length + 1 ∧ (lowS mid L c).val.length = L.length + 1
  | [], _ => ⟨rfl, rfl⟩
  | x :: L, c => by
    obtain ⟨h1, h2⟩ := lowS_cost mid L (if x < mid then c + 1 else c)
    simp only [lowS, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, h1, h2]
    exact ⟨by omega, trivial⟩

/-- The elements with `p` among the first `i` are a prefix of all elements with `p`. -/
theorem take_filter (p : ℕ → Bool) (L : List ℕ) (i : ℕ) :
    (L.filter p).take ((L.take i).filter p).length = (L.take i).filter p := by
  conv_lhs => rw [← List.take_append_drop i L, List.filter_append]
  simp

theorem wavBuild_nil (lo w : ℕ) : (wavBuild lo w []).val = .nil ∧ (wavBuild lo w []).cost = 1 := by
  rw [wavBuild]; simp

theorem wavAsk_val : ∀ (w lo : ℕ) (L : List ℕ), (∀ x ∈ L, lo ≤ x ∧ x < lo + w) → ∀ i t, i ≤ L.length →
    (wavAsk (wavBuild lo w L).val i t).val = below t (L.take i) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro lo L hL i t hi
    rcases L.eq_nil_or_concat with rfl | hne
    · rw [(wavBuild_nil lo w).1]; simp [wavAsk, below]
    have hne : L ≠ [] := by obtain ⟨_, _, rfl⟩ := hne; simp
    have he : L.isEmpty = false := by simpa using hne
    rw [wavBuild]
    simp only [he, Bool.false_eq_true, ↓reduceIte, val_bind, val_ite, val_pure, val_filterL, val_toArrayL]
    by_cases hw : w ≤ 1
    · simp only [hw, ↓reduceIte, wavAsk, val_bind, val_pure]
      have hx : ∀ x ∈ L.take i, x = lo := fun x hx => by
        have := hL x (List.mem_of_mem_take hx); omega
      by_cases ht : lo < t
      · rw [ite_eq_left ht, below, List.filter_eq_self.2 (fun x h => by simpa [hx x h] using ht),
          List.length_take, min_eq_left hi]
      · rw [ite_eq_right ht, below, List.filter_eq_nil_iff.2 (fun x h => by simpa [hx x h] using ht)]
        rfl
    · simp only [hw, ↓reduceIte, wavAsk, val_bind, val_ite, val_pure]
      set mid := lo + w / 2 with hmid
      have hc : (lowS mid L 0).val.toArray.getD i 0 = below mid (L.take i) := by
        have h := lowS_val mid L 0 i hi
        rw [Nat.zero_add] at h
        rw [← h, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
        simp
      rw [hc]
      have hsplit : below mid (L.take i) + ((L.take i).filter fun x => decide (mid ≤ x)).length = i := by
        have h1 := len_filter_split (L.take i) (fun _ => true) (fun x => decide (x < mid)) (fun x => decide (mid ≤ x))
          (fun x _ => by by_cases h : x < mid <;> simp [h]; omega)
          (fun x _ => by simp only [decide_eq_true_eq]; omega)
        rw [List.filter_eq_self.2 (fun _ _ => rfl), List.length_take, min_eq_left hi] at h1
        exact h1.symm
      have hlow : below mid (L.take i) ≤ (L.filter fun x => decide (x < mid)).length :=
        ((List.take_sublist i L).filter _).length_le
      have hhigh : ((L.take i).filter fun x => decide (mid ≤ x)).length ≤
          (L.filter fun x => decide (mid ≤ x)).length := ((List.take_sublist i L).filter _).length_le
      split_ifs with ht
      · rw [ih (w / 2) (by omega) lo _ (fun x hx => ?_) _ t hlow]
        · unfold below
          rw [take_filter, List.filter_filter]
          congr 1
          apply List.filter_congr
          intro x _
          by_cases h : x < t
          · simp [h, lt_of_lt_of_le h ht]
          · simp [h]
        · rw [List.mem_filter, decide_eq_true_eq] at hx
          exact ⟨(hL x hx.1).1, hx.2⟩
      · rw [show i - below mid (L.take i) = ((L.take i).filter fun x => decide (mid ≤ x)).length by omega,
          ih (w - w / 2) (by omega) mid _ (fun x hx => ?_) _ t hhigh]
        · have h2 := len_filter_split (L.take i) (fun x => decide (x < t)) (fun x => decide (x < mid))
            (fun x => decide (x < t) && decide (mid ≤ x))
            (fun x _ => by by_cases h1 : x < mid <;> by_cases h2 : x < t <;> simp [h1, h2] <;> omega)
            (fun x _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)
          unfold below at *
          rw [take_filter, List.filter_filter, h2]
        · rw [List.mem_filter, decide_eq_true_eq] at hx
          have := hL x hx.1
          omega

/-- The longest path of a tree, in nodes. -/
def depth : WavTree → ℕ
  | .nil => 1
  | .leaf _ => 1
  | .node _ _ l r => max (depth l) (depth r) + 1

theorem wavAsk_cost : ∀ (T : WavTree) (i t : ℕ), (wavAsk T i t).cost ≤ depth T
  | .nil, _, _ => le_rfl
  | .leaf _, _, _ => le_rfl
  | .node mid low l r, i, t => by
    have h1 := wavAsk_cost l (low.getD i 0) t
    have h2 := wavAsk_cost r (i - low.getD i 0) t
    simp only [wavAsk, cost_bind, cost_tick, cost_ite, cost_pure, depth]
    split_ifs <;> omega

theorem wavBuild_cost : ∀ (d w lo : ℕ) (L : List ℕ), w ≤ 2 ^ d →
    (wavBuild lo w L).cost ≤ 12 * L.length * (d + 1) + 1 ∧ depth (wavBuild lo w L).val ≤ d + 1
  | d, w, lo, [], _ => by
    obtain ⟨h1, h2⟩ := wavBuild_nil lo w
    rw [h1, h2]; simp [depth]
  | 0, w, lo, x :: L, hw => by
    rw [wavBuild]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, show w ≤ 1 by simpa using hw, cost_bind, cost_tick,
      cost_pure, val_bind, val_pure, depth]
    omega
  | d + 1, w, lo, x :: L, hw => by
    rw [wavBuild]
    by_cases h1 : w ≤ 1
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h1, cost_bind, cost_tick, cost_pure, val_bind,
        val_pure, depth]
      omega
    · rw [pow_succ] at hw
      obtain ⟨a1, a2⟩ := wavBuild_cost d (w / 2) lo ((x :: L).filter fun y => decide (y < lo + w / 2)) (by omega)
      obtain ⟨b1, b2⟩ := wavBuild_cost d (w - w / 2) (lo + w / 2)
        ((x :: L).filter fun y => decide (lo + w / 2 ≤ y)) (by omega)
      have hs := len_filter_split (x :: L) (fun _ => true) (fun y => decide (y < lo + w / 2))
        (fun y => decide (lo + w / 2 ≤ y))
        (fun y _ => by by_cases h : y < lo + w / 2 <;> simp [h]; omega)
        (fun y _ => by simp only [decide_eq_true_eq]; omega)
      rw [List.filter_eq_self.2 (fun _ _ => rfl)] at hs
      obtain ⟨c1, c2⟩ := lowS_cost (lo + w / 2) (x :: L) 0
      have hp : 1 ≤ (x :: L).length := by simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h1, cost_bind, cost_tick, cost_pure, val_bind,
        val_pure, cost_toArrayL, val_toArrayL, cost_filterL, val_filterL, depth, c1, c2]
      generalize (x :: L).length = m at *
      generalize ((x :: L).filter fun y => decide (y < lo + w / 2)).length = m1 at *
      generalize ((x :: L).filter fun y => decide (lo + w / 2 ≤ y)).length = m2 at *
      refine ⟨?_, by omega⟩
      have e : 12 * m * (d + 1 + 1) = 12 * m1 * (d + 1) + 12 * m2 * (d + 1) + 12 * m := by rw [hs]; ring
      omega

/-! ### The list of partners -/

theorem fillS_cost (inf : ℕ) : ∀ (cnt k : ℕ) (V : View),
    (fillS inf V k cnt).cost = cnt + 1 ∧ (fillS inf V k cnt).val.length = cnt
  | 0, _, V => by simp [fillS]
  | cnt + 1, k, [] => by
    obtain ⟨h1, h2⟩ := fillS_cost inf cnt (k + 1) []
    simp only [fillS, cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, h1, h2]
    exact ⟨by omega, trivial⟩
  | cnt + 1, k, e :: V => by
    obtain ⟨h1, h2⟩ := fillS_cost inf cnt (k + 1) V
    obtain ⟨h3, h4⟩ := fillS_cost inf cnt (k + 1) (e :: V)
    simp only [fillS]
    split_ifs
    · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, h1, h2]
      exact ⟨by omega, trivial⟩
    · simp only [cost_bind, cost_tick, cost_pure, val_bind, val_pure, List.length_cons, h3, h4]
      exact ⟨by omega, trivial⟩

theorem fillS_mem (inf : ℕ) : ∀ (cnt k : ℕ) (V : View), ∀ x ∈ (fillS inf V k cnt).val,
    x = 0 ∨ ∃ e ∈ V, x = e.2.getD inf
  | 0, _, V => by simp [fillS]
  | cnt + 1, k, [] => by
    intro x hx
    simp only [fillS, val_bind, val_pure, List.mem_cons] at hx
    rcases hx with h | h
    · exact .inl h
    · exact fillS_mem inf cnt (k + 1) [] x h
  | cnt + 1, k, e :: V => by
    intro x hx
    simp only [fillS] at hx
    split_ifs at hx
    · simp only [val_bind, val_pure, List.mem_cons] at hx
      rcases hx with h | h
      · exact .inr ⟨e, by simp, h⟩
      · rcases fillS_mem inf cnt (k + 1) V x h with h | ⟨e', h1, h2⟩
        · exact .inl h
        · exact .inr ⟨e', by simp [h1], h2⟩
    · simp only [val_bind, val_pure, List.mem_cons] at hx
      rcases hx with h | h
      · exact .inl h
      · exact fillS_mem inf cnt (k + 1) (e :: V) x h

/-- Counting partners `> t` of labels `> k + l` in the view is counting numbers `> t` behind index `l` in the list. -/
theorem fillS_count (inf t : ℕ) : ∀ (cnt k : ℕ) (V : View), (V.map Prod.fst).Pairwise (· < ·) →
    (∀ e ∈ V, k < e.1 ∧ e.1 ≤ k + cnt) → ∀ l,
    (V.filter fun e => decide (k + l < e.1) && decide (t < e.2.getD inf)).length =
      (((fillS inf V k cnt).val.drop l).filter fun x => decide (t < x)).length
  | 0, k, V, _, hV, l => by
    have : V = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by have := hV e he; omega
    subst this; simp [fillS]
  | cnt + 1, k, [], _, _, l => by
    have h : ∀ l, _ := fillS_count inf t cnt (k + 1) [] List.Pairwise.nil (by simp)
    simp only [fillS, val_bind, val_pure]
    rcases l with _ | l
    · have := h 0
      simpa using this
    · simpa using h l
  | cnt + 1, k, e :: V, hp, hV, l => by
    rw [List.map_cons, List.pairwise_cons] at hp
    have he := hV e (by simp)
    have hlt : ∀ e' ∈ V, e.1 < e'.1 := fun e' h => hp.1 _ (List.mem_map_of_mem h)
    simp only [fillS]
    split_ifs with hk
    · have ih := fillS_count inf t cnt (k + 1) V hp.2 (fun e' h => by
        have := hV e' (by simp [h]); have := hlt e' h; omega)
      simp only [val_bind, val_pure]
      rcases l with _ | l
      · have h0 := ih 0
        have h1 : (V.filter fun e => decide (k + 0 < e.1) && decide (t < e.2.getD inf)) =
            V.filter fun e => decide (k + 1 + 0 < e.1) && decide (t < e.2.getD inf) :=
          List.filter_congr fun e' h => by
            have := hlt e' h
            rw [show decide (k + 0 < e'.1) = true by simp; omega, show decide (k + 1 + 0 < e'.1) = true by simp; omega]
        rw [List.drop_zero] at h0 ⊢
        rw [List.filter_cons, List.filter_cons, h1]
        have h2 : decide (k + 0 < e.1) = true := by simp; omega
        rw [h2, Bool.true_and]
        split_ifs <;> simp only [List.length_cons, h0]
      · rw [List.filter_cons_of_neg (by simp; omega), List.drop_succ_cons, ← ih l,
          show k + (l + 1) = k + 1 + l by omega]
    · have ih := fillS_count inf t cnt (k + 1) (e :: V) (List.pairwise_cons.2 hp) (fun e' h => by
        have := hV e' h
        rcases List.mem_cons.1 h with rfl | h
        · omega
        · have := hlt e' h; omega)
      simp only [val_bind, val_pure]
      rcases l with _ | l
      · have h0 := ih 0
        rw [List.drop_zero] at h0 ⊢
        have h4 : ∀ X : List ℕ, ((0 :: X).filter fun x => decide (t < x)) = X.filter fun x => decide (t < x) :=
          fun X => List.filter_cons_of_neg (by simp)
        rw [h4, ← h0]
        congr 1
        refine List.filter_congr fun e' h => ?_
        have h3 : k + 1 < e'.1 := by
          rcases List.mem_cons.1 h with rfl | h
          · omega
          · have := hlt e' h; omega
        rw [show decide (k + 0 < e'.1) = true by simp; omega, show decide (k + 1 + 0 < e'.1) = true by simpa using h3]
      · rw [List.drop_succ_cons, ← ih l, show k + (l + 1) = k + 1 + l by omega]

/-- Numbers `> t` behind index `i`, by the numbers `< t + 1` in front of it. -/
theorem count_drop (t : ℕ) (L : List ℕ) {i : ℕ} (hi : i ≤ L.length) :
    ((L.drop i).filter fun x => decide (t < x)).length + i =
      (L.filter fun x => decide (t < x)).length + below (t + 1) (L.take i) := by
  have h1 : (L.filter fun x => decide (t < x)).length =
      ((L.take i).filter fun x => decide (t < x)).length + ((L.drop i).filter fun x => decide (t < x)).length := by
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  have h2 := len_filter_split (L.take i) (fun _ => true) (fun x => decide (t < x)) (fun x => decide (x < t + 1))
    (fun x _ => by by_cases h : t < x <;> simp [h] <;> omega)
    (fun x _ => by simp only [decide_eq_true_eq]; omega)
  rw [List.filter_eq_self.2 (fun _ _ => rfl), List.length_take, min_eq_left hi] at h2
  unfold below
  omega

end Wav

open Wav

/-! ### The oracle -/

theorem wBuild_val (a : Arr) : (wBuild a).val =
    ⟨a.length, (wavBuild 0 (a.length + 2) (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val).val⟩ := by
  simp only [wBuild, val_bind, val_lenL, val_ofPair, val_pure]

/-- **Correctness**, for every array (equal values and absent cells allowed) and all `l`, `r`. -/
theorem wQuery_correct (a : Arr) (l r : ℕ) : (wQuery (wBuild a).val l r).val = rangeLis a l r := by
  have hinv := sKernel_inv a
  have hq := query_formula a hinv l r
  set n := a.length with hn
  set R := (sKernel a).1.1 with hR
  set L := (fillS (n + 1) R 0 n).val with hL
  have hLl : L.length = n := (fillS_cost (n + 1) n 0 R).2
  have hrows : (R.map Prod.fst).Pairwise (· < ·) := by
    rw [hR, hinv.rows]; exact SD.labs_pairwise (pts_pairwise _ _ _)
  have hlab : ∀ e ∈ R, 0 < e.1 ∧ e.1 ≤ 0 + n := by
    intro e he
    have h1 : e.1 ∈ labs (pts a 0 (n - 1)) := hinv.rows ▸ List.mem_map_of_mem he
    unfold labs at h1
    obtain ⟨p, hp, h2⟩ := List.mem_map.1 h1
    have := lt_length_of_get (get_of_mem_pts hp)
    omega
  have hval : ∀ x ∈ L, 0 ≤ x ∧ x < 0 + (n + 2) := by
    intro x hx
    rcases fillS_mem (n + 1) n 0 R x hx with rfl | ⟨⟨s, o⟩, he, rfl⟩
    · omega
    · cases o with
      | none => simp
      | some q =>
        have := (t12_support_arr a).1 (s, q) (by rw [T12.pi_eq]; exact SV.mem_ptsR.2 he)
        simp only [Option.getD_some]
        omega
  have hG : ∀ t i, i ≤ n → ((R.map fun e => (e.1, e.2.getD (n + 1))).filter
      fun p => decide (i < p.1) && decide (t < p.2)).length + i =
        (L.filter fun x => decide (t < x)).length + below (t + 1) (L.take i) := by
    intro t i hi
    rw [← count_drop t L (hLl ▸ hi), hL, ← fillS_count (n + 1) t n 0 R hrows hlab i, List.filter_map, List.length_map]
    simp only [Nat.zero_add]
    rfl
  rw [wBuild_val, ← hn, ← hR, ← hL]
  simp only at hq
  rw [← hq]
  simp only [wQuery, val_bind, val_ite, val_pure]
  have htn : min (r + 1) n ≤ n := min_le_right _ _
  generalize min (r + 1) n = t at *
  split_ifs with h
  · rw [wavAsk_val (n + 2) 0 L hval l (t + 1) (by omega), wavAsk_val (n + 2) 0 L hval t (t + 1) (by omega)]
    have h1 := hG t l (by omega)
    have h2 := hG t t htn
    omega
  · symm
    apply Nat.sub_eq_zero_of_le
    apply len_filter_mono
    intro e _ he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢
    omega

/-- **Build**: at most `110 (n + 1)(⌊log₂ n⌋ + 1)²` steps. -/
theorem wBuild_cost (a : Arr) : (wBuild a).cost ≤ 110 * (a.length + 1) * (Nat.log 2 a.length + 1) ^ 2 := by
  obtain ⟨hk, -, hP⟩ := sKernel_cost a
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  have hT := (wavBuild_cost (Nat.log 2 a.length + 2) (a.length + 2) 0
    (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val (by
      have h1 := Nat.one_le_two_pow (n := Nat.log 2 a.length)
      rw [Nat.succ_eq_add_one, pow_succ] at hn
      rw [pow_add]; omega)).1
  rw [(fillS_cost _ _ _ _).2] at hT
  simp only [wBuild, cost_bind, cost_tick, cost_lenL, val_lenL, cost_ofPair, val_ofPair, cost_pure,
    (fillS_cost _ _ _ _).1]
  generalize (wavBuild 0 (a.length + 2) (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val).cost = W at *
  generalize (sKernel a).2 = K at *
  generalize (sPts a).1.length = m at *
  generalize Nat.log 2 a.length = lam at *
  generalize a.length = n at *
  have h1 : 4 * m * (lam + 1) ≤ 4 * n * (lam + 1) := by gcongr
  have h2 : 31 * m * (lam + 1 + 1) * (lam + 1) ≤ 31 * n * (lam + 1 + 1) * (lam + 1) := by gcongr
  nlinarith [Nat.zero_le (n * lam), Nat.zero_le (n * lam ^ 2), Nat.zero_le (lam ^ 2)]

/-- **Query**: at most `7 (⌊log₂ n⌋ + 1)` steps, worst case. -/
theorem wQuery_cost (a : Arr) (l r : ℕ) : (wQuery (wBuild a).val l r).cost ≤ 7 * (Nat.log 2 a.length + 1) := by
  have hn := Nat.lt_pow_succ_log_self Nat.one_lt_two a.length
  have hD := (wavBuild_cost (Nat.log 2 a.length + 2) (a.length + 2) 0
    (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val (by
      have h1 := Nat.one_le_two_pow (n := Nat.log 2 a.length)
      rw [Nat.succ_eq_add_one, pow_succ] at hn
      rw [pow_add]; omega)).2
  rw [wBuild_val]
  simp only [wQuery, cost_bind, cost_tick, cost_ite, cost_pure]
  generalize (wavBuild 0 (a.length + 2) (fillS (a.length + 1) (sKernel a).1.1 0 a.length).val).val = T at *
  have h1 := wavAsk_cost T l (min (r + 1) a.length + 1)
  have h2 := wavAsk_cost T (min (r + 1) a.length) (min (r + 1) a.length + 1)
  split_ifs <;> omega

end RangeLIS
