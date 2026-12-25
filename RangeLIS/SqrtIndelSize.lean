import RangeLIS.SqrtIndelDefs

/-!
# Insertions and deletions, counted: the lengths of the blocks

Proofs, about lists of numbers only. `IsK n k`: `k` is the greatest number with `k² · digits k ≤ n`. `qOf k`: the bound
`q` of `boundS`. `Good n k ls`: the lengths `ls` of the blocks add up to `n`, there are at most `2 k + 3`, and **for every
`n' ≤ n` at most `n - n'` of them are above `2 q' + 1`**, the greatest length allowed for `n'` elements. So no block is
above `2 q + 1` (`n' = n`), and while the list shrinks to `n'` elements, one split per deletion is enough to bring all
blocks below the smaller bound for `n'` (`good_bal`).
-/

namespace RangeLIS.SqrtIndel

/-! ### `k` and `q` -/

/-- `k` is the greatest number with `k² · digits k ≤ n`. -/
def IsK (n k : ℕ) : Prop := k * k * Nat.size k ≤ n ∧ n < (k + 1) * (k + 1) * Nat.size (k + 1)

/-- The least power of two `≥ 4` and `≥ (k + 1) · digits (k + 1)`. -/
def qOf (k : ℕ) : ℕ := 2 ^ max 2 (Nat.clog 2 ((k + 1) * Nat.size (k + 1)))

theorem f_mono {a b : ℕ} (h : a ≤ b) : a * a * Nat.size a ≤ b * b * Nat.size b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.size_le_size h)

theorem IsK.mono {n n' k k' : ℕ} (h : IsK n k) (h' : IsK n' k') (hn : n ≤ n') : k ≤ k' := by
  by_contra hc
  have := f_mono (show k' + 1 ≤ k by omega)
  have := h.1; have := h'.2; omega

theorem IsK.unique {n k k' : ℕ} (h : IsK n k) (h' : IsK n k') : k = k' :=
  le_antisymm (h.mono h' le_rfl) (h'.mono h le_rfl)

theorem f_succ (k : ℕ) : k * k * Nat.size k + 1 ≤ (k + 1) * (k + 1) * Nat.size (k + 1) := by
  have h1 : Nat.size k ≤ Nat.size (k + 1) := Nat.size_le_size (Nat.le_succ k)
  have h2 : 1 ≤ Nat.size (k + 1) := Nat.size_pos.2 (Nat.succ_pos k)
  calc k * k * Nat.size k + 1 ≤ k * k * Nat.size (k + 1) + 1 * Nat.size (k + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (by omega)
    _ = (k * k + 1) * Nat.size (k + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

theorem IsK.succ {n k k' : ℕ} (h : IsK n k) (h' : IsK (n + 1) k') : k' ≤ k + 1 := by
  by_contra hc
  have h1 := f_mono (show k + 2 ≤ k' by omega)
  have h2 : (k + 1) * (k + 1) * Nat.size (k + 1) + 1 ≤ (k + 2) * (k + 2) * Nat.size (k + 2) := f_succ (k + 1)
  have := h.2; have := h'.1; omega

theorem isK_exists (n : ℕ) : ∃ k, IsK n k := by
  have h0 : (0 : ℕ) * 0 * Nat.size 0 ≤ n := by simp
  have hb : ∀ k, k * k * Nat.size k ≤ n → k ≤ n := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · omega
    · have h2 : 1 ≤ Nat.size k := Nat.size_pos.2 hp
      nlinarith [Nat.mul_le_mul hp h2]
  refine ⟨Nat.findGreatest (fun k => k * k * Nat.size k ≤ n) n,
    Nat.findGreatest_spec (P := fun k => k * k * Nat.size k ≤ n) (Nat.zero_le n) h0, ?_⟩
  by_contra hc
  have hc := Nat.le_of_not_lt hc
  have := Nat.le_findGreatest (P := fun k => k * k * Nat.size k ≤ n) (hb _ hc) hc
  omega

theorem four_le_qOf (k : ℕ) : 4 ≤ qOf k :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)

theorem le_qOf (k : ℕ) : (k + 1) * Nat.size (k + 1) ≤ qOf k :=
  (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

theorem qOf_mono {k k' : ℕ} (h : k ≤ k') : qOf k ≤ qOf k' :=
  Nat.pow_le_pow_right (by norm_num) (max_le_max le_rfl (Nat.clog_mono_right 2
    (Nat.mul_le_mul (by omega) (Nat.size_le_size (by omega)))))

theorem size_succ_le (k : ℕ) : Nat.size (k + 1) ≤ Nat.size k + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self k
  rw [pow_succ]; omega

theorem le_n_mul {n k : ℕ} (h : IsK n k) : n ≤ (k + 1) * qOf k := by
  have := Nat.mul_le_mul_left (k + 1) (le_qOf k)
  have h2 := h.2
  rw [Nat.mul_assoc] at h2
  omega

theorem qOf_succ (k : ℕ) : qOf (k + 1) ≤ 2 * qOf k := by
  have key : (k + 2) * Nat.size (k + 2) ≤ 2 * qOf k := by
    rcases Nat.lt_or_ge k 3 with hk | hk
    · have h4 := four_le_qOf k
      have h5 := le_qOf k
      have s2 : Nat.size 2 = 2 := by decide
      have s3 : Nat.size 3 = 2 := by decide
      have s4 : Nat.size 4 = 3 := by decide
      interval_cases k
      · simp only [Nat.zero_add, s2]; omega
      · simp only [Nat.reduceAdd, s3]; omega
      · simp only [Nat.reduceAdd, s3, s4] at h5 ⊢; omega
    · have h1 := le_qOf k
      have h2 : Nat.size (k + 2) ≤ Nat.size (k + 1) + 1 := size_succ_le (k + 1)
      have h3 : 3 ≤ Nat.size (k + 1) := by
        have : Nat.size 4 ≤ Nat.size (k + 1) := Nat.size_le_size (by omega)
        have s4 : Nat.size 4 = 3 := by decide
        omega
      calc (k + 2) * Nat.size (k + 2) ≤ (k + 2) * (Nat.size (k + 1) + 1) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 * ((k + 1) * Nat.size (k + 1)) := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_left _ h1
  unfold qOf at key ⊢
  rw [← pow_succ'] at key ⊢
  refine Nat.pow_le_pow_right (by norm_num) (max_le (by omega) ?_)
  exact Nat.clog_le_of_le_pow key

/-- Powers of two that are more than twice as large are at least four times as large. -/
theorem qOf_lt {k k' : ℕ} (h : 2 * qOf k < qOf k') : 2 * ((k + 1) * Nat.size (k + 1)) < (k' + 1) * Nat.size (k' + 1) ∧
    8 < (k' + 1) * Nat.size (k' + 1) := by
  unfold qOf at h
  rw [← pow_succ', Nat.pow_lt_pow_iff_right (by norm_num)] at h
  have h1 := (lt_max_iff.1 h).resolve_left (by omega)
  have h3 := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 h1
  rw [pow_succ'] at h3
  constructor
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 ?_) h3
    exact (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  · refine lt_of_le_of_lt (?_ : 2 * 2 ^ 2 ≤ _) h3
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))

/-- When the bound more than doubles, the number of elements has grown by half. -/
theorem q_gap {n n' m k k' : ℕ} (h' : IsK n' k') (h : IsK m k) (hm : m ≤ n + 1) (hq : 2 * qOf k' < qOf k) :
    3 * n' ≤ 2 * n := by
  obtain ⟨g1, g2⟩ := qOf_lt hq
  have h1 := h'.2
  have h2 := h.1
  have hs : 1 ≤ Nat.size (k' + 1) := Nat.size_pos.2 (Nat.succ_pos _)
  have s1 : Nat.size 1 = 1 := by decide
  have s2 : Nat.size 2 = 2 := by decide
  have s3 : Nat.size 3 = 2 := by decide
  have s4 : Nat.size 4 = 3 := by decide
  -- small `k` do not satisfy `8 < (k + 1) · digits (k + 1)`
  have hk3 : 3 ≤ k := by
    by_contra hc
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp only [Nat.zero_add, s1] at g2; omega
    · simp only [Nat.reduceAdd, s2] at g2; omega
    · simp only [Nat.reduceAdd, s3] at g2; omega
  have hgt : k' < k := by
    by_contra hc
    have := Nat.mul_le_mul (show k + 1 ≤ k' + 1 by omega) (Nat.size_le_size (show k + 1 ≤ k' + 1 by omega))
    omega
  have hsz : Nat.size (k' + 1) ≤ Nat.size k := Nat.size_le_size hgt
  -- it is enough that `k` is at least `3/2` times `k' + 1`, up to rounding
  have fin : 3 * ((k' + 1) * (k' + 1)) ≤ 2 * (k * k) → 3 * n' ≤ 2 * n := by
    intro hh
    have e1 := Nat.mul_le_mul hh hsz
    have e2 : 3 * ((k' + 1) * (k' + 1)) * Nat.size (k' + 1) = 3 * ((k' + 1) * (k' + 1) * Nat.size (k' + 1)) := by ring
    have e3 : 2 * (k * k) * Nat.size k = 2 * (k * k * Nat.size k) := by ring
    rw [e2, e3] at e1
    omega
  rcases Nat.lt_or_ge k' 3 with hk' | hk'
  · have : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    rcases this with rfl | rfl | rfl
    · apply fin; nlinarith
    · apply fin; nlinarith
    · -- `k' + 1 = 3`: `12 < (k + 1) · digits (k + 1)`, so `k ≥ 4`
      have : 4 ≤ k := by
        by_contra hc
        obtain rfl : k = 3 := by omega
        simp only [Nat.reduceAdd, s3, s4] at g1
        omega
      apply fin; nlinarith
  · apply fin
    have h3 : 3 ≤ Nat.size (k' + 1) := by
      have : Nat.size 4 ≤ Nat.size (k' + 1) := Nat.size_le_size (by omega)
      omega
    have h4 : 3 * (k' + 1) < 2 * (k + 1) := by
      by_contra hc
      have h5 : Nat.size (k + 1) ≤ Nat.size (k' + 1) + 1 := by
        rw [Nat.size_le, pow_succ]
        have := Nat.lt_size_self (k' + 1)
        omega
      have h6 := Nat.mul_le_mul_left (2 * (k + 1)) h5
      have h7 : 2 * (k + 1) * (Nat.size (k' + 1) + 1) ≤ 3 * (k' + 1) * (Nat.size (k' + 1) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    nlinarith

/-! ### Lists of lengths -/

/-- How many are above `c`. -/
def above (c : ℕ) (ls : List ℕ) : ℕ := ls.countP (fun x => c < x)

theorem above_cons (c x : ℕ) (ls : List ℕ) : above c (x :: ls) = above c ls + if c < x then 1 else 0 := by
  simp [above, List.countP_cons]

theorem above_append (c : ℕ) (l l' : List ℕ) : above c (l ++ l') = above c l + above c l' := List.countP_append

theorem above_mul (c : ℕ) : ∀ ls : List ℕ, above c ls * (c + 1) ≤ ls.sum
  | [] => by simp [above]
  | x :: ls => by
    have := above_mul c ls
    rw [above_cons, List.sum_cons, Nat.add_mul]
    split_ifs <;> omega

theorem above_zero {c : ℕ} {ls : List ℕ} : above c ls = 0 ↔ ∀ x ∈ ls, x ≤ c := by
  simp [above, List.countP_eq_zero]

/-- `splitS` on the lengths. -/
def splitN (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if m ≤ x then (x + 1) / 2 :: (x - (x + 1) / 2) :: xs else x :: splitN m xs

/-- `mergeS` on the lengths. -/
def mergeN (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: l => if x + y ≤ q then (x + y) :: l else x :: mergeN q (y :: l)

/-- `mergesS` on the lengths. -/
def mergesN (k q : ℕ) : ℕ → List ℕ → List ℕ
  | 0, ls => ls
  | j + 1, ls => if 2 * k + 3 < ls.length then mergesN k q j (mergeN q ls) else ls

/-- `balanceS` on the lengths. -/
def balN (k : ℕ) (ls : List ℕ) : List ℕ :=
  mergesN k (qOf k) 3 (if qOf k + 1 < ls.foldr max 0 then splitN (ls.foldr max 0) ls else ls)

theorem le_foldr_max : ∀ {ls : List ℕ} {x : ℕ}, x ∈ ls → x ≤ ls.foldr max 0
  | y :: ls, x, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

theorem foldr_max_mem : ∀ {ls : List ℕ}, 0 < ls.foldr max 0 → ls.foldr max 0 ∈ ls
  | [], h => by simp at h
  | y :: ls, h => by
    rw [List.foldr_cons] at h ⊢
    rcases le_total y (ls.foldr max 0) with h1 | h1
    · rw [max_eq_right h1] at h ⊢; exact List.mem_cons_of_mem _ (foldr_max_mem h)
    · rw [max_eq_left h1]; exact List.mem_cons_self

theorem splitN_eq {m : ℕ} : ∀ {ls : List ℕ}, m ∈ ls → (∀ x ∈ ls, x ≤ m) →
    ∃ A B, ls = A ++ m :: B ∧ splitN m ls = A ++ (m + 1) / 2 :: (m - (m + 1) / 2) :: B
  | x :: ls, h, hm => by
    unfold splitN
    by_cases hx : m ≤ x
    · obtain rfl : x = m := le_antisymm (hm x List.mem_cons_self) hx
      exact ⟨[], ls, rfl, by simp⟩
    · have h' := (List.mem_cons.1 h).resolve_left (fun e => hx e.le)
      obtain ⟨A, B, e1, e2⟩ := splitN_eq h' fun y hy => hm y (List.mem_cons_of_mem _ hy)
      refine ⟨x :: A, B, by rw [e1]; rfl, ?_⟩
      simp only [hx, ↓reduceIte, e2, List.cons_append]

theorem mergeN_sum (q : ℕ) : ∀ ls : List ℕ, (mergeN q ls).sum = ls.sum
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    unfold mergeN
    split_ifs
    · simp [Nat.add_assoc]
    · rw [List.sum_cons, mergeN_sum q (y :: l), List.sum_cons (a := x)]

theorem mergeN_above {q c : ℕ} (h : q ≤ c) : ∀ ls : List ℕ, above c (mergeN q ls) ≤ above c ls
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: l => by
    unfold mergeN
    split_ifs with hq
    · rw [above_cons, above_cons, above_cons]
      split_ifs <;> omega
    · have := mergeN_above h (y :: l)
      rw [above_cons, above_cons c x]
      omega

/-- A merge happens, or neighbours are long together and there are few blocks. -/
theorem mergeN_length (q : ℕ) : ∀ ls : List ℕ, (mergeN q ls).length + 1 = ls.length ∨
    (mergeN q ls = ls ∧ ls.length * (q + 1) + ls.headD 0 ≤ 2 * ls.sum + (q + 1))
  | [] => Or.inr ⟨rfl, by simp⟩
  | [x] => Or.inr ⟨rfl, by simp; omega⟩
  | x :: y :: l => by
    unfold mergeN
    split_ifs with hq
    · exact Or.inl (by simp)
    · rcases mergeN_length q (y :: l) with h | ⟨h1, h2⟩
      · exact Or.inl (by simp only [List.length_cons] at h ⊢; omega)
      · refine Or.inr ⟨by rw [h1], ?_⟩
        simp only [List.length_cons, List.headD_cons, List.sum_cons, Nat.add_mul] at h2 ⊢
        omega

/-! ### The invariant -/

/-- The lengths of the blocks for `n` elements. -/
structure Good (n k : ℕ) (ls : List ℕ) : Prop where
  isK : IsK n k
  sum : ls.sum = n
  len : ls.length ≤ 2 * k + 3
  few : ∀ n' k', n' ≤ n → IsK n' k' → above (2 * qOf k' + 1) ls ≤ n - n'

theorem Good.le {n k : ℕ} {ls : List ℕ} (h : Good n k ls) : ∀ x ∈ ls, x ≤ 2 * qOf k + 1 :=
  above_zero.1 (by have := h.few n k le_rfl h.isK; omega)

/-- What an operation leaves to `balanceS`: `n₀` and `k₀` belong to the old list. -/
structure Pre (n k n₀ k₀ : ℕ) (ls : List ℕ) : Prop where
  isK : IsK n k
  isK₀ : IsK n₀ k₀
  n₀_le : n₀ ≤ n + 1
  k₀_le : k₀ ≤ k + 1
  sum : ls.sum = n
  len : ls.length ≤ 2 * k₀ + 3
  few : ∀ n' k', n' ≤ n → IsK n' k' → above (2 * qOf k' + 1) ls ≤ n - n' + 1
  top : ∀ x ∈ ls, x ≤ 2 * qOf k₀ + 2

/-- Few blocks are long, whatever the lengths are. -/
theorem few_of_gap {n n' q' : ℕ} {ls : List ℕ} (hs : ls.sum = n) (h : 3 * n' ≤ 2 * n) (hq : 4 ≤ q') :
    above (2 * q' + 1) ls ≤ n - n' := by
  have h1 := above_mul (2 * q' + 1) ls
  have h2 := Nat.mul_le_mul_left (above (2 * q' + 1) ls) (show 3 ≤ 2 * q' + 1 + 1 by omega)
  omega

theorem few_merges {n k : ℕ} (hk : IsK n k) : ∀ (j : ℕ) (ls : List ℕ), ls.sum = n → ls.length ≤ 2 * k + 3 + j →
    (∀ n' k', n' ≤ n → IsK n' k' → above (2 * qOf k' + 1) ls ≤ n - n') → Good n k (mergesN k (qOf k) j ls)
  | 0, ls, hs, hl, hf => ⟨hk, hs, hl, hf⟩
  | j + 1, ls, hs, hl, hf => by
    unfold mergesN
    split_ifs with h
    · have hq := le_n_mul hk
      refine few_merges hk j _ (by rw [mergeN_sum, hs]) ?_ ?_
      · rcases mergeN_length (qOf k) ls with h1 | ⟨-, h1⟩
        · omega
        · exfalso
          have h2 := Nat.mul_le_mul_right (qOf k + 1) (show 2 * k + 4 ≤ ls.length by omega)
          rw [hs] at h1
          nlinarith
      · intro n' k' hn' hk'
        by_cases hc : qOf k ≤ 2 * qOf k' + 1
        · exact (mergeN_above hc ls).trans (hf n' k' hn' hk')
        · exact few_of_gap (by rw [mergeN_sum, hs])
            (q_gap hk' hk (Nat.le_succ n) (by omega)) (four_le_qOf k')
    · exact ⟨hk, hs, by omega, hf⟩

/-- **One split and three merges are enough.** -/
theorem good_bal {n k n₀ k₀ : ℕ} {ls : List ℕ} (h : Pre n k n₀ k₀ ls) : Good n k (balN k ls) := by
  unfold balN
  have hlen := h.len
  have hk0 := h.k₀_le
  split_ifs with hm
  · obtain ⟨m, hmd⟩ : ∃ m, m = ls.foldr max 0 := ⟨_, rfl⟩
    have hmem : m ∈ ls := hmd ▸ foldr_max_mem (by omega)
    have hle : ∀ x ∈ ls, x ≤ m := fun x hx => hmd ▸ le_foldr_max hx
    rw [← hmd] at hm ⊢
    obtain ⟨A, B, e1, e2⟩ := splitN_eq hmem hle
    have htop := h.top m hmem
    have hsum : (splitN m ls).sum = n := by
      rw [← h.sum, e2]
      conv_rhs => rw [e1]
      simp only [List.sum_append, List.sum_cons]; omega
    refine few_merges h.isK 3 _ hsum ?_ ?_
    · rw [e1] at hlen
      rw [e2]; simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    · intro n' k' hn' hk'
      by_cases c1 : (m + 1) / 2 ≤ 2 * qOf k' + 1
      · have hf := h.few n' k' hn' hk'
        rw [e1, above_append, above_cons] at hf
        rw [e2, above_append, above_cons, above_cons]
        by_cases c2 : 2 * qOf k' + 1 < m
        · rw [if_pos c2] at hf
          rw [if_neg (by omega), if_neg (by omega)]; omega
        · have hz : above (2 * qOf k' + 1) ls = 0 := above_zero.2 fun x hx => (hle x hx).trans (by omega)
          rw [e1, above_append, above_cons] at hz
          rw [if_neg (by omega), if_neg (by omega)]; omega
      · exact few_of_gap hsum (q_gap hk' h.isK₀ h.n₀_le (by omega)) (four_le_qOf k')
  · refine few_merges h.isK 3 _ h.sum (by omega) ?_
    intro n' k' hn' hk'
    by_cases c : qOf k ≤ 2 * qOf k'
    · have hz : above (2 * qOf k' + 1) ls = 0 := above_zero.2 fun x hx => (le_foldr_max hx).trans (by omega)
      omega
    · exact few_of_gap h.sum (q_gap hk' h.isK (Nat.le_succ n) (by omega)) (four_le_qOf k')

/-- Before balancing, after an insertion into a block. -/
theorem pre_ins {n k k' : ℕ} {A B : List ℕ} {x : ℕ} (h : Good n k (A ++ x :: B)) (h' : IsK (n + 1) k') :
    Pre (n + 1) k' n k (A ++ (x + 1) :: B) := by
  have hkk := h.isK.mono h' (Nat.le_succ n)
  have hsum := h.sum
  have hlen := h.len
  have hab : ∀ c, above c (A ++ (x + 1) :: B) ≤ above c (A ++ x :: B) + 1 := fun c => by
    rw [above_append, above_append, above_cons, above_cons]; split_ifs <;> omega
  refine ⟨h', h.isK, by omega, by omega, ?_, by simpa using hlen, ?_, ?_⟩
  · simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
  · intro n' j hn' hj
    rcases Nat.lt_or_ge n n' with h1 | h1
    · obtain rfl : n' = n + 1 := by omega
      obtain rfl := hj.unique h'
      have hz : above (2 * qOf j + 1) (A ++ x :: B) = 0 :=
        above_zero.2 fun y hy => (h.le y hy).trans (by have := qOf_mono hkk; omega)
      have := hab (2 * qOf j + 1); omega
    · have := hab (2 * qOf j + 1); have := h.few n' j h1 hj; omega
  · intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    have h1 := h.le x (by simp)
    rcases hy with hy | rfl | hy
    · have := h.le y (by simp [hy]); omega
    · omega
    · have := h.le y (by simp [hy]); omega

/-- Before balancing, after an insertion into the empty list. -/
theorem pre_ins_nil {k k' : ℕ} (h : IsK 0 k) (h' : IsK 1 k') : Pre 1 k' 0 k [1] := by
  refine ⟨h', h, by omega, by have := h.mono h' (Nat.zero_le 1); omega, rfl, by simp, ?_, ?_⟩
  · intro n' j _ _
    have : above (2 * qOf j + 1) [1] = 0 := above_zero.2 fun y hy => by simp at hy; omega
    omega
  · intro y hy; simp at hy; omega

/-- Before balancing, after a deletion from a block. -/
theorem pre_del {n k k' : ℕ} {A B : List ℕ} {x : ℕ} (h : Good (n + 1) k (A ++ (x + 1) :: B)) (h' : IsK n k') :
    Pre n k' (n + 1) k (A ++ x :: B) := by
  have hsum := h.sum
  have hlen := h.len
  have hab : ∀ c, above c (A ++ x :: B) ≤ above c (A ++ (x + 1) :: B) := fun c => by
    rw [above_append, above_append, above_cons, above_cons]; split_ifs <;> omega
  refine ⟨h', h.isK, le_rfl, h'.succ h.isK, ?_, by simpa using hlen, ?_, ?_⟩
  · simp only [List.sum_append, List.sum_cons] at hsum ⊢; omega
  · intro n' j hn' hj
    have := hab (2 * qOf j + 1); have := h.few n' j (by omega) hj; omega
  · intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    have h1 := h.le (x + 1) (by simp)
    rcases hy with hy | rfl | hy
    · have := h.le y (by simp [hy]); omega
    · omega
    · have := h.le y (by simp [hy]); omega

/-- After preprocessing: no block is above `q`. -/
theorem good_init {n k : ℕ} {ls : List ℕ} (hk : IsK n k) (hs : ls.sum = n) (hl : ls.length ≤ 2 * k + 3)
    (h : ∀ x ∈ ls, x ≤ qOf k) : Good n k ls := by
  refine ⟨hk, hs, hl, fun n' k' hn' hk' => ?_⟩
  by_cases c : qOf k ≤ 2 * qOf k'
  · have hz : above (2 * qOf k' + 1) ls = 0 := above_zero.2 fun x hx => (h x hx).trans (by omega)
    omega
  · exact few_of_gap hs (q_gap hk' hk (Nat.le_succ n) (by omega)) (four_le_qOf k')

end RangeLIS.SqrtIndel
