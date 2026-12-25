import RangeLIS.ProductIndex
import RangeLIS.StaticCost
import RangeLIS.NodeCost

/-!
# The product index: counted cost, and the product work of one node update

Definitions in `RangeLIS/ProductIndexDefs.lean`; unit of cost as SO (`StaticDefs.lean`).
`pBuild_cost`: `O(q log q)` steps; `pQuery_cost`: `O(log² q)` steps per entry, `q` the number of
reported columns. `node_product_le`: with capped matrices, the two builds of one node update and
all product entries its row and column searches read cost
`O(τ log τ + τ log(N+1) log² τ)` steps, which replaces the quoted unit-Monge product in Theorem U.
-/

namespace RangeLIS
namespace KP

theorem rawL_length (q : ℕ) (vs : List ℕ) : (rawL q vs).length = vs.length := by simp [rawL]

/-- The pieces of one build, with their counts and the shape of the tree. -/
theorem pBuild_parts (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).2 ≤ 41 * Ls.length * (Nat.log 2 Ls.length + 2) + 6 ∧
    (pBuild Ls Ds).1.tree.depth ≤ Nat.log 2 Ls.length + 1 ∧
    (pBuild Ls Ds).1.tree.wid ≤ Ls.length ∧ (pBuild Ls Ds).1.dv.size = Ls.length := by
  simp only [pBuild]
  have hpow : Ls.length ≤ 2 ^ (Nat.log 2 Ls.length + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) _).le
  rw [show Nat.log 2 Ls.length + 2 = (Nat.log 2 Ls.length + 1) + 1 by omega]
  generalize Nat.log 2 Ls.length + 1 = L at hpow ⊢
  have cA := msort_cost fstLe Ls.length L (rawL Ls.length Ls) (by rw [rawL_length]; exact hpow)
  have cB := msort_cost fstLe Ls.length L (rawL Ls.length Ds) (by rw [rawL_length, h]; exact hpow)
  have cS := msort_cost (fun x y : ℕ => decide (x ≤ y)) Ls.length L Ds (by rw [h]; exact hpow)
  have lA := msort_length fstLe Ls.length (rawL Ls.length Ls)
  have lB := msort_length fstLe Ls.length (rawL Ls.length Ds)
  have lS := msort_length (fun x y : ℕ => decide (x ≤ y)) Ls.length Ds
  rw [rawL_length] at cA cB lA lB
  rw [h] at cB cS lB lS
  generalize msort fstLe Ls.length (rawL Ls.length Ls) = A at cA lA ⊢
  generalize msort fstLe Ls.length (rawL Ls.length Ds) = B at cB lB ⊢
  generalize msort (fun x y : ℕ => decide (x ≤ y)) Ls.length Ds = S at cS lS ⊢
  have cP := ant_cost L 0 A.1 B.1
  have lP := (ant_length L 0 A.1 B.1).1
  rw [lA, lB] at cP
  rw [lA] at lP
  generalize ant L 0 A.1 B.1 = p at cP lP ⊢
  have lV : (p.1.1.map treePt).length = Ls.length := by rw [List.length_map, lP]
  have cT := mtBuild_cost (p.1.1.map treePt).length L (p.1.1.map treePt) (by rw [lV]; exact hpow)
  generalize mtBuild (p.1.1.map treePt).length (p.1.1.map treePt) = T at cT ⊢
  rw [lV] at cT
  refine ⟨?_, cT.2.1, cT.2.2, by simp [lS]⟩
  have c1 := cT.1
  linarith

/-- **Build cost.** -/
theorem pBuild_cost (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).2 ≤ 41 * Ls.length * (Nat.log 2 Ls.length + 2) + 6 :=
  (pBuild_parts Ls Ds h).1

/-- Shape of the built tree: depth at most `⌊log₂ q⌋ + 1`, values per node at most `q`, and
the sorted array has `q` entries. -/
theorem pBuild_shape (Ls Ds : List ℕ) (h : Ds.length = Ls.length) :
    (pBuild Ls Ds).1.tree.depth ≤ Nat.log 2 Ls.length + 1 ∧
    (pBuild Ls Ds).1.tree.wid ≤ Ls.length ∧ (pBuild Ls Ds).1.dv.size = Ls.length :=
  (pBuild_parts Ls Ds h).2

/-- **Query cost.** One entry costs `O(log² q)` steps. -/
theorem pQuery_cost (Ls Ds : List ℕ) (h : Ds.length = Ls.length) (a b : ℕ) :
    (pQuery (pBuild Ls Ds).1 a b).2 ≤ 3 * (Nat.log 2 Ls.length + 2) ^ 2 := by
  obtain ⟨hd, hw, hs⟩ := pBuild_shape Ls Ds h
  set I := (pBuild Ls Ds).1
  set x := Nat.log 2 Ls.length
  have hw' : Nat.log 2 I.tree.wid ≤ x := Nat.log_mono_right hw
  have q1 := mtQuery_cost I.tree ((a + 1) * (I.q + 1) - 1) 0
  have q2 := mtQuery_cost I.tree ((a + 1) * (I.q + 1) - 1) ((b + 1) * (I.q + 1))
  have q3 := bsearch_probes (fun j => decide (b < I.dv.getD j 0)) 0 I.dv.size
  have hq3 : Nat.log 2 (I.dv.size - 0) = x := by rw [hs, Nat.sub_zero]
  rw [hq3] at q3
  have m : I.tree.depth * (Nat.log 2 I.tree.wid + 2) ≤ (x + 1) * (x + 2) :=
    Nat.mul_le_mul hd (by omega)
  simp only [pQuery]
  linarith

end KP

/-! ### One node -/

variable {τ N : ℕ} {Cold Cc Cu : ℕ → ℕ → ℕ}

theorem log_mono_mul {q τ : ℕ} (h : q ≤ τ) :
    41 * q * (Nat.log 2 q + 2) + 6 ≤ 41 * τ * (Nat.log 2 τ + 2) + 6 := by
  have := Nat.log_mono_right (b := 2) h
  have : q * (Nat.log 2 q + 2) ≤ τ * (Nat.log 2 τ + 2) := Nat.mul_le_mul h (by omega)
  nlinarith

/-- The two sides of a node have at most `τ` reported columns each. -/
theorem node_sides_le (hc : KWin N Cc) (hu : KWin N Cu)
    (hcap : ∀ a b, a ≤ b → b ≤ N → Cc a b ≤ τ ∧ Cu a b ≤ τ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (zLs Cc N (k - 1)).length ≤ τ ∧ (zLs (krev N Cu) N (N - (k - 1))).length ≤ τ := by
  simp only [zLs, List.length_map]
  constructor
  · rw [zcols_length hc (by omega)]; exact (hcap _ _ (by omega) le_rfl).1
  · rw [zcols_length (krev_kwin hu) (by omega)]
    simp only [krev, Nat.sub_self, Nat.sub_sub_self (show k - 1 ≤ N by omega)]
    exact (hcap _ _ (by omega) (by omega)).2

theorem zIdx_len (Cc Cu : ℕ → ℕ → ℕ) (N K : ℕ) :
    (zoneDs Cc Cu N K).1.length = (zLs Cc N K).length := by
  simp [zLs, zoneDs_length]

/-- **Both builds of one node update**: `O(τ log τ)` steps. -/
theorem nodeBuildSteps_le (hc : KWin N Cc) (hu : KWin N Cu)
    (hcap : ∀ a b, a ≤ b → b ≤ N → Cc a b ≤ τ ∧ Cu a b ≤ τ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    nodeBuildSteps Cc Cu N k ≤ 2 * (41 * τ * (Nat.log 2 τ + 2) + 6) := by
  obtain ⟨h1, h2⟩ := node_sides_le hc hu hcap hk1 hkN
  have c1 := (KP.pBuild_cost _ _ (zIdx_len Cc Cu N (k - 1))).trans (log_mono_mul h1)
  have c2 := (KP.pBuild_cost _ _ (zIdx_len (krev N Cu) (krev N Cc) N (N - (k - 1)))).trans
    (log_mono_mul h2)
  unfold nodeBuildSteps zIdx
  omega

/-- **Every product entry of one node update**: `O(log² τ)` steps, on either side. -/
theorem node_entry_le (hc : KWin N Cc) (hu : KWin N Cu)
    (hcap : ∀ a b, a ≤ b → b ≤ N → Cc a b ≤ τ ∧ Cu a b ≤ τ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (a b : ℕ) :
    (KP.pQuery (zIdx Cc Cu N (k - 1)).1 a b).2 ≤ 3 * (Nat.log 2 τ + 2) ^ 2 ∧
    (KP.pQuery (zIdx (krev N Cu) (krev N Cc) N (N - (k - 1))).1 a b).2 ≤
      3 * (Nat.log 2 τ + 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := node_sides_le hc hu hcap hk1 hkN
  have l1 : Nat.log 2 (zLs Cc N (k - 1)).length ≤ Nat.log 2 τ := Nat.log_mono_right h1
  have l2 : Nat.log 2 (zLs (krev N Cu) N (N - (k - 1))).length ≤ Nat.log 2 τ :=
    Nat.log_mono_right h2
  have c1 := KP.pQuery_cost _ _ (zIdx_len Cc Cu N (k - 1)) a b
  have c2 := KP.pQuery_cost _ _ (zIdx_len (krev N Cu) (krev N Cc) N (N - (k - 1))) a b
  constructor
  · exact c1.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  · exact c2.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))

/-- `nodeCost` charges each evaluation of `nodeF` six calls. -/
theorem nodeEvals_le_cost (τ : ℕ) (Cold Cc Cu : ℕ → ℕ → ℕ) (N k : ℕ) :
    6 * nodeEvals τ Cold Cc Cu N k ≤ nodeCost τ Cold Cc Cu N k := by
  unfold nodeEvals nodeCost
  rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ s ∈ nodeRowSet Cold N k, 6 * (2 * (nodeRowSearch τ Cold Cc Cu N k s).2) =
      ∑ s ∈ nodeRowSet Cold N k, 12 * (nodeRowSearch τ Cold Cc Cu N k s).2 :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have e2 : ∑ r ∈ nodeColSet Cold N k, 6 * (2 * (nodeColSearch τ Cold Cc Cu N k r).2) =
      ∑ r ∈ nodeColSet Cold N k, 12 * (nodeColSearch τ Cold Cc Cu N k r).2 :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e1, e2]
  omega

/-- **Product work of one node update.** The two builds plus two entries (one per side) for
every evaluation of `nodeF` by the row and column searches cost at most
`2 (41 τ (⌊log₂ τ⌋ + 2) + 6) + 14 (τ+1)(⌊log₂(N+1)⌋+1) · 3 (⌊log₂ τ⌋ + 2)²` steps. -/
theorem node_product_le (hold : KWin N Cold) (hc : KWin N Cc) (hu : KWin N Cu)
    (hcap : ∀ a b, a ≤ b → b ≤ N → Cold a b ≤ τ ∧ Cc a b ≤ τ ∧ Cu a b ≤ τ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    nodeBuildSteps Cc Cu N k + 2 * nodeEvals τ Cold Cc Cu N k * (3 * (Nat.log 2 τ + 2) ^ 2) ≤
      2 * (41 * τ * (Nat.log 2 τ + 2) + 6) +
        14 * (τ + 1) * (Nat.log 2 (N + 1) + 1) * (3 * (Nat.log 2 τ + 2) ^ 2) := by
  have hB := nodeBuildSteps_le hc hu (fun a b h1 h2 => (hcap a b h1 h2).2) hk1 hkN
  have hE := (nodeEvals_le_cost τ Cold Cc Cu N k).trans (nodeCost_le hold hc hu hcap hk1 hkN)
  have hE' : 2 * nodeEvals τ Cold Cc Cu N k ≤ 14 * (τ + 1) * (Nat.log 2 (N + 1) + 1) := by
    have : 40 * (τ + 1) * (Nat.log 2 (N + 1) + 1) = 40 * ((τ + 1) * (Nat.log 2 (N + 1) + 1)) := by
      ring
    have h2 : 14 * (τ + 1) * (Nat.log 2 (N + 1) + 1) =
        14 * ((τ + 1) * (Nat.log 2 (N + 1) + 1)) := by ring
    omega
  have := Nat.mul_le_mul_right (3 * (Nat.log 2 τ + 2) ^ 2) hE'
  omega

end RangeLIS
