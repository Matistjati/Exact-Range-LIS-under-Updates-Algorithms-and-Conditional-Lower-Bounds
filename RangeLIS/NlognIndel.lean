import RangeLIS.NlognCost
import RangeLIS.SqrtIndel

/-!
# Insertions and deletions: the count of nodes belongs to the structure

Proofs. Every operation of `NlognIndelDefs.lean` that counts nodes has the value and the steps of the original one
(`stepRT_forget`, `buildRT_forget`), so the counted run is the run (`rRunT_fst`).
-/

namespace RangeLIS.SqrtIndel

open Steps SqrtAlg Tally

theorem mkBlkT_forget (vs : List ℤ) (T : Ordnode ℤ) : forget (mkBlkT vs T) = mkBlk vs T := by
  simp only [mkBlkT, mkBlk, forget_bind, forget_plain, forget_trees, forget_pure]

theorem waveLT_forget (del : Bool) (lo top : ℤ) (wk : Ordnode ℤ) : ∀ (Bs : List Blk) (T : Ordnode ℤ) (α : ℤ)
    (β : WithTop ℤ), forget (waveLT del lo top wk T α β Bs) = waveL del lo top wk T α β Bs
  | [], _, _, _ => rfl
  | B :: Bs, T, α, β => by
    simp only [waveLT, waveL, forget_bind, forget_plain]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun sr => congrArg _ (funext fun tr => ?_)))
    rcases sr with _ | ⟨α', β'⟩
    · rfl
    · simp only [forget_bind, forget_trees, forget_pure, waveLT_forget del lo top wk Bs]

theorem replaceT_forget (del : Bool) (wk T : Ordnode ℤ) (B : Blk) (vs : List ℤ) (Bs : List Blk) :
    forget (replaceT del wk T B vs Bs) = replaceS del wk T B vs Bs := by
  simp only [replaceT, replaceS, forget_bind, forget_plain, forget_trees, mkBlkT_forget]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun ro => congrArg _ (funext fun rn => congrArg _
    (funext fun α => congrArg _ (funext fun β => congrArg _ (funext fun B' => ?_))))))
  cases α with
  | top => rfl
  | coe a =>
    simp only [forget_bind, forget_plain, forget_pure, waveLT_forget]
    rfl

theorem insBT_forget (wk : Ordnode ℤ) (y : ℤ) : ∀ (Bs : List Blk) (i : ℕ) (T : Ordnode ℤ),
    forget (insBT wk y i T Bs) = insB wk y i T Bs
  | [], _, _ => by simp only [insBT, insB, forget_bind, forget_plain, forget_pure, mkBlkT_forget]
  | B :: Bs, i, T => by
    simp only [insBT, insB, forget_bind, forget_plain, forget_pure, forget_ite, replaceT_forget, insBT_forget wk y Bs]

theorem delBT_forget (wk : Ordnode ℤ) : ∀ (Bs : List Blk) (i : ℕ) (T : Ordnode ℤ),
    forget (delBT wk i T Bs) = delB wk i T Bs
  | [], _, _ => by simp only [delBT, delB, forget_bind, forget_plain, forget_pure]
  | B :: Bs, i, T => by
    simp only [delBT, delB, forget_bind, forget_plain, forget_pure, forget_ite, replaceT_forget, delBT_forget wk Bs]

theorem splitT_forget (m : ℕ) : ∀ (Bs : List Blk) (T : Ordnode ℤ), forget (splitT m T Bs) = splitS m T Bs
  | [], _ => rfl
  | B :: Bs, T => by
    simp only [splitT, splitS, forget_bind, forget_plain, forget_pure, forget_ite, mkBlkT_forget, splitT_forget m Bs]

theorem mergeT_forget (q : ℕ) : ∀ (Bs : List Blk) (T : Ordnode ℤ), forget (mergeT q T Bs) = mergeS q T Bs
  | [], _ => rfl
  | [B], T => rfl
  | B :: C :: Cs, T => by
    rw [mergeT, mergeS]
    simp only [forget_bind, forget_plain, forget_pure, forget_ite, mkBlkT_forget, mergeT_forget q (C :: Cs)]

theorem mergesT_forget (k q : ℕ) : ∀ (j : ℕ) (Bs : List Blk), forget (mergesT k q j Bs) = mergesS k q j Bs
  | 0, _ => rfl
  | j + 1, Bs => by
    simp only [mergesT, mergesS, forget_bind, forget_plain, forget_pure, forget_ite, mergeT_forget,
      mergesT_forget k q j]

theorem balanceT_forget (k : ℕ) (Bs : List Blk) : forget (balanceT k Bs) = balanceS k Bs := by
  simp only [balanceT, balanceS, forget_bind, forget_plain, forget_pure, forget_ite, splitT_forget, mergesT_forget]

theorem finishT_forget (n k : ℕ) (wk : Ordnode ℤ) (Bs : List Blk) : forget (finishT n k wk Bs) = finishS n k wk Bs := by
  simp only [finishT, finishS, forget_bind, forget_plain, forget_pure, balanceT_forget]

theorem insertT_forget (S : IState) (i : ℕ) (y : ℤ) : forget (insertT S i y) = insertI S i y := by
  simp only [insertT, insertI, forget_bind, forget_plain, forget_pure, forget_ite, insBT_forget, finishT_forget]

theorem deleteT_forget (S : IState) (i : ℕ) : forget (deleteT S i) = deleteI S i := by
  simp only [deleteT, deleteI, forget_bind, forget_plain, forget_pure, forget_ite, delBT_forget]
  refine congrArg _ (funext fun _ => ?_)
  split_ifs
  · refine congrArg _ (funext fun p => ?_)
    obtain ⟨_ | z, r⟩ := p
    · simp only [forget_bind, forget_pure, finishT_forget]
    · simp only [forget_bind, forget_plain, forget_pure, forget_ite, finishT_forget]
  · rfl

theorem stepT_forget (S : IState) (o : Op) : forget (stepT S o) = stepI S o := by
  cases o
  · exact insertT_forget _ _ _
  · exact deleteT_forget _ _

theorem chunksT_forget (q : ℕ) : ∀ (fuel : ℕ) (T : Ordnode ℤ) (l : List ℤ),
    forget (chunksT q fuel T l) = chunksS q fuel T l
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | fuel + 1, T, z :: l => by
    simp only [chunksT, chunksS, forget_bind, forget_plain, forget_pure, mkBlkT_forget, chunksT_forget q fuel]

theorem buildT_forget (l : List ℤ) : forget (buildT l) = buildI l := by
  simp only [buildT, buildI, forget_bind, forget_plain, forget_pure, chunksT_forget]

theorem buildRT_forget (l : List ℤ) : forget (buildRT l) = buildR l := by
  simp only [buildRT, buildR, forget_bind, forget_plain, forget_pure, buildT_forget]

theorem stepRT_forget (S : RState) (o : Op) : forget (stepRT S o) = stepR S o := by
  simp only [stepRT, stepR, forget_bind, forget_plain, forget_pure, forget_ite, stepT_forget, buildRT_forget]

/-! ### The run -/

theorem applyAll_snoc (l : List ℤ) (ops : List Op) (o : Op) : applyAll l (ops ++ [o]) = o.apply (applyAll l ops) := by
  simp [applyAll, List.foldl_append]

theorem runR_snoc (l : List ℤ) (ops : List Op) (o : Op) : runR l (ops ++ [o]) = (stepR (runR l ops) o).val := by
  simp [runR, List.foldl_append]

theorem rRunT_snoc (l : List ℤ) (ops : List Op) (o : Op) : rRunT l (ops ++ [o]) = rStep (rRunT l ops) o := by
  simp [rRunT, List.foldl_append]

/-- **The counted run is the run.** -/
theorem rRunT_fst (l : List ℤ) (ops : List Op) : (rRunT l ops).1 = runR l ops := by
  induction ops using List.reverseRecOn with
  | nil => exact val_of_forget (buildRT_forget l)
  | append_singleton ops o ih =>
    rw [rRunT_snoc, runR_snoc, ← ih]
    exact val_of_forget (stepRT_forget _ _)

theorem totalR_fst (l : List ℤ) (ops : List Op) (m : ℕ) :
    (ops.foldl (fun (Sm : RState × ℕ) o => ((stepR Sm.1 o).val, Sm.2 + (stepR Sm.1 o).cost)) ((buildR l).val, m)).1 =
      runR l ops := by
  induction ops using List.reverseRecOn with
  | nil => rfl
  | append_singleton ops o ih => rw [List.foldl_append, runR_snoc, ← ih]; rfl

theorem totalR_snoc (l : List ℤ) (ops : List Op) (o : Op) :
    totalR l (ops ++ [o]) = totalR l ops + (stepR (runR l ops) o).cost := by
  unfold totalR
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, totalR_fst]

end RangeLIS.SqrtIndel
