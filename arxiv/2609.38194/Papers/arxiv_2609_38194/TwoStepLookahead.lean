module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38194.BranchAndReduce
public import Papers.arxiv_2609_38194.MovingHorizon

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# Two-Step Lookahead (`ABR²` / `MHABR²`) and Method Optimality Hierarchy

This module formalizes the two-step lookahead extension (`ABR²` and `MHABR²`) introduced in
Section 5.5 together with the theoretical optimality relationships across
`CART`, `ABR`, `ABR²`, `MHABR`, `MHABR²`, `BR`, and restricted-threshold binarizations depicted in
Figure 3.

## Main declarations
- `Papers.arxiv_2609_38194.abrTwoStep`, `Papers.arxiv_2609_38194.abrTwoStepLoss`,
  `Papers.arxiv_2609_38194.abrTwoStepTree`,
  `Papers.arxiv_2609_38194.abrTwoStep_three_eq_optimalLoss`: two-step lookahead root solver
  `ABR²` and its depth-$3$ exact global optimality.
- `Papers.arxiv_2609_38194.mhabrTwoStepNodeStep`, `Papers.arxiv_2609_38194.mhabrTwoStepRun`,
  `Papers.arxiv_2609_38194.mhabrTwoStep`, `Papers.arxiv_2609_38194.mhabrTwoStepLoss`,
  `Papers.arxiv_2609_38194.mhabrTwoStepTree`,
  `Papers.arxiv_2609_38194.mhabrTwoStepAcceptedLosses`,
  `Papers.arxiv_2609_38194.mhabrTwoStepAcceptedLosses_chain_gt`,
  `Papers.arxiv_2609_38194.mhabrTwoStepLoss_le_cartLoss`,
  `Papers.arxiv_2609_38194.mhabrTwoStepLoss_le_abrTwoStepLoss`,
  `Papers.arxiv_2609_38194.mhabrTwoStepLoss_three_eq_optimalLoss`: moving-horizon two-step
  refinement `MHABR²`, strict descent of accepted losses, `CART`/`ABR²` bounds, and depth-$3$
  exact global optimality.
- `Papers.arxiv_2609_38194.abrTwoStepLoss_false_le_abrLoss_false`,
  `Papers.arxiv_2609_38194.fig_relationship_no_reduce_chain`,
  `Papers.arxiv_2609_38194.fig_relationship_mh_improvements`,
  `Papers.arxiv_2609_38194.restrictedThresholdTrees`,
  `Papers.arxiv_2609_38194.optimalLoss_le_restrictedThresholdOptimalLoss`,
  `Papers.arxiv_2609_38194.optimalLoss_le_restrictedThresholdOptimalLoss_le_mem`,
  `Papers.arxiv_2609_38194.exists_binarization_strict_gap`: optimality chain across `CART`,
  unreduced `ABR`, unreduced `ABR²`, `MHABR`, `MHABR²`, exact `BR`, and binarization threshold
  restrictions.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex:1386-1404`):
- `\label{MHABR2}`: `abrTwoStep`, `abrTwoStepLoss`, `abrTwoStepTree`, `abrTwoStep_depth`,
  `abrTwoStepTree_depth`, `abrTwoStep_fst_eq_empiricalLoss`, `abrTwoStepLoss_eq_empiricalLoss`,
  `abrTwoStepLoss_le_cartLoss`, `optimalLoss_le_abrTwoStepLoss`,
  `abrTwoStep_three_eq_optimalLoss`, `abrTwoStepLoss_three_eq_optimalLoss`,
  `mhabrTwoStepNodeStep`, `mhabrTwoStepRun`, `mhabrTwoStep`, `mhabrTwoStepLoss`,
  `mhabrTwoStepTree`, `mhabrTwoStepAcceptedLosses`, `mhabrTwoStepTree_depth`,
  `mhabrTwoStepLoss_eq_empiricalLoss`, `mhabrTwoStepAcceptedLosses_ne_nil`,
  `mhabrTwoStepAcceptedLosses_head`, `mhabrTwoStepAcceptedLosses_getLast`,
  `mhabrTwoStepAcceptedLosses_chain_gt`, `mhabrTwoStepAcceptedLosses_chain_ge`,
  `mhabrTwoStepLoss_le_cartLoss`, `optimalLoss_le_mhabrTwoStepLoss`,
  `mhabrTwoStepLoss_le_abrTwoStepLoss`, `mhabrTwoStepLoss_two_eq_optimalLoss`,
  `mhabrTwoStepLoss_three_eq_optimalLoss`,
  `empiricalLoss_mhabrTwoStepTree_three_eq_optimalLoss`.
- `\label{fig_relationship}`: `abrTwoStepLoss_false_le_abrLoss_false`,
  `fig_relationship_no_reduce_chain`, `fig_relationship_mh_improvements`,
  `restrictedThresholdTrees`, `optimalLoss_le_restrictedThresholdOptimalLoss`,
  `optimalLoss_le_restrictedThresholdOptimalLoss_le_mem`,
  `exists_binarization_strict_gap`. Note: the prose (`main.tex:1388`, nodes $\{1,2,3\}$), diagram
  `RLexplain_new.pdf` (`CART(d - 2)`), and `tab_gap_d4` identify the $2$-step lookahead rule even
  though the display at `main.tex:1392` writes `d - d_{sub} ≤ 1` vs `d - d_{sub} ≤ 2` using a
  $1$-indexed level offset.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Two-Step Lookahead Root Search (`ABR²`) -/

section TwoStepAbr
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Two-step lookahead root tree search `abrTwoStep` (`ABR²`), coinciding with `approxTreeSearch`
for $d \le 2$ and evaluating depth-$(d - 1)$ child subproblems via `approxTreeSearch` for
$d \ge 3$. -/
noncomputable def abrTwoStep (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  if d ≤ 2 then approxTreeSearch D useReduction I d
  else (List.finRange p).foldl (fun st a ↦ childSplitSearch D useReduction I a
    (fun J ↦ approxTreeSearch D useReduction J (d - 1)) st.1 st.2 [candidateIndices D I a])
    (cartLoss D I d, cartTree D I d)
lemma abrTwoStep_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStep D useReduction I d = if d ≤ 2 then approxTreeSearch D useReduction I d
      else (List.finRange p).foldl (fun st a ↦ childSplitSearch D useReduction I a
        (fun J ↦ approxTreeSearch D useReduction J (d - 1)) st.1 st.2 [candidateIndices D I a])
        (cartLoss D I d, cartTree D I d) := by rfl

/-- Empirical training loss returned by two-step lookahead `ABR²`. -/
noncomputable def abrTwoStepLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  (abrTwoStep D useReduction I d).1
lemma abrTwoStepLoss_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStepLoss D useReduction I d = (abrTwoStep D useReduction I d).1 := by rfl

/-- Decision tree returned by two-step lookahead `ABR²`. -/
noncomputable def abrTwoStepTree (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    AxisAlignedTree (Fin p) ℝ Y :=
  (abrTwoStep D useReduction I d).2
lemma abrTwoStepTree_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStepTree D useReduction I d = (abrTwoStep D useReduction I d).2 := by rfl

private lemma abrTwoStep_inv (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (abrTwoStep D useReduction I d).2.depth = d ∧
      (abrTwoStep D useReduction I d).1 = empiricalLoss D I (abrTwoStep D useReduction I d).2 ∧
      (abrTwoStep D useReduction I d).1 ≤ cartLoss D I d := by
  rw [abrTwoStep_def]; by_cases hd : d ≤ 2
  · simp only [hd, ↓reduceIte]
    rw [← abrTree_def, ← abrLoss_def]
    exact ⟨abrTree_depth D useReduction I d, abrLoss_eq_empiricalLoss D useReduction I d,
      abrLoss_le_cartLoss D useReduction I d⟩
  · simp only [hd, ↓reduceIte]
    exact foldl_childSplitSearch_invariants D useReduction I d (by omega)
      (fun J ↦ approxTreeSearch D useReduction J (d - 1))
      (fun J ↦ by rw [← abrTree_def, abrTree_depth])
      (fun J ↦ by rw [← abrLoss_def, ← abrTree_def, abrLoss_eq_empiricalLoss])
      (List.finRange p) (cartLoss D I d) (cartTree D I d) (cartTree_depth D I d)
      (cartLoss_def D I d)

/-- The tree returned by `abrTwoStep D useReduction I d` has exact depth $d$. -/
@[simp] theorem abrTwoStep_depth (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (abrTwoStep D useReduction I d).2.depth = d := (abrTwoStep_inv D useReduction I d).1
/-- The tree `abrTwoStepTree D useReduction I d` has exact depth $d$. -/
@[simp] theorem abrTwoStepTree_depth (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (abrTwoStepTree D useReduction I d).depth = d := abrTwoStep_depth D useReduction I d
/-- The loss returned by `abrTwoStep D useReduction I d` equals the empirical loss of its tree. -/
theorem abrTwoStep_fst_eq_empiricalLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (abrTwoStep D useReduction I d).1 = empiricalLoss D I (abrTwoStep D useReduction I d).2 :=
  (abrTwoStep_inv D useReduction I d).2.1
/-- `abrTwoStepLoss` equals the empirical loss of `abrTwoStepTree`. -/
theorem abrTwoStepLoss_eq_empiricalLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStepLoss D useReduction I d = empiricalLoss D I (abrTwoStepTree D useReduction I d) :=
  abrTwoStep_fst_eq_empiricalLoss D useReduction I d
/-- Two-step lookahead `ABR²` never exceeds the `CART` baseline loss $W_d(\mathcal{I})$. -/
theorem abrTwoStepLoss_le_cartLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStepLoss D useReduction I d ≤ cartLoss D I d := (abrTwoStep_inv D useReduction I d).2.2
/-- Globally optimal depth-$d$ loss never exceeds `abrTwoStepLoss`. -/
theorem optimalLoss_le_abrTwoStepLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    optimalLoss D d I ≤ abrTwoStepLoss D useReduction I d := by
  rw [abrTwoStepLoss_eq_empiricalLoss]
  exact optimalLoss_le_empiricalLoss D I (abrTwoStepTree_depth D useReduction I d)
/-- For $d \le 2$, `abrTwoStepLoss` coincides with `abrLoss`. -/
theorem abrTwoStepLoss_of_le_two (useReduction : Bool) (I : Finset (Fin n)) {d : ℕ} (hd : d ≤ 2) :
    abrTwoStepLoss D useReduction I d = abrLoss D useReduction I d := by
  rw [abrTwoStepLoss_def, abrTwoStep_def]; simp only [hd, ↓reduceIte, abrLoss_def]
/-- At depth $3$, the two-step lookahead method `abrTwoStep` achieves exact global optimality
$( \mathrm{abrTwoStep}(D, \mathcal{I}, 3) )_1 = V_3(\mathcal{I})$ with or without reduction. -/
theorem abrTwoStep_three_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    (abrTwoStep D useReduction I 3).1 = optimalLoss D 3 I := by
  rw [abrTwoStep_def]; simp only [show ¬ (3 ≤ 2) by omega, ↓reduceIte]
  have hlip : ∀ (a : Fin p) (k₁ k₂ : ℕ),
      |((((approxTreeSearch D useReduction (leftChildSamples D I a k₁) 2).1 +
          (approxTreeSearch D useReduction (rightChildSamples D I a k₁) 2).1 : ℕ) : ℤ) -
        ((((approxTreeSearch D useReduction (leftChildSamples D I a k₂) 2).1 +
          (approxTreeSearch D useReduction (rightChildSamples D I a k₂) 2).1 : ℕ) : ℤ)))| ≤
        |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)| := fun a k₁ k₂ ↦ by
    simp only [← abrLoss_def, abrLoss_two_eq_optimalLoss, ← splitOptimalLoss_succ]
    exact abs_splitOptimalLoss_sub_le D I a k₁ k₂ (by omega)
  rw [foldl_childSplitSearch_exact_fst D useReduction I
    (fun J ↦ approxTreeSearch D useReduction J 2) (fun _ ↦ hlip) (List.finRange p)
    (cartLoss D I 3, cartTree D I 3)]
  have hfeat : (fun a : Fin p ↦ ((candidateIndices D I a).image
      (fun k ↦ (approxTreeSearch D useReduction (leftChildSamples D I a k) 2).1 +
        (approxTreeSearch D useReduction (rightChildSamples D I a k) 2).1)).min'
        ((candidateIndices_nonempty D I a).image _)) = featureOptimalLoss D 3 I := by
    ext a; rw [featureOptimalLoss_def]; congr 1; ext v
    simp [← abrLoss_def, abrLoss_two_eq_optimalLoss]
  simp_rw [hfeat]
  exact min'_insert_toFinset_finRange_eq _ _ _ (optimalLoss_le_cartLoss D I 3)
    (optimalLoss_eq_min_featureOptimalLoss D I (by omega))
/-- At depth $3$, `abrTwoStepLoss` equals $V_3(\mathcal{I})$ with or without reduction. -/
theorem abrTwoStepLoss_three_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    abrTwoStepLoss D useReduction I 3 = optimalLoss D 3 I :=
  abrTwoStep_three_eq_optimalLoss D useReduction I
end TwoStepAbr

/-! ### Moving-Horizon Two-Step Lookahead (`MHABR²`) -/

section MovingHorizonTwoStep
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Single breadth-first node refinement step of `MHABR²` at $0$-based node $u$, solving each
reached-sample subproblem via two-step lookahead `abrTwoStep` and accepting strict improvements. -/
noncomputable def mhabrTwoStepNodeStep (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) (u : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ :=
  let U := state.1; let T := state.2.1; let acc := state.2.2
  let dSub := d - nodeDepth u; let It := reachedSamples D I T u
  if It.Nonempty then
    let Ut := empiricalLoss D It (T.subtreeAt u); let sub := abrTwoStep D useReduction It dSub
    if sub.1 < Ut then (U - Ut + sub.1, T.replaceSubtree u sub.2, acc ++ [U - Ut + sub.1])
    else state
  else state
lemma mhabrTwoStepNodeStep_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) (u : ℕ) :
    mhabrTwoStepNodeStep D useReduction I d state u =
      let U := state.1; let T := state.2.1; let acc := state.2.2
      let dSub := d - nodeDepth u; let It := reachedSamples D I T u
      if It.Nonempty then
        let Ut := empiricalLoss D It (T.subtreeAt u); let sub := abrTwoStep D useReduction It dSub
        if sub.1 < Ut then (U - Ut + sub.1, T.replaceSubtree u sub.2, acc ++ [U - Ut + sub.1])
        else state
      else state := by rfl

/-- Full execution state `(U, T, acceptedLosses)` of `MHABR²`, initialized from `CART` at depth
$d$ and folding `mhabrTwoStepNodeStep` over `u ∈ List.range (2 ^ (d - 1) - 1)`. -/
noncomputable def mhabrTwoStepRun (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ :=
  (List.range (2 ^ (d - 1) - 1)).foldl (mhabrTwoStepNodeStep D useReduction I d)
    (cartLoss D I d, cartTree D I d, [cartLoss D I d])
lemma mhabrTwoStepRun_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepRun D useReduction I d =
      (List.range (2 ^ (d - 1) - 1)).foldl (mhabrTwoStepNodeStep D useReduction I d)
        (cartLoss D I d, cartTree D I d, [cartLoss D I d]) := by rfl

/-- Two-step moving-horizon approximate branch-and-reduce method `MHABR²`, returning `(U, T)`. -/
noncomputable def mhabrTwoStep (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  ((mhabrTwoStepRun D useReduction I d).1, (mhabrTwoStepRun D useReduction I d).2.1)
lemma mhabrTwoStep_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStep D useReduction I d =
      ((mhabrTwoStepRun D useReduction I d).1, (mhabrTwoStepRun D useReduction I d).2.1) := by rfl

/-- Final empirical loss returned by `mhabrTwoStep`. -/
noncomputable def mhabrTwoStepLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  (mhabrTwoStep D useReduction I d).1
lemma mhabrTwoStepLoss_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepLoss D useReduction I d = (mhabrTwoStep D useReduction I d).1 := by rfl

/-- Final depth-$d$ decision tree returned by `mhabrTwoStep`. -/
noncomputable def mhabrTwoStepTree (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    AxisAlignedTree (Fin p) ℝ Y := (mhabrTwoStep D useReduction I d).2
lemma mhabrTwoStepTree_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepTree D useReduction I d = (mhabrTwoStep D useReduction I d).2 := by rfl

/-- Chronological sequence of total training losses from initial `CART` through all accepted
`MHABR²` updates. -/
noncomputable def mhabrTwoStepAcceptedLosses (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    List ℕ := (mhabrTwoStepRun D useReduction I d).2.2
lemma mhabrTwoStepAcceptedLosses_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepAcceptedLosses D useReduction I d =
      (mhabrTwoStepRun D useReduction I d).2.2 := by rfl

private lemma getLast_append_singleton_two :
    ∀ (l : List ℕ) (x : ℕ) (h : l ++ [x] ≠ []), (l ++ [x]).getLast h = x
  | [], _, _ | [_], _, _ => rfl
  | _ :: b :: t, x, _ => getLast_append_singleton_two (b :: t) x (by simp)
private lemma isChain_append_singleton_two {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ} (hl : l ≠ []) {x : ℕ},
      l.IsChain R → R (l.getLast hl) x → (l ++ [x]).IsChain R
  | [], hl, _, _, _ => (hl rfl).elim
  | [_], _, _, _, hrel => by simpa using hrel
  | a :: b :: t, _, x, hch, hrel => by
    change List.IsChain R (a :: b :: (t ++ [x]))
    rw [List.isChain_cons_cons] at hch ⊢
    exact ⟨hch.1, isChain_append_singleton_two (List.cons_ne_nil b t) hch.2 hrel⟩
private lemma isChain_gt_imp_ge_two : ∀ {l : List ℕ}, l.IsChain (· > ·) → l.IsChain (· ≥ ·)
  | [], _ | [_], _ => by simp
  | _ :: b :: t, h => by
    simp only [List.isChain_cons_cons] at h ⊢; exact ⟨h.1.le, isChain_gt_imp_ge_two h.2⟩
private def mhTwoStepInv (I : Finset (Fin n)) (d initU : ℕ)
    (st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) : Prop :=
  st.2.1.depth = d ∧ st.1 = empiricalLoss D I st.2.1 ∧ st.1 ≤ initU ∧
    ∃ hne : st.2.2 ≠ [], st.2.2.head? = some initU ∧ st.2.2.getLast hne = st.1 ∧
      st.2.2.IsChain (· > ·)
private lemma mhTwoStepInit_inv (I : Finset (Fin n)) (d : ℕ) :
    mhTwoStepInv D I d (cartLoss D I d) (cartLoss D I d, cartTree D I d, [cartLoss D I d]) :=
  ⟨cartTree_depth D I d, cartLoss_def D I d, le_rfl, List.cons_ne_nil _ _, rfl, rfl, by simp⟩
private lemma mhabrTwoStepNodeStep_inv (useReduction : Bool) (I : Finset (Fin n))
    {d initU u : ℕ} (hu : nodeDepth u ≤ d)
    {st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ} (hinv : mhTwoStepInv D I d initU st) :
    mhTwoStepInv D I d initU (mhabrTwoStepNodeStep D useReduction I d st u) ∧
      (mhabrTwoStepNodeStep D useReduction I d st u).1 ≤ st.1 := by
  rcases st with ⟨U, T, acc⟩
  rcases hinv with ⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩
  dsimp only at hdepth hloss hle_init hne hhead hlast hchain
  rw [mhabrTwoStepNodeStep_def]; dsimp only
  by_cases hIt : (reachedSamples D I T u).Nonempty
  · simp only [hIt, ↓reduceIte]
    set Ut := empiricalLoss D (reachedSamples D I T u) (T.subtreeAt u)
    set sub := abrTwoStep D useReduction (reachedSamples D I T u) (d - nodeDepth u)
    by_cases hlt : sub.1 < Ut
    · simp only [hlt, ↓reduceIte]
      have ht : nodeDepth u ≤ T.depth := hdepth ▸ hu
      have hUt_le : Ut ≤ U := hloss ▸ empiricalLoss_subtreeAt_le D I ht
      have hsubD : sub.2.depth = T.depth - nodeDepth u := by
        rw [hdepth, abrTwoStep_depth]
      have hsubL : sub.1 = empiricalLoss D (reachedSamples D I T u) sub.2 :=
        abrTwoStep_fst_eq_empiricalLoss D useReduction _ _
      have hadd := empiricalLoss_replaceSubtree_add D I ht hsubD
      rw [← hloss, ← hsubL] at hadd
      have hU' : U - Ut + sub.1 = empiricalLoss D I (T.replaceSubtree u sub.2) := by omega
      have hU'_lt : U - Ut + sub.1 < U := by omega
      have hne' : acc ++ [U - Ut + sub.1] ≠ [] := by simp
      have hhead' : (acc ++ [U - Ut + sub.1]).head? = some initU := by
        cases acc with | nil => exact (hne rfl).elim | cons a t => exact hhead
      refine ⟨⟨by dsimp only; rw [AxisAlignedTree.replaceSubtree_depth, hdepth], hU',
        hU'_lt.le.trans hle_init, hne', hhead', getLast_append_singleton_two acc _ hne',
        isChain_append_singleton_two hne hchain (by rw [hlast]; exact hU'_lt)⟩, hU'_lt.le⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩, le_rfl⟩
  · simp only [hIt, ↓reduceIte]
    exact ⟨⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩, le_rfl⟩
private lemma foldl_mhabrTwoStepNodeStep_inv (useReduction : Bool) (I : Finset (Fin n))
    (d initU : ℕ) {us : List ℕ} (hus : ∀ u ∈ us, nodeDepth u ≤ d)
    {st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ} (hinv : mhTwoStepInv D I d initU st) :
    mhTwoStepInv D I d initU (us.foldl (mhabrTwoStepNodeStep D useReduction I d) st) ∧
      (us.foldl (mhabrTwoStepNodeStep D useReduction I d) st).1 ≤ st.1 := by
  induction us generalizing st with
  | nil => exact ⟨hinv, le_rfl⟩
  | cons u us ih =>
    simp only [List.foldl_cons]
    obtain ⟨hinv1, hle1⟩ := mhabrTwoStepNodeStep_inv D useReduction I
      (hus u List.mem_cons_self) hinv
    obtain ⟨hinv2, hle2⟩ := ih (fun v hv ↦ hus v (List.mem_cons_of_mem u hv)) hinv1
    exact ⟨hinv2, hle2.trans hle1⟩
private lemma mhabrTwoStepRun_inv (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhTwoStepInv D I d (cartLoss D I d) (mhabrTwoStepRun D useReduction I d) := by
  rw [mhabrTwoStepRun_def]
  refine (foldl_mhabrTwoStepNodeStep_inv D useReduction I d (cartLoss D I d) (fun u hu ↦ ?_)
    (mhTwoStepInit_inv D I d)).1
  have hlt := nodeDepth_lt_sub (D := d) (mem_nonLeafAdj.mpr (List.mem_range.mp hu)); omega

/-- `mhabrTwoStepTree D useReduction I d` has exact depth $d$. -/
@[simp] theorem mhabrTwoStepTree_depth (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrTwoStepTree D useReduction I d).depth = d :=
  (mhabrTwoStepRun_inv D useReduction I d).1
/-- `mhabrTwoStepLoss` equals the empirical loss of `mhabrTwoStepTree`. -/
theorem mhabrTwoStepLoss_eq_empiricalLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepLoss D useReduction I d = empiricalLoss D I (mhabrTwoStepTree D useReduction I d) :=
  (mhabrTwoStepRun_inv D useReduction I d).2.1
/-- The accepted-loss history `mhabrTwoStepAcceptedLosses` is nonempty. -/
theorem mhabrTwoStepAcceptedLosses_ne_nil (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepAcceptedLosses D useReduction I d ≠ [] :=
  (mhabrTwoStepRun_inv D useReduction I d).2.2.2.choose
/-- The initial entry $U^{(0)}$ of `mhabrTwoStepAcceptedLosses` equals $W_d(\mathcal{I})$. -/
@[simp] theorem mhabrTwoStepAcceptedLosses_head (useReduction : Bool) (I : Finset (Fin n))
    (d : ℕ) : (mhabrTwoStepAcceptedLosses D useReduction I d).head? = some (cartLoss D I d) :=
  (mhabrTwoStepRun_inv D useReduction I d).2.2.2.choose_spec.1
/-- The final entry of `mhabrTwoStepAcceptedLosses` equals `mhabrTwoStepLoss`. -/
theorem mhabrTwoStepAcceptedLosses_getLast (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (hne : mhabrTwoStepAcceptedLosses D useReduction I d ≠ []) :
    (mhabrTwoStepAcceptedLosses D useReduction I d).getLast hne =
      mhabrTwoStepLoss D useReduction I d :=
  (mhabrTwoStepRun_inv D useReduction I d).2.2.2.choose_spec.2.1
/-- Every accepted update of `MHABR²` strictly decreases training loss. -/
theorem mhabrTwoStepAcceptedLosses_chain_gt (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrTwoStepAcceptedLosses D useReduction I d).IsChain (· > ·) :=
  (mhabrTwoStepRun_inv D useReduction I d).2.2.2.choose_spec.2.2
/-- Monotone non-increase across accepted updates of `MHABR²`. -/
theorem mhabrTwoStepAcceptedLosses_chain_ge (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrTwoStepAcceptedLosses D useReduction I d).IsChain (· ≥ ·) :=
  isChain_gt_imp_ge_two (mhabrTwoStepAcceptedLosses_chain_gt D useReduction I d)
/-- `MHABR²` never exceeds the `CART` loss $W_d(\mathcal{I})$. -/
theorem mhabrTwoStepLoss_le_cartLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTwoStepLoss D useReduction I d ≤ cartLoss D I d :=
  (mhabrTwoStepRun_inv D useReduction I d).2.2.1
/-- The globally optimal depth-$d$ loss never exceeds `mhabrTwoStepLoss`. -/
theorem optimalLoss_le_mhabrTwoStepLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    optimalLoss D d I ≤ mhabrTwoStepLoss D useReduction I d := by
  rw [mhabrTwoStepLoss_eq_empiricalLoss]
  exact optimalLoss_le_empiricalLoss D I (mhabrTwoStepTree_depth D useReduction I d)

/-- For every depth $d \in \mathbb{N}$, `MHABR²` never exceeds the root `ABR²` loss. -/
theorem mhabrTwoStepLoss_le_abrTwoStepLoss (useReduction : Bool) (I : Finset (Fin n)) :
    ∀ d : ℕ, mhabrTwoStepLoss D useReduction I d ≤ abrTwoStepLoss D useReduction I d
  | 0 => (mhabrTwoStepLoss_le_cartLoss D useReduction I 0).trans
    (by rw [cartLoss_zero, abrTwoStepLoss_of_le_two D useReduction I (by omega), abrLoss_zero])
  | 1 => (mhabrTwoStepLoss_le_cartLoss D useReduction I 1).trans
    (by rw [cartLoss_one_eq_optimalLoss, abrTwoStepLoss_of_le_two D useReduction I (by omega),
      abrLoss_one_eq_optimalLoss])
  | d' + 2 => by
    have hpow : 2 ≤ 2 ^ (d' + 2 - 1) :=
      (show 2 = 2 ^ 1 from rfl).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (d' + 2 - 1) - 1 = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [mhabrTwoStepLoss_def, mhabrTwoStep_def, mhabrTwoStepRun_def, hm,
      List.range_succ_eq_map, List.foldl_cons]
    obtain ⟨hinv1, _⟩ := mhabrTwoStepNodeStep_inv D useReduction I (u := 0) (by simp)
      (mhTwoStepInit_inv D I (d' + 2))
    have hus : ∀ u ∈ List.map Nat.succ (List.range m), nodeDepth u ≤ d' + 2 := fun u hu ↦ by
      have hmem : u ∈ List.range (2 ^ (d' + 2 - 1) - 1) := by
        rw [hm, List.range_succ_eq_map]; exact List.mem_cons_of_mem 0 hu
      have hlt := nodeDepth_lt_sub (D := d' + 2) (mem_nonLeafAdj.mpr (List.mem_range.mp hmem))
      omega
    refine (foldl_mhabrTwoStepNodeStep_inv D useReduction I (d' + 2) (cartLoss D I (d' + 2)) hus
      hinv1).2.trans ?_
    rw [mhabrTwoStepNodeStep_def]; dsimp only
    rw [nodeDepth_zero, Nat.sub_zero, reachedSamples_zero, AxisAlignedTree.subtreeAt_zero_eq,
      ← cartLoss_def]
    by_cases hI : I.Nonempty
    · simp only [hI, ↓reduceIte]
      have habr2_le := abrTwoStepLoss_le_cartLoss D useReduction I (d' + 2)
      rw [abrTwoStepLoss_def] at habr2_le ⊢; split_ifs with hlt <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp

/-- At depth $2$, `MHABR²` attains exact global optimality $V_2(\mathcal{I})$. -/
theorem mhabrTwoStepLoss_two_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    mhabrTwoStepLoss D useReduction I 2 = optimalLoss D 2 I := by
  refine le_antisymm ?_ (optimalLoss_le_mhabrTwoStepLoss D useReduction I 2)
  calc mhabrTwoStepLoss D useReduction I 2
      ≤ abrTwoStepLoss D useReduction I 2 := mhabrTwoStepLoss_le_abrTwoStepLoss D useReduction I 2
    _ = abrLoss D useReduction I 2 := abrTwoStepLoss_of_le_two D useReduction I (le_refl 2)
    _ = optimalLoss D 2 I := abrLoss_two_eq_optimalLoss D useReduction I

/-- At depth $3$, `MHABR²` attains exact global optimality $V_3(\mathcal{I})$ with or without
candidate reduction. -/
theorem mhabrTwoStepLoss_three_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    mhabrTwoStepLoss D useReduction I 3 = optimalLoss D 3 I :=
  le_antisymm ((mhabrTwoStepLoss_le_abrTwoStepLoss D useReduction I 3).trans
    (abrTwoStepLoss_three_eq_optimalLoss D useReduction I).le)
    (optimalLoss_le_mhabrTwoStepLoss D useReduction I 3)

/-- The depth-$3$ tree returned by `MHABR²` achieves empirical loss $V_3(\mathcal{I})$. -/
theorem empiricalLoss_mhabrTwoStepTree_three_eq_optimalLoss (useReduction : Bool)
    (I : Finset (Fin n)) :
    empiricalLoss D I (mhabrTwoStepTree D useReduction I 3) = optimalLoss D 3 I := by
  rw [← mhabrTwoStepLoss_eq_empiricalLoss, mhabrTwoStepLoss_three_eq_optimalLoss]
end MovingHorizonTwoStep

/-! ### Theoretical Optimality Hierarchy and Binarization Gap -/

section AlgorithmRelationships
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- When candidate reduction is disabled, two-step lookahead `ABR²` never exceeds one-step `ABR`
in training loss (i.e. $\texttt{ABR} \le \texttt{ABR}^2$ in optimality). -/
theorem abrTwoStepLoss_false_le_abrLoss_false (I : Finset (Fin n)) (d : ℕ) :
    abrTwoStepLoss D false I d ≤ abrLoss D false I d := by
  by_cases hd : d ≤ 2
  · exact (abrTwoStepLoss_of_le_two D false I hd).le
  · rw [abrLoss_false_eq_approxOptimalLoss]
    obtain ⟨a₀, k₀, hk₀, heq₀⟩ := exists_split_eq_approxOptimalLoss D (d := d) I (by omega)
    rw [← heq₀, abrTwoStepLoss_def, abrTwoStep_def]; simp only [hd, ↓reduceIte]
    rw [foldl_childSplitSearch_exact_fst D false I
      (fun J ↦ approxTreeSearch D false J (d - 1)) (fun h ↦ (Bool.false_ne_true h).elim)
      (List.finRange p) (cartLoss D I d, cartTree D I d)]
    let f2 := fun a (k : ℕ) ↦ (approxTreeSearch D false (leftChildSamples D I a k) (d - 1)).1 +
      (approxTreeSearch D false (rightChildSamples D I a k) (d - 1)).1
    let feat2 := fun a : Fin p ↦ ((candidateIndices D I a).image (f2 a)).min'
      ((candidateIndices_nonempty D I a).image _)
    have hle1 : ((insert (cartLoss D I d) ((List.finRange p).toFinset.image feat2)).min'
        (Finset.insert_nonempty _ _)) ≤ feat2 a₀ :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (List.mem_toFinset.mpr (List.mem_finRange a₀))))
    have hle2 : feat2 a₀ ≤ f2 a₀ k₀ :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk₀)
    have hle3 : f2 a₀ k₀ ≤ approxSplitLoss D d I a₀ k₀ := by
      dsimp only [f2]; rw [approxSplitLoss_def, ← abrLoss_def, ← abrLoss_def]
      exact Nat.add_le_add
        (abrLoss_le_cartLoss D false (leftChildSamples D I a₀ k₀) (d - 1))
        (abrLoss_le_cartLoss D false (rightChildSamples D I a₀ k₀) (d - 1))
    exact (hle1.trans hle2).trans hle3

/-- Complete unreduced optimality chain from `CART` through `ABR` and `ABR²` to exact `BR`
(reverse inequalities in misclassification loss):
`V_d(I) = (exactTreeSearch D I d).1 ≤ abrTwoStepLoss D false I d ≤ abrLoss D false I d ≤
cartLoss D I d`. -/
theorem fig_relationship_no_reduce_chain (I : Finset (Fin n)) (d : ℕ) :
    (exactTreeSearch D I d).1 = optimalLoss D d I ∧
      optimalLoss D d I ≤ abrTwoStepLoss D false I d ∧
      abrTwoStepLoss D false I d ≤ abrLoss D false I d ∧
      abrLoss D false I d ≤ cartLoss D I d :=
  ⟨exactTreeSearch_fst_eq_optimalLoss D I d,
    optimalLoss_le_abrTwoStepLoss D false I d,
    abrTwoStepLoss_false_le_abrLoss_false D I d,
    abrLoss_le_cartLoss D false I d⟩

/-- Moving-horizon refinement improves over one-shot root search for both `ABR`/`MHABR` and
`ABR²`/`MHABR²`, with exact global optimality at depth $2$ (`ABR`, `MHABR`, `ABR²`, `MHABR²`) and
depth $3$ (`ABR²`, `MHABR²`). -/
theorem fig_relationship_mh_improvements (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (optimalLoss D d I ≤ mhabrLoss D useReduction I d ∧
      mhabrLoss D useReduction I d ≤ abrLoss D useReduction I d ∧
      abrLoss D useReduction I d ≤ cartLoss D I d) ∧
    (optimalLoss D d I ≤ mhabrTwoStepLoss D useReduction I d ∧
      mhabrTwoStepLoss D useReduction I d ≤ abrTwoStepLoss D useReduction I d ∧
      abrTwoStepLoss D useReduction I d ≤ cartLoss D I d) ∧
    (mhabrLoss D useReduction I 2 = optimalLoss D 2 I ∧
      abrLoss D useReduction I 2 = optimalLoss D 2 I) ∧
    (mhabrTwoStepLoss D useReduction I 3 = optimalLoss D 3 I ∧
      abrTwoStepLoss D useReduction I 3 = optimalLoss D 3 I) :=
  ⟨⟨optimalLoss_le_mhabrLoss D useReduction I d, mhabrLoss_le_abrLoss D useReduction I d,
      abrLoss_le_cartLoss D useReduction I d⟩,
    ⟨optimalLoss_le_mhabrTwoStepLoss D useReduction I d,
      mhabrTwoStepLoss_le_abrTwoStepLoss D useReduction I d,
      abrTwoStepLoss_le_cartLoss D useReduction I d⟩,
    ⟨mhabrLoss_two_eq_optimalLoss D useReduction I, abrLoss_two_eq_optimalLoss D useReduction I⟩,
    ⟨mhabrTwoStepLoss_three_eq_optimalLoss D useReduction I,
      abrTwoStepLoss_three_eq_optimalLoss D useReduction I⟩⟩
end AlgorithmRelationships

section BinarizationGap

/-- Family of depth-$d$ axis-aligned decision trees whose split thresholds are restricted to a
prescribed per-feature grid `S : Fin p → Set ℝ` (modeling feature binarization / discretization). -/
def restrictedThresholdTrees {p : ℕ} {Y : Type*} (S : Fin p → Set ℝ) (d : ℕ) :
    Set (AxisAlignedTree (Fin p) ℝ Y) :=
  {T | T.depth = d ∧ ∀ t ∈ branchNodes d, T.splitThreshold t ∈ S (T.splitFeature t)}
lemma restrictedThresholdTrees_def {p : ℕ} {Y : Type*} (S : Fin p → Set ℝ) (d : ℕ) :
    restrictedThresholdTrees (Y := Y) S d =
      {T | T.depth = d ∧ ∀ t ∈ branchNodes d, T.splitThreshold t ∈ S (T.splitFeature t)} := by rfl

/-- Restricting split thresholds to a binarized grid `S` cannot improve upon the continuous
global optimal loss $V_d(\mathcal{I})$. -/
theorem optimalLoss_le_restrictedThresholdOptimalLoss {n p : ℕ} {Y : Type*} [DecidableEq Y]
    (D : Dataset n p Y) (S : Fin p → Set ℝ) (d : ℕ) (I : Finset (Fin n))
    (hne : (restrictedThresholdTrees (Y := Y) S d).Nonempty) :
    optimalLoss D d I ≤ familyOptimalLoss D (restrictedThresholdTrees S d) I := by
  obtain ⟨T, hTmem, hTeq⟩ := exists_mem_empiricalLoss_eq_familyOptimalLoss D hne I
  exact (optimalLoss_le_empiricalLoss D I hTmem.1).trans hTeq.le

/-- Every depth-$d$ restricted-threshold tree (such as one returned on a binarized grid) has
empirical loss at least the binarized optimum (`DL8.5`/`MurTree`), which is at least
$V_d(\mathcal{I})$. -/
theorem optimalLoss_le_restrictedThresholdOptimalLoss_le_mem {n p : ℕ} {Y : Type*} [DecidableEq Y]
    (D : Dataset n p Y) (S : Fin p → Set ℝ) (d : ℕ) (I : Finset (Fin n))
    {T : AxisAlignedTree (Fin p) ℝ Y} (hT : T ∈ restrictedThresholdTrees S d) :
    optimalLoss D d I ≤ familyOptimalLoss D (restrictedThresholdTrees S d) I ∧
      familyOptimalLoss D (restrictedThresholdTrees S d) I ≤ empiricalLoss D I T :=
  ⟨optimalLoss_le_restrictedThresholdOptimalLoss D S d I ⟨T, hT⟩,
    familyOptimalLoss_le_of_mem D I hT⟩

private noncomputable def binarizeGapDataset : Dataset 2 1 (Fin 2) where
  features i _ := if i.val = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)
  labels i := if i.val = 0 then 0 else 1

/-- Feature binarization can incur a strict optimality gap relative to continuous candidate splits:
on a $2$-sample unit-scaled dataset in $[0, 1]$ with labels $0$ at $x = 1/4$ and $1$ at $x = 3/4$,
continuous depth-$1$ `MHABR`/`ABR` attain zero loss whereas restricting thresholds to $\{0, 1\}$
has optimal loss at least $1$. -/
theorem exists_binarization_strict_gap :
    ∃ D : Dataset 2 1 (Fin 2),
      let S : Fin 1 → Set ℝ := fun _ ↦ {0, 1}
      D.IsUnitScaled ∧
      (restrictedThresholdTrees (Y := Fin 2) S 1).Nonempty ∧
      mhabrLoss D true Finset.univ 1 = 0 ∧
      0 < familyOptimalLoss D (restrictedThresholdTrees S 1) Finset.univ ∧
      optimalLoss D 1 Finset.univ <
        familyOptimalLoss D (restrictedThresholdTrees S 1) Finset.univ := by
  let S : Fin 1 → Set ℝ := fun _ ↦ {0, 1}
  have hne : (restrictedThresholdTrees (Y := Fin 2) S 1).Nonempty := by
    refine ⟨AxisAlignedTree.constTree 1 0 0 0, rfl, fun t _ ↦ ?_⟩
    rw [AxisAlignedTree.constTree_splitThreshold]; dsimp only [S]; simp
  have hopt0 : optimalLoss binarizeGapDataset 1 Finset.univ = 0 := by
    let T0 : AxisAlignedTree (Fin 1) ℝ (Fin 2) := AxisAlignedTree.joinSubtrees 0 (1 / 2 : ℝ)
      (AxisAlignedTree.constTree 0 0 0 0) (AxisAlignedTree.constTree 0 0 0 1)
    have hT0_loss : empiricalLoss binarizeGapDataset Finset.univ T0 = 0 := by
      have h0 : T0.eval (binarizeGapDataset.features 0) = 0 := by
        dsimp only [T0]; rw [AxisAlignedTree.eval_joinSubtrees (by rfl)]
        have hle : binarizeGapDataset.features 0 0 ≤ (1 / 2 : ℝ) := by
          dsimp [binarizeGapDataset]; norm_num
        simp only [hle, ↓reduceIte, AxisAlignedTree.eval_constTree]
      have h1 : T0.eval (binarizeGapDataset.features 1) = 1 := by
        dsimp only [T0]; rw [AxisAlignedTree.eval_joinSubtrees (by rfl)]
        have hgt : ¬ (binarizeGapDataset.features 1 0 ≤ (1 / 2 : ℝ)) := by
          dsimp [binarizeGapDataset]; norm_num
        simp only [hgt, ↓reduceIte, AxisAlignedTree.eval_constTree]
      have hlab0 : binarizeGapDataset.labels 0 = 0 := rfl
      have hlab1 : binarizeGapDataset.labels 1 = 1 := rfl
      rw [empiricalLoss_apply, Fin.sum_univ_two, hlab0, hlab1, h0, h1, zeroOneLoss_self,
        zeroOneLoss_self]
    exact Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss _ _ rfl).trans hT0_loss.le)
  have hmhabr0 : mhabrLoss binarizeGapDataset true Finset.univ 1 = 0 :=
    Nat.eq_zero_of_le_zero ((mhabrLoss_le_cartLoss _ true _ 1).trans
      (by rw [cartLoss_one_eq_optimalLoss, hopt0]))
  have hres_pos : 0 < familyOptimalLoss binarizeGapDataset (restrictedThresholdTrees S 1)
      Finset.univ := by
    obtain ⟨T, hT, hTeq⟩ :=
      exists_mem_empiricalLoss_eq_familyOptimalLoss binarizeGapDataset hne Finset.univ
    rw [← hTeq]
    have hθ := hT.2 0 (mem_branchNodes.mpr (by omega))
    dsimp only [S] at hθ
    have hf0 : T.splitFeature 0 = 0 := Fin.eq_zero (T.splitFeature 0)
    have hd0 : (binarizeGapDataset.features 0 0 ≤ T.splitThreshold 0) ↔
        (binarizeGapDataset.features 1 0 ≤ T.splitThreshold 0) := by
      rcases hθ with h0 | h1
      · rw [h0]; dsimp [binarizeGapDataset]; constructor <;> intro h <;> linarith
      · rw [Set.mem_singleton_iff.mp h1]; dsimp [binarizeGapDataset]
        constructor <;> intro _ <;> norm_num
    have hrout : T.routedLeaf (binarizeGapDataset.features 0) =
        T.routedLeaf (binarizeGapDataset.features 1) := by
      rw [T.routedLeaf_eq_routeFrom, T.routedLeaf_eq_routeFrom, hT.1,
        AxisAlignedTree.routeFrom_succ, AxisAlignedTree.routeFrom_succ,
        AxisAlignedTree.routeFrom_zero, AxisAlignedTree.routeFrom_zero, hf0]
      simp only [hd0]
    have hev : T.eval (binarizeGapDataset.features 0) =
        T.eval (binarizeGapDataset.features 1) := by
      rw [AxisAlignedTree.eval_eq_leafLabel_routedLeaf,
        AxisAlignedTree.eval_eq_leafLabel_routedLeaf, hrout]
    have hlab0 : binarizeGapDataset.labels 0 = 0 := rfl
    have hlab1 : binarizeGapDataset.labels 1 = 1 := rfl
    rw [empiricalLoss_apply, Fin.sum_univ_two, hlab0, hlab1, hev]
    by_cases hc : T.eval (binarizeGapDataset.features 1) = 0
    · rw [hc, zeroOneLoss_self, zeroOneLoss_of_ne (by decide)]; omega
    · rw [zeroOneLoss_of_ne (Ne.symm hc)]; omega
  refine ⟨binarizeGapDataset, ?_, hne, hmhabr0, hres_pos, ?_⟩
  · rw [Dataset.isUnitScaled_iff]; intro i _
    dsimp only [binarizeGapDataset]; split_ifs <;> norm_num
  · simpa only [hopt0] using hres_pos
end BinarizationGap

end Papers.arxiv_2609_38194
