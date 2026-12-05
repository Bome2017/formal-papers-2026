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

public import Papers.arxiv_2609_38194.CartBaseline
public import Papers.arxiv_2609_38194.ReductionTheory

import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Child-Subtree Approximation (`ABR`) and Moving-Horizon Refinement (`MHABR`)

This module formalizes the child-subtree approximation objective $\widehat{V}_d(\mathcal{I})$,
the approximate branch-and-reduce method (`ABR`), breadth-first subtree index correspondence,
and the moving-horizon approximate branch-and-reduce algorithm (`MHABR`), together with sandwich
bounds relative to `CART`, exact global optimality at depth $2$, zero-loss reduction immunity,
and monotone improvement across accepted moving-horizon updates. Two-step lookahead (`ABR²` /
`MHABR²`) and the optimality hierarchy are formalized in `TwoStepLookahead.lean`.

## Main declarations
- `Papers.arxiv_2609_38194.approxSplitLoss`, `Papers.arxiv_2609_38194.approxFeatureLoss`,
  `Papers.arxiv_2609_38194.approxOptimalLoss`,
  `Papers.arxiv_2609_38194.approxOptimalLoss_le_cartLoss`: child-subtree approximation objective
  $\widehat{V}_d(\mathcal{I})$ and `CART` upper bound.
- `Papers.arxiv_2609_38194.approxSplitSearch`, `Papers.arxiv_2609_38194.approxTreeSearch`,
  `Papers.arxiv_2609_38194.abrLoss`, `Papers.arxiv_2609_38194.abrTree`,
  `Papers.arxiv_2609_38194.abrCandidateEvals`,
  `Papers.arxiv_2609_38194.approxOptimalLoss_le_abrLoss_and_le_cartLoss`,
  `Papers.arxiv_2609_38194.abrLoss_false_eq_approxOptimalLoss`,
  `Papers.arxiv_2609_38194.abrLoss_two_eq_optimalLoss`,
  `Papers.arxiv_2609_38194.abrLoss_eq_zero_of_exists_zero_split`: approximate branch-and-reduce,
  sandwich bounds, unreduced exactness, depth-$2$ optimality, and zero-loss reduction immunity.
- `Papers.arxiv_2609_38194.replaceSubtreeTruncated`,
  `Papers.arxiv_2609_38194.mhtrans_truncated_counterexample`: literal truncated subtree slice
  update and concrete unit-scaled depth-$2$ counterexample.
- `Papers.arxiv_2609_38194.mhabrNodeStep`, `Papers.arxiv_2609_38194.mhabrRun`,
  `Papers.arxiv_2609_38194.mhabr`, `Papers.arxiv_2609_38194.mhabrLoss`,
  `Papers.arxiv_2609_38194.mhabrTree`, `Papers.arxiv_2609_38194.mhabrAcceptedLosses`,
  `Papers.arxiv_2609_38194.mhabrAcceptedLosses_chain_gt`,
  `Papers.arxiv_2609_38194.mhabrLoss_le_cartLoss`,
  `Papers.arxiv_2609_38194.mhabrLoss_le_abrLoss`,
  `Papers.arxiv_2609_38194.mhabrLoss_two_eq_optimalLoss`: moving-horizon refinement, strict
  descent of accepted update losses, `CART` and `ABR` upper bounds, and depth-$2$ optimality.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex` and `appendix.tex`):
- `\label{sec4}`, `\label{approx}`: `approxSplitLoss`, `approxFeatureLoss`, `approxOptimalLoss`,
  `optimalLoss_le_approxSplitLoss`, `optimalLoss_le_approxOptimalLoss`,
  `approxOptimalLoss_le_approxSplitLoss`, `approxOptimalLoss_le_cartLoss`,
  `approxSplitLoss_one_eq`, `approxSplitLoss_two_eq`, `approxOptimalLoss_one_eq`,
  `approxOptimalLoss_two_eq`, `approxSplitLoss_le_splitOptimalLoss_two`.
- `\label{abbnp}`, `\label{rem:approx_reduction}`: `approxSplitSearch`,
  `approxTreeSearch`, `abrLoss`, `abrTree`, `abrCandidateEvals`, `abrCandidateEvals_le_sum_card`,
  `abrTree_depth`, `abrLoss_eq_empiricalLoss`, `approxOptimalLoss_le_abrLoss_and_le_cartLoss`,
  `abrLoss_false_eq_approxOptimalLoss`, `abrLoss_one_eq_optimalLoss`,
  `abrLoss_two_eq_optimalLoss`, `abrLoss_eq_zero_of_exists_zero_split`.
- `\label{mhtrans}`: `oneBasedNode_mem_nonLeafAdj`, `oneBasedLog_eq_nodeDepth`,
  `two_le_mhabrSubtreeDepth`, `oneBasedSubtreeSlice_eq_subtreeLeaves`,
  `oneBasedLocalSlice_eq_levelBranchNodes`, `replaceSubtreeTruncated`,
  `mhtrans_truncated_counterexample`.
- `\label{mhbbnp}`, `\label{mh_monotonicity}`: `mhabrNodeStep`, `mhabrRun`, `mhabr`, `mhabrLoss`,
  `mhabrTree`, `mhabrAcceptedLosses`, `mhabrTree_depth`, `mhabrLoss_eq_empiricalLoss`,
  `mhabrAcceptedLosses_ne_nil`, `mhabrAcceptedLosses_head`, `mhabrAcceptedLosses_getLast`,
  `mhabrAcceptedLosses_chain_gt`, `mhabrAcceptedLosses_chain_ge`, `mhabrLoss_le_cartLoss`,
  `optimalLoss_le_mhabrLoss`, `mhabrLoss_le_abrLoss`, `mhabrLoss_two_eq_optimalLoss`,
  `mhabrLoss_eq_zero_of_abrLoss_eq_zero`, `mhabrLoss_eq_zero_of_exists_zero_split`.

## Formalization Notes
In Eq. `\eqref{mhtrans}` (`main.tex:779-781`), the subtree parameter replacement index range is
printed as $j \in \{0, \dots, d - d_{\mathrm{sub}}\}$ instead of $j \in \{0, \dots,
d_{\mathrm{sub}} - 1\}$ for branch-node split parameters together with $j = d_{\mathrm{sub}}$ for
leaf labels. Because $d - d_{\mathrm{sub}} = \lfloor \log_2 t \rfloor$ is the ancestor depth of $t$
rather than the depth of the subtree rooted at $t$, when $d = 2$ and $t = 1$ ($d_{\mathrm{sub}} =
2$, $d - d_{\mathrm{sub}} = 0$) the printed range updates only the root split ($j = 0$) and leaves
level-$1$ splits and leaves unchanged, violating the loss update $U \leftarrow U - U_t +
U_{\mathrm{sub}}$ in `\label{mhbbnp}`; see `replaceSubtreeTruncated` and
`mhtrans_truncated_counterexample`, whereas `AxisAlignedTree.replaceSubtree` implements the
intended full subtree replacement.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Child-Subtree Approximation Objective -/

section ChildSubtreeApproximation
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Child-subtree approximate root-split objective
$\widehat{V}_d(\mathcal{I}, a, k) = W_{d-1}(\mathcal{I}_{[0, k]}^a) +
W_{d-1}(\mathcal{I}_{[k, n_a]}^a)$ evaluating depth-$(d - 1)$ `CART` losses on the child sets. -/
noncomputable def approxSplitLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) : ℕ :=
  cartLoss D (leftChildSamples D I a k) (d - 1) + cartLoss D (rightChildSamples D I a k) (d - 1)
lemma approxSplitLoss_def (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    approxSplitLoss D d I a k = cartLoss D (leftChildSamples D I a k) (d - 1) +
      cartLoss D (rightChildSamples D I a k) (d - 1) := by rfl
@[simp] lemma approxSplitLoss_succ (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    approxSplitLoss D (d + 1) I a k =
      cartLoss D (leftChildSamples D I a k) d + cartLoss D (rightChildSamples D I a k) d := by rfl

/-- Fixed-feature child-subtree approximate loss
$\widehat{V}_d(\mathcal{I}, a) = \min_{k \in \mathcal{K}^a} \widehat{V}_d(\mathcal{I}, a, k)$. -/
noncomputable def approxFeatureLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) : ℕ :=
  ((candidateIndices D I a).image (approxSplitLoss D d I a)).min'
    ((candidateIndices_nonempty D I a).image _)
lemma approxFeatureLoss_def (d : ℕ) (I : Finset (Fin n)) (a : Fin p) :
    approxFeatureLoss D d I a = ((candidateIndices D I a).image (approxSplitLoss D d I a)).min'
      ((candidateIndices_nonempty D I a).image _) := by rfl
lemma approxFeatureLoss_le_approxSplitLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) {k : ℕ}
    (hk : k ∈ candidateIndices D I a) : approxFeatureLoss D d I a ≤ approxSplitLoss D d I a k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
lemma exists_mem_candidateIndices_eq_approxFeatureLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) :
    ∃ k ∈ candidateIndices D I a, approxSplitLoss D d I a k = approxFeatureLoss D d I a :=
  Finset.mem_image.mp (Finset.min'_mem _ ((candidateIndices_nonempty D I a).image _))

/-- Child-subtree approximate optimal loss $\widehat{V}_d(\mathcal{I})$, equal to $V_0(\mathcal{I})$
at depth $0$ and $\min_{a \in [p], k \in \mathcal{K}^a} \widehat{V}_d(\mathcal{I}, a, k)$ for
$d \ge 1$. -/
noncomputable def approxOptimalLoss (d : ℕ) (I : Finset (Fin n)) : ℕ :=
  if d = 0 then leafOptimalLoss D I
  else (Finset.univ.image (approxFeatureLoss D d I)).min' (Finset.univ_nonempty.image _)
lemma approxOptimalLoss_def (d : ℕ) (I : Finset (Fin n)) :
    approxOptimalLoss D d I = if d = 0 then leafOptimalLoss D I
      else (Finset.univ.image (approxFeatureLoss D d I)).min' (Finset.univ_nonempty.image _) := by
  rfl
@[simp] lemma approxOptimalLoss_zero (I : Finset (Fin n)) :
    approxOptimalLoss D 0 I = leafOptimalLoss D I := by rfl
lemma approxOptimalLoss_of_pos {d : ℕ} (I : Finset (Fin n)) (hd : 1 ≤ d) :
    approxOptimalLoss D d I =
      (Finset.univ.image (approxFeatureLoss D d I)).min' (Finset.univ_nonempty.image _) := by
  simp [approxOptimalLoss_def, Nat.ne_of_gt hd]

/-- Exact split loss $V_d(\mathcal{I}, a, k)$ never exceeds $\widehat{V}_d(\mathcal{I}, a, k)$. -/
theorem splitOptimalLoss_le_approxSplitLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    splitOptimalLoss D d I a k ≤ approxSplitLoss D d I a k := by
  rw [splitOptimalLoss_def, approxSplitLoss_def]
  exact Nat.add_le_add (optimalLoss_le_cartLoss D _ _) (optimalLoss_le_cartLoss D _ _)

/-- For $d \ge 1$, $V_d(\mathcal{I}) \le \widehat{V}_d(\mathcal{I}, a, k)$. -/
theorem optimalLoss_le_approxSplitLoss {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (k : ℕ)
    (hd : 1 ≤ d) : optimalLoss D d I ≤ approxSplitLoss D d I a k :=
  (optimalLoss_le_splitOptimalLoss D I a k hd).trans (splitOptimalLoss_le_approxSplitLoss D d I a k)

/-- For $d \ge 1$ and $k \in \mathcal{K}^a$, $\widehat{V}_d(\mathcal{I}) \le
\widehat{V}_d(\mathcal{I}, a, k)$. -/
theorem approxOptimalLoss_le_approxSplitLoss {d : ℕ} (I : Finset (Fin n)) (a : Fin p) {k : ℕ}
    (hd : 1 ≤ d) (hk : k ∈ candidateIndices D I a) :
    approxOptimalLoss D d I ≤ approxSplitLoss D d I a k := by
  rw [approxOptimalLoss_of_pos D I hd]
  exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))).trans
    (approxFeatureLoss_le_approxSplitLoss D d I a hk)

lemma exists_split_eq_approxOptimalLoss {d : ℕ} (I : Finset (Fin n)) (hd : 1 ≤ d) :
    ∃ a : Fin p, ∃ k ∈ candidateIndices D I a,
      approxSplitLoss D d I a k = approxOptimalLoss D d I := by
  rw [approxOptimalLoss_of_pos D I hd]
  let S := (Finset.univ : Finset (Fin p)).image (approxFeatureLoss D d I)
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.min'_mem S (Finset.univ_nonempty.image _))
  obtain ⟨k, hk, hka⟩ := exists_mem_candidateIndices_eq_approxFeatureLoss D d I a
  exact ⟨a, k, hk, hka.trans ha⟩

/-- The globally optimal depth-$d$ loss never exceeds $\widehat{V}_d(\mathcal{I})$. -/
theorem optimalLoss_le_approxOptimalLoss (d : ℕ) (I : Finset (Fin n)) :
    optimalLoss D d I ≤ approxOptimalLoss D d I := by
  cases d with
  | zero => simp
  | succ d =>
    obtain ⟨a, k, _, heq⟩ := exists_split_eq_approxOptimalLoss D I (Nat.succ_pos d)
    exact heq ▸ optimalLoss_le_approxSplitLoss D I a k (Nat.succ_pos d)

/-- The child-subtree approximate optimal loss never exceeds the greedy `CART` loss:
$\widehat{V}_d(\mathcal{I}) \le W_d(\mathcal{I})$ for every depth $d$ and sample set $I$. -/
theorem approxOptimalLoss_le_cartLoss (d : ℕ) (I : Finset (Fin n)) :
    approxOptimalLoss D d I ≤ cartLoss D I d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [cartLoss_succ D I d]
    exact approxOptimalLoss_le_approxSplitLoss D I (cartBestSplit D I).1 (Nat.succ_pos d)
      (cartBestSplit_snd_mem_candidateIndices D I)
/-- On a terminal sample subset ($|I| \le 1$ or $V_0(I) = 0$), $\widehat{V}_d(\mathcal{I}) = 0$. -/
theorem approxOptimalLoss_of_terminal {I : Finset (Fin n)} (d : ℕ)
    (h : I.card ≤ 1 ∨ leafOptimalLoss D I = 0) : approxOptimalLoss D d I = 0 :=
  Nat.eq_zero_of_le_zero ((approxOptimalLoss_le_cartLoss D d I).trans
    (cartLoss_of_terminal D d h).le)

/-- At depth $1$, $\widehat{V}_1(\mathcal{I}, a, k) = V_1(\mathcal{I}, a, k)$. -/
theorem approxSplitLoss_one_eq (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    approxSplitLoss D 1 I a k = splitOptimalLoss D 1 I a k := by
  rw [approxSplitLoss_succ, splitOptimalLoss_succ, cartLoss_zero, cartLoss_zero,
    optimalLoss_zero, optimalLoss_zero]
/-- At depth $2$, $\widehat{V}_2(\mathcal{I}, a, k) = V_2(\mathcal{I}, a, k)$ because depth-$1$
`CART` is globally optimal. -/
theorem approxSplitLoss_two_eq (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    approxSplitLoss D 2 I a k = splitOptimalLoss D 2 I a k := by
  rw [approxSplitLoss_succ, splitOptimalLoss_succ, cartLoss_one_eq_optimalLoss,
    cartLoss_one_eq_optimalLoss]
/-- At depth $1$, $\widehat{V}_1(\mathcal{I}) = V_1(\mathcal{I})$. -/
@[simp] theorem approxOptimalLoss_one_eq (I : Finset (Fin n)) :
    approxOptimalLoss D 1 I = optimalLoss D 1 I := by
  refine le_antisymm ?_ (optimalLoss_le_approxOptimalLoss D 1 I)
  obtain ⟨a, k, hk, heq⟩ := exists_root_split_eq_optimalLoss D I (le_refl 1)
  exact (approxOptimalLoss_le_approxSplitLoss D I a (le_refl 1) hk).trans
    ((approxSplitLoss_one_eq D I a k).trans heq).le
/-- At depth $2$, $\widehat{V}_2(\mathcal{I}) = V_2(\mathcal{I})$. -/
@[simp] theorem approxOptimalLoss_two_eq (I : Finset (Fin n)) :
    approxOptimalLoss D 2 I = optimalLoss D 2 I := by
  refine le_antisymm ?_ (optimalLoss_le_approxOptimalLoss D 2 I)
  obtain ⟨a, k, hk, heq⟩ := exists_root_split_eq_optimalLoss D I (d := 2) (by omega)
  exact (approxOptimalLoss_le_approxSplitLoss D I a (d := 2) (by omega) hk).trans
    ((approxSplitLoss_two_eq D I a k).trans heq).le

/-- For every depth $d \ge 2$, $\widehat{V}_d(\mathcal{I}, a, k) \le V_2(\mathcal{I}, a, k)$. -/
theorem approxSplitLoss_le_splitOptimalLoss_two {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (k : ℕ)
    (hd : 2 ≤ d) : approxSplitLoss D d I a k ≤ splitOptimalLoss D 2 I a k := by
  have h1 : 1 ≤ d - 1 := by omega
  rw [approxSplitLoss_def, splitOptimalLoss_succ,
    ← cartLoss_one_eq_optimalLoss D (leftChildSamples D I a k),
    ← cartLoss_one_eq_optimalLoss D (rightChildSamples D I a k)]
  exact Nat.add_le_add (cartLoss_anti_depth D _ h1) (cartLoss_anti_depth D _ h1)
end ChildSubtreeApproximation

/-! ### Approximate Branch-and-Reduce (`ABR`) and Two-Step Lookahead (`ABR²`) -/

section ParametricRootSearch

private def regionQueueUnion : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | K :: Ks => K ∪ regionQueueUnion Ks
@[simp] private lemma regionQueueUnion_nil : regionQueueUnion [] = ∅ := rfl
@[simp] private lemma regionQueueUnion_cons (K : Finset ℕ) (Ks : List (Finset ℕ)) :
    regionQueueUnion (K :: Ks) = K ∪ regionQueueUnion Ks := rfl
private lemma regionQueueUnion_append (Ks₁ Ks₂ : List (Finset ℕ)) :
    regionQueueUnion (Ks₁ ++ Ks₂) = regionQueueUnion Ks₁ ∪ regionQueueUnion Ks₂ := by
  induction Ks₁ with | nil => simp | cons K Ks₁ ih => simp [ih, Finset.union_assoc]
private lemma regionQueueUnion_ite_nonempty (K : Finset ℕ) :
    regionQueueUnion (if K.Nonempty then [K] else []) = K := by
  cases K.eq_empty_or_nonempty with | inl h => subst h; simp | inr h => simp [h]
private lemma card_sum_ite_nonempty (K : Finset ℕ) :
    ((if K.Nonempty then [K] else []).map Finset.card).sum = K.card := by
  cases K.eq_empty_or_nonempty with | inl h => subst h; simp | inr h => simp [h]
private lemma nextKs_card_sum_lt {K : Finset ℕ} (hne : K.Nonempty) (Δ : Finset ℕ)
    (Ks : List (Finset ℕ)) :
    ((((if (branchLeftRegion K Δ (selectMidpoint K hne)).Nonempty then
          [branchLeftRegion K Δ (selectMidpoint K hne)] else []) ++
        (if (branchRightRegion K Δ (selectMidpoint K hne)).Nonempty then
          [branchRightRegion K Δ (selectMidpoint K hne)] else []) ++ Ks).map
      Finset.card).sum) < ((K :: Ks).map Finset.card).sum := by
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, card_sum_ite_nonempty]
  have hlt := card_branchLeftRegion_add_card_branchRightRegion_lt Δ (selectMidpoint_mem K hne)
  omega

private lemma min'_insert_Nonempty_singleton {S : Finset ℕ} (hS : S.Nonempty) (u : ℕ) :
    (insert u S).min' (Finset.insert_nonempty _ _) = min u (S.min' hS) := by
  refine le_antisymm (le_min (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    (Finset.le_min' _ _ _ fun x hx ↦ Finset.min'_le _ _ (Finset.mem_insert_of_mem hx))) ?_
  refine Finset.le_min' _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hxS
  · exact Nat.min_le_left _ _
  · exact (Nat.min_le_right _ _).trans (Finset.min'_le S x hxS)
private lemma min'_insert_min (u v : ℕ) (S : Finset ℕ) :
    (insert (min u v) S).min' (Finset.insert_nonempty _ _) =
      (insert u (insert v S)).min' (Finset.insert_nonempty _ _) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [min'_insert_Nonempty_singleton (Finset.singleton_nonempty v) u]
  · simp [min'_insert_Nonempty_singleton hS,
      min'_insert_Nonempty_singleton (Finset.insert_nonempty v S), Nat.min_assoc]
private lemma min'_union_eq_insert_min' {S : Finset ℕ} (hS : S.Nonempty) (C : Finset ℕ) :
    (S ∪ C).min' (hS.mono Finset.subset_union_left) =
      (insert (S.min' hS) C).min' (Finset.insert_nonempty _ _) := by
  refine le_antisymm (Finset.le_min' _ _ _ fun x hx ↦ ?_) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
  · rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact Finset.min'_le _ _ (Finset.mem_union_left C (Finset.min'_mem S hS))
    · exact Finset.min'_le _ _ (Finset.mem_union_right S hxC)
  · rcases Finset.mem_union.mp hx with hxS | hxC
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (Finset.min'_le S x hxS)
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem hxC)

/-- Parametric midpoint branch-and-reduce root split search over feature $a$ using child-subproblem
evaluator `evalChild` and optional candidate reduction `useReduction`. -/
noncomputable def childSplitSearch {n p : ℕ} {Y : Type*}
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) : List (Finset ℕ) → ℕ × AxisAlignedTree (Fin p) ℝ Y
  | [] => (U, T)
  | K :: Ks =>
    if hne : K.Nonempty then
      let kBar := selectMidpoint K hne
      let cL := evalChild (leftChildSamples D I a kBar)
      let cR := evalChild (rightChildSamples D I a kBar)
      let val := cL.1 + cR.1; let U' := if val < U then val else U
      let T' := if val < U then
        AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar) cL.2 cR.2 else T
      let Δ := if useReduction then
        reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
      let KL := branchLeftRegion K Δ kBar; let KR := branchRightRegion K Δ kBar
      childSplitSearch D useReduction I a evalChild U' T'
        ((if KL.Nonempty then [KL] else []) ++ (if KR.Nonempty then [KR] else []) ++ Ks)
    else childSplitSearch D useReduction I a evalChild U T Ks
termination_by Ks => ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (nextKs_card_sum_lt hne _ Ks)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, List.map_cons, List.sum_cons,
      Finset.card_empty, zero_add, List.length_cons]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
lemma childSplitSearch_def {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (a : Fin p) (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) :
    childSplitSearch D useReduction I a evalChild U T [] = (U, T) := by rw [childSplitSearch]
@[simp] lemma childSplitSearch_nil {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (useReduction : Bool)
    (I : Finset (Fin n)) (a : Fin p) (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) :
    childSplitSearch D useReduction I a evalChild U T [] = (U, T) :=
  childSplitSearch_def D useReduction I a evalChild U T
private lemma childSplitSearch_cons_nonempty {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) {K : Finset ℕ} (hne : K.Nonempty)
    (Ks : List (Finset ℕ)) :
    childSplitSearch D useReduction I a evalChild U T (K :: Ks) =
      let kBar := selectMidpoint K hne
      let cL := evalChild (leftChildSamples D I a kBar)
      let cR := evalChild (rightChildSamples D I a kBar)
      let val := cL.1 + cR.1; let U' := if val < U then val else U
      let T' := if val < U then
        AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar) cL.2 cR.2 else T
      let Δ := if useReduction then
        reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
      let KL := branchLeftRegion K Δ kBar; let KR := branchRightRegion K Δ kBar
      childSplitSearch D useReduction I a evalChild U' T'
        ((if KL.Nonempty then [KL] else []) ++ (if KR.Nonempty then [KR] else []) ++ Ks) := by
  conv_lhs => rw [childSplitSearch]
  simp only [hne, ↓reduceDIte]
private lemma childSplitSearch_cons_empty {n p : ℕ} {Y : Type*} (D : Dataset n p Y)
    (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) {K : Finset ℕ} (hne : ¬ K.Nonempty)
    (Ks : List (Finset ℕ)) :
    childSplitSearch D useReduction I a evalChild U T (K :: Ks) =
      childSplitSearch D useReduction I a evalChild U T Ks := by
  conv_lhs => rw [childSplitSearch]
  simp only [hne, ↓reduceDIte]
private lemma queue_induct {p : ℕ} {Y : Type*}
    (P : ℕ → AxisAlignedTree (Fin p) ℝ Y → List (Finset ℕ) → Prop) (hnil : ∀ U T, P U T [])
    (hempty : ∀ U T K Ks, ¬ K.Nonempty → P U T Ks → P U T (K :: Ks))
    (hstep : ∀ U T K, K.Nonempty → ∀ Ks,
      (∀ U' T' Ks', (Ks'.map Finset.card).sum < ((K :: Ks).map Finset.card).sum → P U' T' Ks') →
      P U T (K :: Ks)) : ∀ U T Ks, P U T Ks := by
  have hmain : ∀ s Ks U T, (Ks.map Finset.card).sum = s → P U T Ks := fun s ↦
    Nat.strongRecOn s fun s ih Ks ↦ by
      induction Ks with
      | nil => intro U T _; exact hnil U T
      | cons K Ks ihKs =>
        intro U T hs; by_cases hne : K.Nonempty
        · exact hstep U T K hne Ks fun U' T' Ks' hlt ↦ ih _ (hs ▸ hlt) Ks' U' T' rfl
        · exact hempty U T K Ks hne (ihKs U T (by simpa [Finset.not_nonempty_iff_eq_empty.mp hne]
            using hs))
  exact fun U T Ks ↦ hmain _ Ks U T rfl
/-- `childSplitSearch` never increases the incumbent upper bound `U`. -/
lemma childSplitSearch_fst_le {n p : ℕ} {Y : Type*}
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    ∀ U T Ks, (childSplitSearch D useReduction I a evalChild U T Ks).1 ≤ U := by
  refine queue_induct (fun U T Ks ↦
    (childSplitSearch D useReduction I a evalChild U T Ks).1 ≤ U) ?_ ?_ ?_
  · intro U T; rw [childSplitSearch_nil]
  · intro U T K Ks hne ih; rw [childSplitSearch_cons_empty D useReduction I a evalChild U T hne Ks]
    exact ih
  · intro U T K hne Ks ih
    rw [childSplitSearch_cons_nonempty D useReduction I a evalChild U T hne Ks]; dsimp only
    set kBar := selectMidpoint K hne
    set val := (evalChild (leftChildSamples D I a kBar)).1 +
      (evalChild (rightChildSamples D I a kBar)).1
    set U' := if val < U then val else U
    set Δ := if useReduction then
      reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
    have hle : U' ≤ U := by dsimp only [U']; split_ifs with hlt <;> omega
    exact (ih U' _ _ (nextKs_card_sum_lt hne Δ Ks)).trans hle
private lemma childSplitSearch_invariants {n p : ℕ} {Y : Type*} [DecidableEq Y]
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p) (d : ℕ)
    (hd : 1 ≤ d) (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hdepth : ∀ J, (evalChild J).2.depth = d - 1)
    (hloss : ∀ J, (evalChild J).1 = empiricalLoss D J (evalChild J).2) :
    ∀ U T Ks, T.depth = d → U = empiricalLoss D I T →
      (childSplitSearch D useReduction I a evalChild U T Ks).2.depth = d ∧
      (childSplitSearch D useReduction I a evalChild U T Ks).1 =
        empiricalLoss D I (childSplitSearch D useReduction I a evalChild U T Ks).2 ∧
      (childSplitSearch D useReduction I a evalChild U T Ks).1 ≤ U := by
  refine queue_induct (fun U T Ks ↦ T.depth = d → U = empiricalLoss D I T →
    (childSplitSearch D useReduction I a evalChild U T Ks).2.depth = d ∧
    (childSplitSearch D useReduction I a evalChild U T Ks).1 =
      empiricalLoss D I (childSplitSearch D useReduction I a evalChild U T Ks).2 ∧
    (childSplitSearch D useReduction I a evalChild U T Ks).1 ≤ U) ?_ ?_ ?_
  · intro U T hT hU; rw [childSplitSearch_nil]; exact ⟨hT, hU, le_rfl⟩
  · intro U T K Ks hne ih hT hU
    rw [childSplitSearch_cons_empty D _ I a _ U T hne Ks]; exact ih hT hU
  · intro U T K hne Ks ih hT hU
    rw [childSplitSearch_cons_nonempty D useReduction I a evalChild U T hne Ks]; dsimp only
    set kBar := selectMidpoint K hne
    set cL := evalChild (leftChildSamples D I a kBar)
    set cR := evalChild (rightChildSamples D I a kBar)
    set val := cL.1 + cR.1; set U' := if val < U then val else U
    set T' := if val < U then
      AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar) cL.2 cR.2 else T
    set Δ := if useReduction then
      reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
    have hT' : T'.depth = d := by
      dsimp only [T']; split_ifs
      · rw [AxisAlignedTree.joinSubtrees_depth, hdepth]; omega
      · exact hT
    have hU' : U' = empiricalLoss D I T' := by
      dsimp only [U', T']; split_ifs
      · rw [empiricalLoss_joinSubtrees_candidateThreshold D I a kBar
          ((hdepth _).trans (hdepth _).symm), ← hloss, ← hloss]
      · exact hU
    have hle : U' ≤ U := by dsimp only [U']; split_ifs with hlt <;> omega
    obtain ⟨hd', hl', hub'⟩ := ih U' T' _ (nextKs_card_sum_lt hne Δ Ks) hT' hU'
    exact ⟨hd', hl', hub'.trans hle⟩
private lemma le_childSplitSearch_fst {n p : ℕ} {Y : Type*}
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y) (lb : ℕ) :
    ∀ U T Ks, lb ≤ U → (∀ k ∈ regionQueueUnion Ks,
        lb ≤ (evalChild (leftChildSamples D I a k)).1 +
          (evalChild (rightChildSamples D I a k)).1) →
      lb ≤ (childSplitSearch D useReduction I a evalChild U T Ks).1 := by
  refine queue_induct (fun U T Ks ↦ lb ≤ U → (∀ k ∈ regionQueueUnion Ks,
      lb ≤ (evalChild (leftChildSamples D I a k)).1 +
        (evalChild (rightChildSamples D I a k)).1) →
    lb ≤ (childSplitSearch D useReduction I a evalChild U T Ks).1) ?_ ?_ ?_
  · intro U T hlb _; rw [childSplitSearch_nil]; exact hlb
  · intro U T K Ks hne ih hlb hK; rw [childSplitSearch_cons_empty D _ I a _ U T hne Ks]
    exact ih hlb fun k hk ↦ hK k (Finset.mem_union_right K hk)
  · intro U T K hne Ks ih hlb hK
    rw [childSplitSearch_cons_nonempty D useReduction I a evalChild U T hne Ks]; dsimp only
    set kBar := selectMidpoint K hne
    have hval := hK kBar (Finset.mem_union_left _ (selectMidpoint_mem K hne))
    set val := (evalChild (leftChildSamples D I a kBar)).1 +
      (evalChild (rightChildSamples D I a kBar)).1
    set U' := if val < U then val else U
    set Δ := if useReduction then
      reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
    have hlbU' : lb ≤ U' := by dsimp only [U']; split_ifs <;> assumption
    refine ih U' _ _ (nextKs_card_sum_lt hne Δ Ks) hlbU' fun k hk ↦ ?_
    rw [regionQueueUnion_append, regionQueueUnion_append, regionQueueUnion_ite_nonempty,
      regionQueueUnion_ite_nonempty] at hk
    rcases Finset.mem_union.mp hk with hkLR | hkKs
    · rcases Finset.mem_union.mp hkLR with hkL | hkR
      · exact hK k (Finset.mem_union_left _ (branchLeftRegion_subset K Δ kBar hkL))
      · exact hK k (Finset.mem_union_left _ (branchRightRegion_subset K Δ kBar hkR))
    · exact hK k (Finset.mem_union_right K hkKs)
private lemma childSplitSearch_exact_fst {n p : ℕ} {Y : Type*}
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hlip : useReduction = true → ∀ k₁ k₂ : ℕ, |(((evalChild (leftChildSamples D I a k₁)).1 +
        (evalChild (rightChildSamples D I a k₁)).1 : ℕ) : ℤ) -
      (((evalChild (leftChildSamples D I a k₂)).1 +
        (evalChild (rightChildSamples D I a k₂)).1 : ℕ) : ℤ)| ≤
        |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)|) :
    let f := fun k ↦ (evalChild (leftChildSamples D I a k)).1 +
      (evalChild (rightChildSamples D I a k)).1
    ∀ U T Ks, (childSplitSearch D useReduction I a evalChild U T Ks).1 =
      (insert U ((regionQueueUnion Ks).image f)).min' (Finset.insert_nonempty _ _) := by
  intro f
  refine queue_induct (fun U T Ks ↦ (childSplitSearch D useReduction I a evalChild U T Ks).1 =
    (insert U ((regionQueueUnion Ks).image f)).min' (Finset.insert_nonempty _ _)) ?_ ?_ ?_
  · intro U T; rw [childSplitSearch_nil]; simp
  · intro U T K Ks hne ih
    rw [childSplitSearch_cons_empty D useReduction I a evalChild U T hne Ks, ih,
      Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  · intro U T K hne Ks ih
    rw [childSplitSearch_cons_nonempty D useReduction I a evalChild U T hne Ks]; dsimp only
    let kBar := selectMidpoint K hne; have hkBar : kBar ∈ K := selectMidpoint_mem K hne
    let U' := if f kBar < U then f kBar else U
    let T' := if f kBar < U then AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar)
      (evalChild (leftChildSamples D I a kBar)).2
      (evalChild (rightChildSamples D I a kBar)).2 else T
    let Δ := if useReduction then
      reductionSet (leftSampleCount D I a) K kBar (f kBar - U') else {kBar}
    have hU'_eq : U' = min U (f kBar) := by dsimp only [U']; split_ifs with hlt <;> omega
    have hU'_le : U' ≤ f kBar := by rw [hU'_eq]; exact Nat.min_le_right _ _
    rw [ih U' T' _ (nextKs_card_sum_lt hne Δ Ks)]
    have hunion : regionQueueUnion ((if (branchLeftRegion K Δ kBar).Nonempty then
          [branchLeftRegion K Δ kBar] else []) ++
        (if (branchRightRegion K Δ kBar).Nonempty then
          [branchRightRegion K Δ kBar] else []) ++ Ks) =
        (branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar) ∪ regionQueueUnion Ks := by
      rw [regionQueueUnion_append, regionQueueUnion_append, regionQueueUnion_ite_nonempty,
        regionQueueUnion_ite_nonempty]
    have hpr : (insert U' ((branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar).image
        f)).min' (Finset.insert_nonempty _ _) =
        (insert U (K.image f)).min' (Finset.insert_nonempty _ _) := by
      dsimp only [Δ]; by_cases hred : useReduction = true
      · simp only [hred, ↓reduceIte]
        have h1 := min'_insert_image_branch_union_of_lipschitz (ζ := leftSampleCount D I a)
          (f := f) hkBar (fun k _ ↦ hlip hred kBar k) hU'_le
        rw [reductionRadius_apply] at h1; rw [h1, hU'_eq, min'_insert_min]
        congr 1; congr 1; exact Finset.insert_eq_of_mem (Finset.mem_image_of_mem f hkBar)
      · have hf : useReduction = false := Bool.eq_false_iff.mpr hred
        simp only [hf, Bool.false_eq_true, ↓reduceIte,
          branchLeftRegion_union_branchRightRegion (Finset.mem_singleton_self kBar),
          Finset.sdiff_singleton_eq_erase, hU'_eq, min'_insert_min]
        congr 1; congr 1; rw [← Finset.image_insert, Finset.insert_erase hkBar]
    let A := (branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar).image f
    let B := K.image f; let C := (regionQueueUnion Ks).image f
    have hRHS : insert U ((regionQueueUnion (K :: Ks)).image f) = insert U B ∪ C := by
      rw [regionQueueUnion_cons, Finset.image_union, Finset.insert_union]
    rw [hunion]
    calc (insert U' (((branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar) ∪
          regionQueueUnion Ks).image f)).min' (Finset.insert_nonempty _ _)
        = (insert U' A ∪ C).min' ((Finset.insert_nonempty U' A).mono Finset.subset_union_left) :=
          by congr 1; rw [Finset.image_union, Finset.insert_union]
      _ = (insert ((insert U' A).min' (Finset.insert_nonempty _ _)) C).min'
            (Finset.insert_nonempty _ _) :=
          min'_union_eq_insert_min' (Finset.insert_nonempty U' A) C
      _ = (insert ((insert U B).min' (Finset.insert_nonempty _ _)) C).min'
            (Finset.insert_nonempty _ _) := by congr 1; rw [hpr]
      _ = (insert U B ∪ C).min' ((Finset.insert_nonempty U B).mono Finset.subset_union_left) :=
          (min'_union_eq_insert_min' (Finset.insert_nonempty U B) C).symm
      _ = (insert U ((regionQueueUnion (K :: Ks)).image f)).min'
            (Finset.insert_nonempty _ _) := by congr 1; exact hRHS.symm
/-- Depth, empirical-loss, and non-increasing-incumbent invariants across feature folds of
`childSplitSearch`. -/
lemma foldl_childSplitSearch_invariants {n p : ℕ} {Y : Type*} [DecidableEq Y]
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) (hd : 1 ≤ d)
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hdepth : ∀ J, (evalChild J).2.depth = d - 1)
    (hloss : ∀ J, (evalChild J).1 = empiricalLoss D J (evalChild J).2)
    (as : List (Fin p)) (U₀ : ℕ) (T₀ : AxisAlignedTree (Fin p) ℝ Y)
    (hinitD : T₀.depth = d) (hinitL : U₀ = empiricalLoss D I T₀) :
    let res := as.foldl
      (fun st a ↦ childSplitSearch D useReduction I a evalChild st.1 st.2 [candidateIndices D I a])
      (U₀, T₀)
    res.2.depth = d ∧ res.1 = empiricalLoss D I res.2 ∧ res.1 ≤ U₀ := by
  induction as generalizing U₀ T₀ with
  | nil => exact ⟨hinitD, hinitL, le_rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    set next := childSplitSearch D useReduction I a evalChild U₀ T₀ [candidateIndices D I a]
    obtain ⟨hd₁, hl₁, hle₁⟩ := childSplitSearch_invariants D useReduction I a d hd evalChild
      hdepth hloss U₀ T₀ [candidateIndices D I a] hinitD hinitL
    rw [show next = (next.1, next.2) from Prod.mk.eta.symm]
    obtain ⟨hd₂, hl₂, hle₂⟩ := ih next.1 next.2 hd₁ hl₁
    exact ⟨hd₂, hl₂, hle₂.trans hle₁⟩
/-- Exact minimum objective characterization across feature folds of `childSplitSearch` under
unreduced search or Lipschitz child-split losses. -/
lemma foldl_childSplitSearch_exact_fst {n p : ℕ} {Y : Type*}
    (D : Dataset n p Y) (useReduction : Bool) (I : Finset (Fin n))
    (evalChild : Finset (Fin n) → ℕ × AxisAlignedTree (Fin p) ℝ Y)
    (hlip : useReduction = true → ∀ (a : Fin p) (k₁ k₂ : ℕ),
      |(((evalChild (leftChildSamples D I a k₁)).1 +
          (evalChild (rightChildSamples D I a k₁)).1 : ℕ) : ℤ) -
        (((evalChild (leftChildSamples D I a k₂)).1 +
          (evalChild (rightChildSamples D I a k₂)).1 : ℕ) : ℤ)| ≤
        |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)|)
    (as : List (Fin p)) (init : ℕ × AxisAlignedTree (Fin p) ℝ Y) :
    let featMin := fun a : Fin p ↦ ((candidateIndices D I a).image
      (fun k ↦ (evalChild (leftChildSamples D I a k)).1 +
        (evalChild (rightChildSamples D I a k)).1)).min' ((candidateIndices_nonempty D I a).image _)
    (as.foldl
      (fun st a ↦ childSplitSearch D useReduction I a evalChild st.1 st.2 [candidateIndices D I a])
      init).1 = (insert init.1 (as.toFinset.image featMin)).min' (Finset.insert_nonempty _ _) := by
  intro featMin; induction as generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hstep := childSplitSearch_exact_fst D useReduction I a evalChild
      (fun hr ↦ hlip hr a) init.1 init.2 [candidateIndices D I a]
    simp only [show regionQueueUnion [candidateIndices D I a] = candidateIndices D I a by simp]
      at hstep
    rw [ih, hstep, min'_insert_Nonempty_singleton ((candidateIndices_nonempty D I a).image _),
      min'_insert_min]
    congr 1; rw [List.toFinset_cons, Finset.image_insert]
/-- Collapses `insert U₀ ((List.finRange p).toFinset.image feat).min'` to `opt` when
`opt ≤ U₀`. -/
lemma min'_insert_toFinset_finRange_eq {p : ℕ} [NeZero p] (U₀ opt : ℕ) (feat : Fin p → ℕ)
    (hU₀ : opt ≤ U₀)
    (hopt : opt = (Finset.univ.image feat).min' (Finset.univ_nonempty.image feat)) :
    (insert U₀ ((List.finRange p).toFinset.image feat)).min' (Finset.insert_nonempty _ _) =
      opt := by
  have hfin : (List.finRange p).toFinset = Finset.univ := by ext a; simp
  rw [hfin, min'_insert_Nonempty_singleton (Finset.univ_nonempty.image feat), ← hopt]
  exact Nat.min_eq_right hU₀
end ParametricRootSearch

section ApproximateBranchAndReduce
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Root-level midpoint branch-and-reduce subroutine `ApproxSplitSearch` for feature $a$ at depth
$d$, evaluating child subtrees via greedy `CART` at depth $d - 1$ and applying candidate reduction
when `useReduction = true`. -/
noncomputable def approxSplitSearch (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (d U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  childSplitSearch D useReduction I a (fun J ↦ (cartLoss D J (d - 1), cartTree D J (d - 1))) U T Ks
lemma approxSplitSearch_def (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p) (d U : ℕ)
    (T : AxisAlignedTree (Fin p) ℝ Y) (Ks : List (Finset ℕ)) :
    approxSplitSearch D useReduction I a d U T Ks = childSplitSearch D useReduction I a
      (fun J ↦ (cartLoss D J (d - 1), cartTree D J (d - 1))) U T Ks := by rfl
@[simp] lemma approxSplitSearch_nil (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (d U : ℕ) (T : AxisAlignedTree (Fin p) ℝ Y) :
    approxSplitSearch D useReduction I a d U T [] = (U, T) :=
  childSplitSearch_nil D useReduction I a _ U T

/-- Number of midpoint candidate splits evaluated during `approxSplitSearch`. -/
noncomputable def approxSplitSearchEvals (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (d U : ℕ) : List (Finset ℕ) → ℕ
  | [] => 0
  | K :: Ks =>
    if hne : K.Nonempty then
      let kBar := selectMidpoint K hne; let val := approxSplitLoss D d I a kBar
      let U' := if val < U then val else U
      let Δ := if useReduction then
        reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
      let KL := branchLeftRegion K Δ kBar; let KR := branchRightRegion K Δ kBar
      1 + approxSplitSearchEvals useReduction I a d U'
        ((if KL.Nonempty then [KL] else []) ++ (if KR.Nonempty then [KR] else []) ++ Ks)
    else approxSplitSearchEvals useReduction I a d U Ks
termination_by Ks => ((Ks.map Finset.card).sum, Ks.length)
decreasing_by
  · exact Prod.Lex.left _ _ (nextKs_card_sum_lt hne _ Ks)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, List.map_cons, List.sum_cons,
      Finset.card_empty, zero_add, List.length_cons]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
lemma approxSplitSearchEvals_def (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (d U : ℕ) : approxSplitSearchEvals D useReduction I a d U [] = 0 := by
  rw [approxSplitSearchEvals.eq_def]
private lemma approxSplitSearchEvals_le_sum (useReduction : Bool) (I : Finset (Fin n)) (a : Fin p)
    (d : ℕ) : ∀ U Ks, approxSplitSearchEvals D useReduction I a d U Ks ≤
      (Ks.map Finset.card).sum := fun U₀ Ks₀ ↦
  queue_induct (fun U (_ : AxisAlignedTree (Fin p) ℝ Y) Ks ↦
    approxSplitSearchEvals D useReduction I a d U Ks ≤ (Ks.map Finset.card).sum)
    (fun _ _ ↦ by rw [approxSplitSearchEvals.eq_def]; simp)
    (fun _ _ K _ hne ih ↦ by
      conv_lhs => rw [approxSplitSearchEvals.eq_def]
      simp only [hne, ↓reduceDIte]; simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using ih)
    (fun U T K hne Ks ih ↦ by
      conv_lhs => rw [approxSplitSearchEvals.eq_def]; simp only [hne, ↓reduceDIte]
      have hlt := nextKs_card_sum_lt hne (if useReduction then
        reductionSet (leftSampleCount D I a) K (selectMidpoint K hne)
          (approxSplitLoss D d I a (selectMidpoint K hne) -
            if approxSplitLoss D d I a (selectMidpoint K hne) < U then
              approxSplitLoss D d I a (selectMidpoint K hne) else U)
        else {selectMidpoint K hne}) Ks
      have hih := ih (if approxSplitLoss D d I a (selectMidpoint K hne) < U then
        approxSplitLoss D d I a (selectMidpoint K hne) else U) T _ hlt
      rw [Nat.add_comm 1]; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hih hlt))
    U₀ (cartTree D I d) Ks₀

/-- Approximate branch-and-reduce root tree search `ApproxTreeSearch` (`ABR`), initialized from
`CART` and folding `approxSplitSearch` across all features when $d \ge 1$. -/
noncomputable def approxTreeSearch (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  if d = 0 then (cartLoss D I 0, cartTree D I 0)
  else (List.finRange p).foldl
    (fun state a ↦ approxSplitSearch D useReduction I a d state.1 state.2 [candidateIndices D I a])
    (cartLoss D I d, cartTree D I d)
lemma approxTreeSearch_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    approxTreeSearch D useReduction I d = if d = 0 then (cartLoss D I 0, cartTree D I 0)
      else (List.finRange p).foldl (fun state a ↦
        approxSplitSearch D useReduction I a d state.1 state.2 [candidateIndices D I a])
        (cartLoss D I d, cartTree D I d) := by rfl

/-- Empirical misclassification loss $U_{\mathrm{ABR}}(\mathcal{I}, d)$ returned by
`approxTreeSearch`. -/
noncomputable def abrLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  (approxTreeSearch D useReduction I d).1
lemma abrLoss_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrLoss D useReduction I d = (approxTreeSearch D useReduction I d).1 := by rfl
/-- Decision tree returned by `approxTreeSearch`. -/
noncomputable def abrTree (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    AxisAlignedTree (Fin p) ℝ Y := (approxTreeSearch D useReduction I d).2
lemma abrTree_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrTree D useReduction I d = (approxTreeSearch D useReduction I d).2 := by rfl
@[simp] lemma abrLoss_zero (useReduction : Bool) (I : Finset (Fin n)) :
    abrLoss D useReduction I 0 = leafOptimalLoss D I := by
  rw [abrLoss_def, approxTreeSearch_def]; simp

/-- Total number of root candidate split evaluations performed by `approxTreeSearch`. -/
noncomputable def abrCandidateEvals (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  if d = 0 then 0
  else ((List.finRange p).foldl (fun (acc : ℕ × ℕ × AxisAlignedTree (Fin p) ℝ Y) a ↦
    (acc.1 + approxSplitSearchEvals D useReduction I a d acc.2.1 [candidateIndices D I a],
      approxSplitSearch D useReduction I a d acc.2.1 acc.2.2 [candidateIndices D I a]))
    (0, cartLoss D I d, cartTree D I d)).1
lemma abrCandidateEvals_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrCandidateEvals D useReduction I d = if d = 0 then 0
      else ((List.finRange p).foldl (fun (acc : ℕ × ℕ × AxisAlignedTree (Fin p) ℝ Y) a ↦
        (acc.1 + approxSplitSearchEvals D useReduction I a d acc.2.1 [candidateIndices D I a],
          approxSplitSearch D useReduction I a d acc.2.1 acc.2.2 [candidateIndices D I a]))
        (0, cartLoss D I d, cartTree D I d)).1 := by rfl
/-- `approxTreeSearch` evaluates at most $\sum_{a \in [p]} |\mathcal{K}^a|$ root splits. -/
theorem abrCandidateEvals_le_sum_card (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrCandidateEvals D useReduction I d ≤ ∑ a : Fin p, (candidateIndices D I a).card := by
  rw [abrCandidateEvals_def]; by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hfold : ∀ (as : List (Fin p)) (acc : ℕ × ℕ × AxisAlignedTree (Fin p) ℝ Y),
        (as.foldl (fun (st : ℕ × ℕ × AxisAlignedTree (Fin p) ℝ Y) a ↦
          (st.1 + approxSplitSearchEvals D useReduction I a d st.2.1 [candidateIndices D I a],
            approxSplitSearch D useReduction I a d st.2.1 st.2.2 [candidateIndices D I a])) acc).1 ≤
          acc.1 + (as.map fun a ↦ (candidateIndices D I a).card).sum := by
      intro as; induction as with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hc := approxSplitSearchEvals_le_sum D useReduction I a d acc.2.1
          [candidateIndices D I a]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hc
        exact (ih _).trans (by omega)
    exact (hfold (List.finRange p) _).trans (by rw [zero_add, ← Fin.sum_univ_def])

private lemma approxTreeSearch_succ_inv (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (approxTreeSearch D useReduction I (d + 1)).2.depth = d + 1 ∧
      (approxTreeSearch D useReduction I (d + 1)).1 =
        empiricalLoss D I (approxTreeSearch D useReduction I (d + 1)).2 ∧
      (approxTreeSearch D useReduction I (d + 1)).1 ≤ cartLoss D I (d + 1) := by
  rw [approxTreeSearch_def]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  exact foldl_childSplitSearch_invariants D useReduction I (d + 1) (Nat.succ_pos d)
    (fun J ↦ (cartLoss D J d, cartTree D J d)) (fun J ↦ cartTree_depth D J d)
    (fun J ↦ cartLoss_def D J d) (List.finRange p) (cartLoss D I (d + 1)) (cartTree D I (d + 1))
    (cartTree_depth D I (d + 1)) (cartLoss_def D I (d + 1))

/-- `abrTree D useReduction I d` has exact depth $d$. -/
@[simp] theorem abrTree_depth (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (abrTree D useReduction I d).depth = d := by
  cases d with
  | zero => rw [abrTree_def, approxTreeSearch_def]; simp
  | succ d => exact (approxTreeSearch_succ_inv D useReduction I d).1
/-- `abrLoss D useReduction I d` equals the empirical loss of `abrTree D useReduction I d`. -/
theorem abrLoss_eq_empiricalLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrLoss D useReduction I d = empiricalLoss D I (abrTree D useReduction I d) := by
  cases d with
  | zero => rw [abrLoss_def, abrTree_def, approxTreeSearch_def]; simp [cartLoss_def]
  | succ d => exact (approxTreeSearch_succ_inv D useReduction I d).2.1

/-- Sandwich bounds for `ABR`: whether candidate reduction is enabled or disabled,
$\widehat{V}_d(\mathcal{I}) \le U_{\mathrm{ABR}}(\mathcal{I}, d) \le W_d(\mathcal{I})$. -/
theorem approxOptimalLoss_le_abrLoss_and_le_cartLoss (useReduction : Bool) (I : Finset (Fin n))
    (d : ℕ) : approxOptimalLoss D d I ≤ abrLoss D useReduction I d ∧
      abrLoss D useReduction I d ≤ cartLoss D I d := by
  cases d with
  | zero => simp
  | succ d =>
    refine ⟨?_, (approxTreeSearch_succ_inv D useReduction I d).2.2⟩
    rw [abrLoss_def, approxTreeSearch_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hlb_fold : ∀ (as : List (Fin p)) (st : ℕ × AxisAlignedTree (Fin p) ℝ Y),
        approxOptimalLoss D (d + 1) I ≤ st.1 → approxOptimalLoss D (d + 1) I ≤ (as.foldl
          (fun s a ↦ approxSplitSearch D useReduction I a (d + 1) s.1 s.2 [candidateIndices D I a])
          st).1 := by
      intro as; induction as with
      | nil => intro _ hst; exact hst
      | cons a as ih =>
        intro st hst; simp only [List.foldl_cons]
        refine ih _ (le_childSplitSearch_fst D useReduction I a _ _ st.1 st.2
          [candidateIndices D I a] hst fun k hk ↦ ?_)
        simp only [regionQueueUnion_cons, regionQueueUnion_nil, Finset.union_empty] at hk
        exact approxOptimalLoss_le_approxSplitLoss D I a (Nat.succ_pos d) hk
    exact hlb_fold (List.finRange p) _ (approxOptimalLoss_le_cartLoss D (d + 1) I)
lemma abrLoss_le_cartLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    abrLoss D useReduction I d ≤ cartLoss D I d :=
  (approxOptimalLoss_le_abrLoss_and_le_cartLoss D useReduction I d).2
lemma optimalLoss_le_abrLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    optimalLoss D d I ≤ abrLoss D useReduction I d :=
  (optimalLoss_le_approxOptimalLoss D d I).trans
    (approxOptimalLoss_le_abrLoss_and_le_cartLoss D useReduction I d).1

/-- When candidate reduction is disabled (`useReduction = false`), `ABR` evaluates every candidate
root split and attains the exact child-subtree approximation value $\widehat{V}_d(\mathcal{I})$. -/
theorem abrLoss_false_eq_approxOptimalLoss (I : Finset (Fin n)) (d : ℕ) :
    abrLoss D false I d = approxOptimalLoss D d I := by
  cases d with
  | zero => simp
  | succ d =>
    rw [abrLoss_def, approxTreeSearch_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hfold := foldl_childSplitSearch_exact_fst D false I
      (fun J ↦ (cartLoss D J d, cartTree D J d)) (fun h ↦ Bool.noConfusion h) (List.finRange p)
      (cartLoss D I (d + 1), cartTree D I (d + 1))
    change ((List.finRange p).foldl (fun st a ↦
      childSplitSearch D false I a (fun J ↦ (cartLoss D J d, cartTree D J d)) st.1 st.2
        [candidateIndices D I a]) (cartLoss D I (d + 1), cartTree D I (d + 1))).1 =
      approxOptimalLoss D (d + 1) I
    rw [hfold]
    exact min'_insert_toFinset_finRange_eq _ _ (approxFeatureLoss D (d + 1) I)
      (approxOptimalLoss_le_cartLoss D (d + 1) I) (approxOptimalLoss_of_pos D I (Nat.succ_pos d))

/-- At depth $1$, `ABR` achieves the globally optimal loss $V_1(\mathcal{I})$ with or without
candidate reduction. -/
theorem abrLoss_one_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    abrLoss D useReduction I 1 = optimalLoss D 1 I :=
  le_antisymm ((abrLoss_le_cartLoss D useReduction I 1).trans (cartLoss_one_eq_optimalLoss D I).le)
    (optimalLoss_le_abrLoss D useReduction I 1)

/-- At depth $2$, `ABR` converges to a globally optimal depth-$2$ tree
($U_{\mathrm{ABR}}(\mathcal{I}, 2) = V_2(\mathcal{I})$) with or without candidate reduction. -/
theorem abrLoss_two_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    abrLoss D useReduction I 2 = optimalLoss D 2 I := by
  rw [abrLoss_def, approxTreeSearch_def]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
  have hlip : ∀ (a : Fin p) (k₁ k₂ : ℕ), |(((cartLoss D (leftChildSamples D I a k₁) 1 +
      cartLoss D (rightChildSamples D I a k₁) 1 : ℕ) : ℤ) -
    (((cartLoss D (leftChildSamples D I a k₂) 1 +
      cartLoss D (rightChildSamples D I a k₂) 1 : ℕ) : ℤ)))| ≤
      |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)| := fun a k₁ k₂ ↦ by
    change |(approxSplitLoss D 2 I a k₁ : ℤ) - (approxSplitLoss D 2 I a k₂ : ℤ)| ≤ _
    rw [approxSplitLoss_two_eq, approxSplitLoss_two_eq]
    exact abs_splitOptimalLoss_sub_le D I a k₁ k₂ (by omega)
  have hfold := foldl_childSplitSearch_exact_fst D useReduction I
    (fun J ↦ (cartLoss D J 1, cartTree D J 1)) (fun _ ↦ hlip) (List.finRange p)
    (cartLoss D I 2, cartTree D I 2)
  change ((List.finRange p).foldl (fun st a ↦
    childSplitSearch D useReduction I a (fun J ↦ (cartLoss D J 1, cartTree D J 1)) st.1 st.2
      [candidateIndices D I a]) (cartLoss D I 2, cartTree D I 2)).1 = optimalLoss D 2 I
  rw [hfold]
  have hfeat : (fun a : Fin p ↦ ((candidateIndices D I a).image
      (fun k ↦ cartLoss D (leftChildSamples D I a k) 1 +
        cartLoss D (rightChildSamples D I a k) 1)).min'
        ((candidateIndices_nonempty D I a).image _)) = featureOptimalLoss D 2 I := by
    ext a; rw [featureOptimalLoss_def]; congr 1; ext v
    simp [cartLoss_one_eq_optimalLoss, splitOptimalLoss_succ]
  simp_rw [hfeat]
  exact min'_insert_toFinset_finRange_eq _ _ _ (optimalLoss_le_cartLoss D I 2)
    (optimalLoss_eq_min_featureOptimalLoss D I (by omega))
/-- The depth-$2$ tree `abrTree D useReduction I 2` attains empirical loss $V_2(\mathcal{I})$. -/
theorem empiricalLoss_abrTree_two_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    empiricalLoss D I (abrTree D useReduction I 2) = optimalLoss D 2 I := by
  rw [← abrLoss_eq_empiricalLoss, abrLoss_two_eq_optimalLoss]

private lemma approxSplitSearch_zero_of_splitOptimalLoss_two_eq_zero (useReduction : Bool)
    (I : Finset (Fin n)) (a : Fin p) {d kStar : ℕ} (hd : 2 ≤ d)
    (hzero : splitOptimalLoss D 2 I a kStar = 0) :
    ∀ U T Ks, (U = 0 ∨ kStar ∈ regionQueueUnion Ks) →
      (approxSplitSearch D useReduction I a d U T Ks).1 = 0 := by
  simp_rw [approxSplitSearch_def]
  refine queue_induct (fun U T Ks ↦ (U = 0 ∨ kStar ∈ regionQueueUnion Ks) →
    (childSplitSearch D useReduction I a (fun J ↦ (cartLoss D J (d - 1), cartTree D J (d - 1)))
      U T Ks).1 = 0) ?_ ?_ ?_
  · intro U T h; rw [childSplitSearch_nil]
    exact h.elim id fun hmem ↦ (Finset.notMem_empty kStar hmem).elim
  · intro U T K Ks hne ih h; rw [childSplitSearch_cons_empty D useReduction I a _ U T hne Ks]
    exact ih (h.imp_right fun hmem ↦ by simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hmem)
  · intro U T K hne Ks ih h; rcases eq_or_ne U 0 with rfl | hU_ne
    · exact Nat.eq_zero_of_le_zero (childSplitSearch_fst_le D useReduction I a _ 0 T (K :: Ks))
    · have hk_mem : kStar ∈ regionQueueUnion (K :: Ks) := h.resolve_left hU_ne
      rw [childSplitSearch_cons_nonempty D useReduction I a _ U T hne Ks]; dsimp only
      set kBar := selectMidpoint K hne
      set val := cartLoss D (leftChildSamples D I a kBar) (d - 1) +
        cartLoss D (rightChildSamples D I a kBar) (d - 1)
      set U' := if val < U then val else U
      set T' := if val < U then AxisAlignedTree.joinSubtrees a (candidateThreshold D I a kBar)
        (cartTree D (leftChildSamples D I a kBar) (d - 1))
        (cartTree D (rightChildSamples D I a kBar) (d - 1)) else T
      set Δ := if useReduction then
        reductionSet (leftSampleCount D I a) K kBar (val - U') else {kBar}
      rcases eq_or_ne U' 0 with hU'0 | hU'_ne
      · exact ih U' T' _ (nextKs_card_sum_lt hne Δ Ks) (Or.inl hU'0)
      · refine ih U' T' _ (nextKs_card_sum_lt hne Δ Ks) (Or.inr ?_)
        rw [regionQueueUnion_append, regionQueueUnion_append, regionQueueUnion_ite_nonempty,
          regionQueueUnion_ite_nonempty]
        rcases Finset.mem_union.mp hk_mem with hkK | hkKs
        · refine Finset.mem_union_left _ ?_
          have hU'_pos : 0 < U' := Nat.pos_of_ne_zero hU'_ne
          have hval_pos : 0 < val := by
            by_contra hval0; exact hU'_ne (by dsimp only [U']; split_ifs <;> omega)
          have hstar_val : approxSplitLoss D d I a kStar = 0 := Nat.eq_zero_of_le_zero
            ((approxSplitLoss_le_splitOptimalLoss_two D I a kStar hd).trans hzero.le)
          have hne_bar : kStar ≠ kBar := fun heq ↦ by
            have : val = 0 := by change approxSplitLoss D d I a kBar = 0; rw [← heq, hstar_val]
            omega
          have hnotΔ : kStar ∉ Δ := by
            dsimp only [Δ]; cases useReduction
            · simp [hne_bar]
            · simp only [↓reduceIte]
              have hval_eq : val = approxSplitLoss D d I a kBar := rfl
              rw [hval_eq, ← reductionRadius_apply]
              have hle1 : (approxSplitLoss D d I a kBar : ℤ) ≤
                  (splitOptimalLoss D 2 I a kBar : ℤ) := by
                exact_mod_cast approxSplitLoss_le_splitOptimalLoss_two D I a kBar hd
              have hle2 := abs_splitOptimalLoss_sub_le D I a kBar kStar (d := 2) (by omega)
              rw [hzero, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hle2
              exact notMem_reductionSet_of_pos_of_le_abs (ζ := leftSampleCount D I a)
                (f := approxSplitLoss D d I a) K hU'_pos (hval_eq ▸ hval_pos) (hle1.trans hle2)
          rcases lt_or_gt_of_ne hne_bar with hlt | hgt
          · exact Finset.mem_union_left _ (mem_branchLeftRegion_iff.mpr ⟨hkK, hnotΔ, hlt⟩)
          · exact Finset.mem_union_right _ (mem_branchRightRegion_iff.mpr ⟨hkK, hnotΔ, hgt⟩)
        · exact Finset.mem_union_right _ hkKs

/-- Reduction-immunity criterion for zero-loss splits: if $d \ge 2$ and some candidate split
$(a, k^*) \in [p] \times \mathcal{K}^a$ achieves $V_2(\mathcal{I}, a, k^*) = 0$, then `ABR`
returns $U_{\mathrm{ABR}}(\mathcal{I}, d) = 0$ with or without candidate reduction. -/
theorem abrLoss_eq_zero_of_exists_zero_split (useReduction : Bool) (I : Finset (Fin n)) {d : ℕ}
    (hd : 2 ≤ d) (a : Fin p) {kStar : ℕ} (hkStar : kStar ∈ candidateIndices D I a)
    (hzero : splitOptimalLoss D 2 I a kStar = 0) : abrLoss D useReduction I d = 0 := by
  have hd0 : d ≠ 0 := by omega
  simp only [abrLoss_def, approxTreeSearch_def, hd0, ↓reduceIte]
  obtain ⟨as₁, as₂, hsplit⟩ := List.append_of_mem (List.mem_finRange a)
  rw [hsplit, List.foldl_append, List.foldl_cons]
  set st₁ := as₁.foldl
    (fun s b ↦ approxSplitSearch D useReduction I b d s.1 s.2 [candidateIndices D I b])
    (cartLoss D I d, cartTree D I d)
  set st₂ := approxSplitSearch D useReduction I a d st₁.1 st₁.2 [candidateIndices D I a]
  have hst₂ : st₂.1 = 0 := approxSplitSearch_zero_of_splitOptimalLoss_two_eq_zero D useReduction
    I a hd hzero st₁.1 st₁.2 [candidateIndices D I a] (Or.inr (by simp [hkStar]))
  have hmono : ∀ (bs : List (Fin p)) (st : ℕ × AxisAlignedTree (Fin p) ℝ Y),
      (bs.foldl (fun s b ↦ approxSplitSearch D useReduction I b d s.1 s.2 [candidateIndices D I b])
        st).1 ≤ st.1 := by
    intro bs; induction bs with
    | nil => intro _; exact le_rfl
    | cons b bs ih =>
      intro st; simp only [List.foldl_cons]
      exact (ih _).trans (childSplitSearch_fst_le D useReduction I b _ st.1 st.2 _)
  exact Nat.eq_zero_of_le_zero ((hmono as₂ st₂).trans hst₂.le)

end ApproximateBranchAndReduce

/-! ### Breadth-First Subtree Slice Correspondence and Truncated Transition Counterexample -/

section BreadthFirstSubtreeTransition
/-- Shifting a $1$-based breadth-first node index $t_1 \in \{1, \dots, 2^{d-1} - 1\}$ by $-1$
yields a $0$-based non-leaf-adjacent branch node $t_1 - 1 \in \mathcal{B}'_d$. -/
theorem oneBasedNode_mem_nonLeafAdj {d t1 : ℕ} (ht1 : t1 ∈ Finset.Icc 1 (2 ^ (d - 1) - 1)) :
    t1 - 1 ∈ nonLeafAdjBranchNodes d := by rw [Finset.mem_Icc] at ht1; rw [mem_nonLeafAdj]; omega
/-- For $t_1 \ge 1$, $\lfloor \log_2 t_1 \rfloor = \mathrm{nodeDepth}(t_1 - 1)$. -/
theorem oneBasedLog_eq_nodeDepth {t1 : ℕ} (ht1 : 1 ≤ t1) :
    Nat.log 2 t1 = nodeDepth (t1 - 1) := by rw [nodeDepth_apply, Nat.sub_add_cancel ht1]
/-- If $d \ge 2$ and $t_1 \in \{1, \dots, 2^{d-1} - 1\}$, $2 \le d - \lfloor \log_2 t_1 \rfloor$. -/
theorem two_le_mhabrSubtreeDepth {d t1 : ℕ} (hd : 2 ≤ d)
    (ht1 : t1 ∈ Finset.Icc 1 (2 ^ (d - 1) - 1)) : 2 ≤ d - Nat.log 2 t1 := by
  have hlt : nodeDepth (t1 - 1) < d - 1 := nodeDepth_lt_sub (oneBasedNode_mem_nonLeafAdj ht1)
  rw [oneBasedLog_eq_nodeDepth (Finset.mem_Icc.mp ht1).1]; omega
/-- Shifting $\{t_1 \cdot 2^j, \dots, (t_1 + 1) \cdot 2^j - 1\}$ by $-1$ gives
`subtreeLeaves j (t1 - 1)`. -/
theorem oneBasedSubtreeSlice_eq_subtreeLeaves {t1 : ℕ} (ht1 : 1 ≤ t1) (j : ℕ) :
    (Finset.Icc (t1 * 2 ^ j) ((t1 + 1) * 2 ^ j - 1)).image (· - 1) =
      subtreeLeaves j (t1 - 1) := by
  have hmul : 1 ≤ t1 * 2 ^ j := Nat.mul_pos ht1 Nat.one_le_two_pow
  have hadd : (t1 + 1) * 2 ^ j = t1 * 2 ^ j + 2 ^ j := by ring
  rw [subtree_eq_Ico, Nat.sub_add_cancel ht1, show t1 - 1 + 2 = t1 + 1 by omega]
  ext v; simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
  exact ⟨fun ⟨w, ⟨hw1, hw2⟩, hvw⟩ ↦ by omega, fun ⟨hv1, hv2⟩ ↦ ⟨v + 1, ⟨by omega, by omega⟩, rfl⟩⟩
/-- Shifting $\{2^j, \dots, 2^{j+1} - 1\}$ by $-1$ recovers `levelBranchNodes j`. -/
theorem oneBasedLocalSlice_eq_levelBranchNodes (j : ℕ) :
    (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).image (· - 1) = levelBranchNodes j := by
  have h := oneBasedSubtreeSlice_eq_subtreeLeaves (le_refl 1) j
  have hsub : subtreeLeaves j 0 = levelBranchNodes j := by
    rw [subtree_eq_Ico, levelBranchNodes_def]; congr 1 <;> ring_nf
  simpa only [one_mul, show (1 + 1) * 2 ^ j = 2 ^ (j + 1) by ring, Nat.sub_self, hsub] using h

/-- Truncated subtree parameter update replacing node parameters only up to relative depth
$\mathrm{depth}(T) - (\mathrm{depth}(T) - \mathrm{nodeDepth}(t))$ rather than full remaining
subtree depth $d_{\mathrm{sub}} = \mathrm{depth}(T) - \mathrm{nodeDepth}(t)$. -/
def replaceSubtreeTruncated {J R Y : Type*} (T : AxisAlignedTree J R Y) (t : ℕ)
    (T_sub : AxisAlignedTree J R Y) : AxisAlignedTree J R Y where
  depth := T.depth
  splitFeature v := if v ∈ subtreeNodeSet (T.depth - (T.depth - nodeDepth t)) t then
      T_sub.splitFeature (localIndex t v) else T.splitFeature v
  splitThreshold v := if v ∈ subtreeNodeSet (T.depth - (T.depth - nodeDepth t)) t then
      T_sub.splitThreshold (localIndex t v) else T.splitThreshold v
  leafLabel ℓ := if ℓ ∈ subtreeLeaves (T.depth - (T.depth - nodeDepth t)) t then
      T_sub.leafLabel (localIndex t ℓ) else T.leafLabel ℓ
lemma replaceSubtreeTruncated_def {J R Y : Type*} (T : AxisAlignedTree J R Y) (t : ℕ)
    (T_sub : AxisAlignedTree J R Y) : replaceSubtreeTruncated T t T_sub = AxisAlignedTree.mk T.depth
      (fun v ↦ if v ∈ subtreeNodeSet (T.depth - (T.depth - nodeDepth t)) t then
        T_sub.splitFeature (localIndex t v) else T.splitFeature v)
      (fun v ↦ if v ∈ subtreeNodeSet (T.depth - (T.depth - nodeDepth t)) t then
        T_sub.splitThreshold (localIndex t v) else T.splitThreshold v)
      (fun ℓ ↦ if ℓ ∈ subtreeLeaves (T.depth - (T.depth - nodeDepth t)) t then
        T_sub.leafLabel (localIndex t ℓ) else T.leafLabel ℓ) := by rfl
@[simp] lemma replaceSubtreeTruncated_depth {J R Y : Type*} (T : AxisAlignedTree J R Y) (t : ℕ)
    (T_sub : AxisAlignedTree J R Y) : (replaceSubtreeTruncated T t T_sub).depth = T.depth := by rfl

private def xorDataset : Dataset 4 2 (Fin 2) where
  features i a := match i.val, a.val with
    | 0, _ => 0 | 1, 0 => 0 | 1, _ => 1 | 2, 0 => 1 | 2, _ => 0 | _, _ => 1
  labels i := match i.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 0
private lemma xor_features_zero_or_one (i : Fin 4) (a : Fin 2) :
    xorDataset.features i a = 0 ∨ xorDataset.features i a = 1 := by
  rcases i with ⟨_ | _ | _ | _ | _, _⟩ <;> rcases a with ⟨_ | _ | _, _⟩ <;>
    first | exact Or.inl rfl | exact Or.inr rfl
private lemma constLoss_xor_pair {i j : Fin 4} (hij : i ≠ j)
    (hi : xorDataset.labels i = 0) (hj : xorDataset.labels j = 1) (c : Fin 2) :
    constLoss xorDataset {i, j} c = 1 := by
  rcases c with ⟨_ | _ | m, hm⟩
  · change constLoss xorDataset {i, j} 0 = 1
    rw [constLoss_apply, Finset.sum_pair hij, hi, hj, zeroOneLoss_self,
      zeroOneLoss_of_ne (by decide)]
  · change constLoss xorDataset {i, j} 1 = 1
    rw [constLoss_apply, Finset.sum_pair hij, hi, hj, zeroOneLoss_of_ne (by decide),
      zeroOneLoss_self]
  · omega
private lemma leafOptimalLoss_xor_pair {i j : Fin 4} (hij : i ≠ j)
    (hi : xorDataset.labels i = 0) (hj : xorDataset.labels j = 1) :
    leafOptimalLoss xorDataset {i, j} = 1 := by
  refine le_antisymm ((leafOptimalLoss_le_constLoss xorDataset {i, j} 0).trans
    (constLoss_xor_pair hij hi hj 0).le) ?_
  obtain ⟨c, hce⟩ := exists_constLoss_eq_leafOptimalLoss xorDataset {i, j}
  rw [← hce, constLoss_xor_pair hij hi hj c]
private lemma constLoss_xor_univ (c : Fin 2) : constLoss xorDataset Finset.univ c = 2 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1} ∪ {3, 2} := by
    ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, true_iff]
    change (i = 0 ∨ i = 1) ∨ i = 3 ∨ i = 2; omega
  rw [huniv, constLoss_union_disjoint xorDataset (by decide),
    constLoss_xor_pair (by decide) rfl rfl c, constLoss_xor_pair (by decide) rfl rfl c]
private lemma leafOptimalLoss_xor_univ : leafOptimalLoss xorDataset Finset.univ = 2 := by
  refine le_antisymm
    ((leafOptimalLoss_le_constLoss xorDataset Finset.univ 0).trans (constLoss_xor_univ 0).le) ?_
  obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss xorDataset Finset.univ
  rw [← hc, constLoss_xor_univ c]
private lemma greedySplitScore_xor_univ (a : Fin 2) (k : ℕ) :
    greedySplitScore xorDataset Finset.univ a k = 2 := by
  let θ := candidateThreshold xorDataset Finset.univ a k
  by_cases hlt0 : θ < 0
  · have hL : leftChildSamples xorDataset Finset.univ a k = ∅ := by
      rw [leftChildSamples_eq_filter, Finset.filter_eq_empty_iff]
      intro i _; rcases xor_features_zero_or_one i a with h | h <;> dsimp only [θ] at hlt0 <;>
        linarith
    have hR : rightChildSamples xorDataset Finset.univ a k = Finset.univ := by
      rw [rightChildSamples_eq_filter, Finset.filter_eq_self]
      intro i _; rcases xor_features_zero_or_one i a with h | h <;> dsimp only [θ] at hlt0 <;>
        linarith
    rw [greedySplitScore_def, hL, hR, leafOptimalLoss_empty, zero_add, leafOptimalLoss_xor_univ]
  · by_cases hge1 : 1 ≤ θ
    · have hL : leftChildSamples xorDataset Finset.univ a k = Finset.univ := by
        rw [leftChildSamples_eq_filter, Finset.filter_eq_self]
        intro i _; rcases xor_features_zero_or_one i a with h | h <;> dsimp only [θ] at hge1 <;>
          linarith
      have hR : rightChildSamples xorDataset Finset.univ a k = ∅ := by
        rw [rightChildSamples_eq_filter, Finset.filter_eq_empty_iff]
        intro i _; rcases xor_features_zero_or_one i a with h | h <;> dsimp only [θ] at hge1 <;>
          linarith
      rw [greedySplitScore_def, hL, hR, leafOptimalLoss_empty, add_zero, leafOptimalLoss_xor_univ]
    · have h0 : 0 ≤ θ := not_lt.mp hlt0; have h1 : θ < 1 := not_le.mp hge1
      have hle_iff : ∀ i, xorDataset.features i a ≤ θ ↔ xorDataset.features i a = 0 := fun i ↦ by
        rcases xor_features_zero_or_one i a with h | h <;> rw [h] <;>
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have hgt_iff : ∀ i, θ < xorDataset.features i a ↔ xorDataset.features i a = 1 := fun i ↦ by
        rcases xor_features_zero_or_one i a with h | h <;> rw [h] <;>
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have hmemL (S : Finset (Fin 4)) (hs : ∀ i : Fin 4, xorDataset.features i a = 0 ↔ i ∈ S) :
          leftChildSamples xorDataset Finset.univ a k = S := by
        ext i; rw [leftChildSamples_eq_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ i),
          show candidateThreshold xorDataset Finset.univ a k = θ from rfl, hle_iff, hs]
      have hmemR (S : Finset (Fin 4)) (hs : ∀ i : Fin 4, xorDataset.features i a = 1 ↔ i ∈ S) :
          rightChildSamples xorDataset Finset.univ a k = S := by
        ext i; rw [rightChildSamples_eq_filter, Finset.mem_filter,
          and_iff_right (Finset.mem_univ i),
          show candidateThreshold xorDataset Finset.univ a k = θ from rfl, hgt_iff, hs]
      have h4 (P : Fin 4 → Prop) (p0 : P 0) (p1 : P 1) (p2 : P 2) (p3 : P 3) : ∀ i, P i :=
        fun ⟨i, hi⟩ ↦ match i, hi with
          | 0, _ => p0 | 1, _ => p1 | 2, _ => p2 | 3, _ => p3 | _ + 4, hi => by omega
      have f10 {q : Prop} (h : (1 : ℝ) = 0) : q := absurd h one_ne_zero
      have f01 {q : Prop} (h : (0 : ℝ) = 1) : q := absurd h zero_ne_one
      rcases a with ⟨_ | _ | r, ha⟩
      · rw [greedySplitScore_def, hmemL {0, 1} (h4 _ ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
            ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩ ⟨f10, fun h ↦ absurd h (by decide)⟩
            ⟨f10, fun h ↦ absurd h (by decide)⟩),
          hmemR {3, 2} (h4 _ ⟨f01, fun h ↦ absurd h (by decide)⟩
            ⟨f01, fun h ↦ absurd h (by decide)⟩ ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
            ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩),
          leafOptimalLoss_xor_pair (by decide) rfl rfl,
          leafOptimalLoss_xor_pair (by decide) rfl rfl]
      · rw [greedySplitScore_def, hmemL {0, 2} (h4 _ ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
            ⟨f10, fun h ↦ absurd h (by decide)⟩ ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩
            ⟨f10, fun h ↦ absurd h (by decide)⟩),
          hmemR {3, 1} (h4 _ ⟨f01, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩ ⟨f01, fun h ↦ absurd h (by decide)⟩
            ⟨fun _ ↦ by decide, fun _ ↦ rfl⟩),
          leafOptimalLoss_xor_pair (by decide) rfl rfl,
          leafOptimalLoss_xor_pair (by decide) rfl rfl]
      · omega

/-- Concrete unit-scaled $4$-sample XOR counterexample at depth $d = 2$ and root node $t = 0$
(where $d_{\mathrm{sub}} = 2$ and $d - d_{\mathrm{sub}} = 0$): starting from
$T_{\mathrm{init}} = \mathrm{cartTree}(D, \mathcal{I}, 2)$ with loss $U = W_2(\mathcal{I})$ and
refining at the root via $T_{\mathrm{sub}} = \mathrm{abrTree}(D, \mathrm{true}, \mathcal{I}, 2)$
gives $U_{\mathrm{sub}} = 0 < U_0$, yet `replaceSubtreeTruncated` leaves depth-$2$ leaf labels
unchanged and has positive empirical loss (failing $L(\mathcal{I}, T_{\mathrm{trunc}}) =
U - U_0 + U_{\mathrm{sub}}$), whereas `T_init.replaceSubtree 0 T_sub` achieves zero loss. -/
theorem mhtrans_truncated_counterexample :
    ∃ D : Dataset 4 2 (Fin 2),
      let I : Finset (Fin 4) := Finset.univ; let T_init := cartTree D I 2
      let T_sub := abrTree D true I 2; let U := cartLoss D I 2
      let U_t := empiricalLoss D (reachedSamples D I T_init 0) (T_init.subtreeAt 0)
      let U_sub := abrLoss D true I 2
      D.IsUnitScaled ∧ empiricalLoss D I T_sub = 0 ∧ U_sub = 0 ∧ U_sub < U_t ∧
      0 < empiricalLoss D I (replaceSubtreeTruncated T_init 0 T_sub) ∧
      empiricalLoss D I (replaceSubtreeTruncated T_init 0 T_sub) ≠ U - U_t + U_sub ∧
      empiricalLoss D I (T_init.replaceSubtree 0 T_sub) = 0 ∧
      empiricalLoss D I (T_init.replaceSubtree 0 T_sub) = U - U_t + U_sub := by
  refine ⟨xorDataset, ?_⟩; dsimp only
  have hunit : xorDataset.IsUnitScaled := by
    rw [Dataset.isUnitScaled_iff]; intro i a
    rcases xor_features_zero_or_one i a with h | h <;> rw [h] <;> norm_num
  have hbest : cartBestSplit xorDataset Finset.univ = (0, 0) := by
    rw [cartBestSplit_eq_iff]
    refine ⟨zero_mem_candidateIndices _ _ _, fun a' k' _ ↦ ?_, fun a' k' _ _ ↦ ?_⟩
    · rw [greedySplitScore_xor_univ, greedySplitScore_xor_univ]
    · exact (eq_or_lt_of_le (Fin.zero_le a')).elim (fun ha ↦ Or.inr ⟨ha, Nat.zero_le k'⟩) Or.inl
  have hU : cartLoss xorDataset Finset.univ 2 = 2 := by
    rw [cartLoss_succ, hbest, leftChildSamples_zero, rightChildSamples_zero, cartLoss_empty,
      zero_add, cartLoss_succ, hbest, leftChildSamples_zero, rightChildSamples_zero,
      cartLoss_empty, zero_add, cartLoss_zero, leafOptimalLoss_xor_univ]
  have hUt : empiricalLoss xorDataset
      (reachedSamples xorDataset Finset.univ (cartTree xorDataset Finset.univ 2) 0)
      ((cartTree xorDataset Finset.univ 2).subtreeAt 0) = 2 := by
    rw [reachedSamples_zero, AxisAlignedTree.subtreeAt_zero_eq, ← cartLoss_def, hU]
  let TL := AxisAlignedTree.joinSubtrees (1 : Fin 2) (1 / 2 : ℝ)
    (AxisAlignedTree.constTree 0 0 0 (0 : Fin 2)) (AxisAlignedTree.constTree 0 0 0 1)
  let TR := AxisAlignedTree.joinSubtrees (1 : Fin 2) (1 / 2 : ℝ)
    (AxisAlignedTree.constTree 0 0 0 (1 : Fin 2)) (AxisAlignedTree.constTree 0 0 0 0)
  let Txor := AxisAlignedTree.joinSubtrees (0 : Fin 2) (1 / 2 : ℝ) TL TR
  have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1_nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  have hTL : ∀ x : Fin 2 → ℝ, TL.eval x = if x 1 ≤ 1 / 2 then 0 else 1 := fun x ↦ by
    dsimp only [TL]; rw [AxisAlignedTree.eval_joinSubtrees (by rfl)]
    split_ifs <;> rw [AxisAlignedTree.eval_constTree]
  have hTR : ∀ x : Fin 2 → ℝ, TR.eval x = if x 1 ≤ 1 / 2 then 1 else 0 := fun x ↦ by
    dsimp only [TR]; rw [AxisAlignedTree.eval_joinSubtrees (by rfl)]
    split_ifs <;> rw [AxisAlignedTree.eval_constTree]
  have hT : ∀ x : Fin 2 → ℝ, Txor.eval x = if x 0 ≤ 1 / 2 then TL.eval x else TR.eval x :=
    fun x ↦ by dsimp only [Txor]; rw [AxisAlignedTree.eval_joinSubtrees (by rfl)]
  have hTxor_eval : ∀ i : Fin 4, Txor.eval (xorDataset.features i) = xorDataset.labels i := by
    rintro ⟨_ | _ | _ | _ | m, hi⟩
    · rw [hT, hTL]; simp only [show xorDataset.features ⟨0, hi⟩ 0 = 0 from rfl,
        show xorDataset.features ⟨0, hi⟩ 1 = 0 from rfl, h0_le, ↓reduceIte]; rfl
    · rw [hT, hTL]; simp only [show xorDataset.features ⟨1, hi⟩ 0 = 0 from rfl,
        show xorDataset.features ⟨1, hi⟩ 1 = 1 from rfl, h0_le, h1_nle, ↓reduceIte]; rfl
    · rw [hT, hTR]; simp only [show xorDataset.features ⟨2, hi⟩ 0 = 1 from rfl,
        show xorDataset.features ⟨2, hi⟩ 1 = 0 from rfl, h0_le, h1_nle, ↓reduceIte]; rfl
    · rw [hT, hTR]; simp only [show xorDataset.features ⟨3, hi⟩ 0 = 1 from rfl,
        show xorDataset.features ⟨3, hi⟩ 1 = 1 from rfl, h1_nle, ↓reduceIte]; rfl
    · omega
  have hTxor_loss : empiricalLoss xorDataset Finset.univ Txor = 0 := by
    rw [empiricalLoss_apply, Finset.sum_eq_zero_iff]; intro i _; rw [hTxor_eval i, zeroOneLoss_self]
  have hopt : optimalLoss xorDataset 2 Finset.univ = 0 := Nat.eq_zero_of_le_zero
    ((optimalLoss_le_empiricalLoss xorDataset Finset.univ (T := Txor) rfl).trans hTxor_loss.le)
  have hUsub : abrLoss xorDataset true Finset.univ 2 = 0 := by rw [abrLoss_two_eq_optimalLoss, hopt]
  have hTsub_loss : empiricalLoss xorDataset Finset.univ (abrTree xorDataset true Finset.univ 2) =
      0 := by rw [← abrLoss_eq_empiricalLoss, hUsub]
  have hmaj_emp : majorityLabel xorDataset ∅ = 0 :=
    (majorityLabel_eq_iff xorDataset).mpr ⟨by simp, fun c' _ ↦ Fin.zero_le c'⟩
  have hmaj_univ : majorityLabel xorDataset Finset.univ = 0 :=
    (majorityLabel_eq_iff xorDataset).mpr
      ⟨(constLoss_xor_univ 0).trans leafOptimalLoss_xor_univ.symm, fun c' _ ↦ Fin.zero_le c'⟩
  have hnonterm : ¬ ((Finset.univ : Finset (Fin 4)).card ≤ 1 ∨
      leafOptimalLoss xorDataset Finset.univ = 0) := by
    rw [Finset.card_univ, Fintype.card_fin, leafOptimalLoss_xor_univ]; omega
  have hT1_leaf : ∀ ℓ, (cartTree xorDataset Finset.univ 1).leafLabel ℓ = 0 := fun ℓ ↦ by
    rw [cartTree_succ_of_nonterminal xorDataset 0 hnonterm, hbest, leftChildSamples_zero,
      rightChildSamples_zero, cartTree_zero, cartTree_zero, hmaj_emp, hmaj_univ,
      AxisAlignedTree.joinSubtrees_def]; dsimp only; split_ifs <;> rfl
  have hTinit_leaf : ∀ ℓ, (cartTree xorDataset Finset.univ 2).leafLabel ℓ = 0 := fun ℓ ↦ by
    rw [cartTree_succ_of_nonterminal xorDataset 1 hnonterm, hbest, leftChildSamples_zero,
      rightChildSamples_zero, cartTree_of_terminal xorDataset 1 (Or.inl (by simp)), hmaj_emp,
      AxisAlignedTree.joinSubtrees_def]; dsimp only; split_ifs <;> first | rfl | exact hT1_leaf _
  let T_init := cartTree xorDataset Finset.univ 2
  let T_sub := abrTree xorDataset true Finset.univ 2
  let T_trunc := replaceSubtreeTruncated T_init 0 T_sub
  have htrunc_pos : 0 < empiricalLoss xorDataset Finset.univ T_trunc := by
    let ℓ₁ := T_trunc.routedLeaf (xorDataset.features 1)
    have hmem : ℓ₁ ∈ leafNodes 2 := by
      simpa only [ℓ₁, T_trunc, replaceSubtreeTruncated_depth, T_init, cartTree_depth] using
        T_trunc.routedLeaf_mem_leafNodes (xorDataset.features 1)
    have hne0 : ℓ₁ ∉ subtreeLeaves (T_init.depth - (T_init.depth - nodeDepth 0)) 0 := by
      have hge : 3 ≤ ℓ₁ := (mem_leafNodes.mp hmem).1
      simp only [T_init, cartTree_depth, nodeDepth_zero, Nat.sub_zero, Nat.sub_self,
        subtreeLeaves_zero, Finset.mem_singleton]; omega
    have heval1 : T_trunc.eval (xorDataset.features 1) = 0 := by
      have hlbl : T_trunc.leafLabel ℓ₁ =
          if ℓ₁ ∈ subtreeLeaves (T_init.depth - (T_init.depth - nodeDepth 0)) 0 then
            T_sub.leafLabel (localIndex 0 ℓ₁) else T_init.leafLabel ℓ₁ := by
        dsimp only [T_trunc]; rw [replaceSubtreeTruncated_def]
      rw [AxisAlignedTree.eval_eq_leafLabel_routedLeaf,
        show T_trunc.routedLeaf (xorDataset.features 1) = ℓ₁ from rfl, hlbl]
      simp only [hne0, ↓reduceIte]; exact hTinit_leaf ℓ₁
    have h1 : empiricalLoss xorDataset {1} T_trunc = 1 := by
      rw [empiricalLoss_singleton, heval1]; exact zeroOneLoss_of_ne (by decide)
    have hle := empiricalLoss_mono_subset xorDataset (Finset.subset_univ {1}) T_trunc; omega
  have hTinit_loss : empiricalLoss xorDataset Finset.univ T_init = 2 :=
    (cartLoss_def xorDataset Finset.univ 2).symm.trans hU
  have hrep_zero : empiricalLoss xorDataset Finset.univ (T_init.replaceSubtree 0 T_sub) = 0 := by
    have hadd := empiricalLoss_replaceSubtree_add xorDataset Finset.univ
      (T := T_init) (T_sub := T_sub) (t := 0) (by simp [T_init]) (by simp [T_init, T_sub])
    rw [hUt, reachedSamples_zero, hTinit_loss, hTsub_loss] at hadd; omega
  refine ⟨hunit, hTsub_loss, hUsub, ?_, htrunc_pos, ?_, hrep_zero, ?_⟩
  · rw [hUsub, hUt]; omega
  · rw [hU, hUt, hUsub]; exact ne_of_gt htrunc_pos
  · rw [hrep_zero, hU, hUt, hUsub]
end BreadthFirstSubtreeTransition

/-! ### Moving-Horizon Approximate Branch-and-Reduce (`MHABR`) and Monotonicity -/

section MovingHorizonRefinement
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [LinearOrder Y] [Nonempty Y]
  (D : Dataset n p Y)

/-- Single breadth-first node refinement step of `MHABR` at $0$-based node $u$, updating `(U, T)`
and appending `U - Ut + Usub` to the accepted-loss history when $\mathcal{I}_u \ne \emptyset$ and
$U_{\mathrm{sub}} < U_u$. -/
noncomputable def mhabrNodeStep (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) (u : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ :=
  let U := state.1; let T := state.2.1; let acc := state.2.2
  let dSub := d - nodeDepth u; let It := reachedSamples D I T u
  if It.Nonempty then
    let Ut := empiricalLoss D It (T.subtreeAt u); let sub := approxTreeSearch D useReduction It dSub
    if sub.1 < Ut then (U - Ut + sub.1, T.replaceSubtree u sub.2, acc ++ [U - Ut + sub.1])
    else state
  else state
lemma mhabrNodeStep_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (state : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) (u : ℕ) :
    mhabrNodeStep D useReduction I d state u =
      let U := state.1; let T := state.2.1; let acc := state.2.2
      let dSub := d - nodeDepth u; let It := reachedSamples D I T u
      if It.Nonempty then
        let Ut := empiricalLoss D It (T.subtreeAt u)
        let sub := approxTreeSearch D useReduction It dSub
        if sub.1 < Ut then (U - Ut + sub.1, T.replaceSubtree u sub.2, acc ++ [U - Ut + sub.1])
        else state
      else state := by rfl

/-- Full execution state `(U, T, acceptedLosses)` of `MHABR`, initialized from `CART` at depth $d$
and folding `mhabrNodeStep` over `u ∈ List.range (2 ^ (d - 1) - 1)`. -/
noncomputable def mhabrRun (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ :=
  (List.range (2 ^ (d - 1) - 1)).foldl (mhabrNodeStep D useReduction I d)
    (cartLoss D I d, cartTree D I d, [cartLoss D I d])
lemma mhabrRun_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrRun D useReduction I d =
      (List.range (2 ^ (d - 1) - 1)).foldl (mhabrNodeStep D useReduction I d)
        (cartLoss D I d, cartTree D I d, [cartLoss D I d]) := by rfl

/-- Moving-horizon approximate branch-and-reduce method `MHABR`, returning `(U, T)`. -/
noncomputable def mhabr (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    ℕ × AxisAlignedTree (Fin p) ℝ Y :=
  ((mhabrRun D useReduction I d).1, (mhabrRun D useReduction I d).2.1)
lemma mhabr_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabr D useReduction I d =
      ((mhabrRun D useReduction I d).1, (mhabrRun D useReduction I d).2.1) := by rfl
/-- Final misclassification loss $U_{\mathrm{MHABR}}(\mathcal{I}, d)$ returned by `mhabr`. -/
noncomputable def mhabrLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) : ℕ :=
  (mhabr D useReduction I d).1
lemma mhabrLoss_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrLoss D useReduction I d = (mhabr D useReduction I d).1 := by rfl
/-- Final depth-$d$ decision tree returned by `mhabr`. -/
noncomputable def mhabrTree (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    AxisAlignedTree (Fin p) ℝ Y := (mhabr D useReduction I d).2
lemma mhabrTree_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrTree D useReduction I d = (mhabr D useReduction I d).2 := by rfl
/-- Chronological sequence $[U^{(0)}, U^{(1)}, \dots, U^{(R)}]$ of total training losses across
initial `CART` training ($U^{(0)} = W_d(\mathcal{I})$) and all accepted moving-horizon updates. -/
noncomputable def mhabrAcceptedLosses (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    List ℕ := (mhabrRun D useReduction I d).2.2
lemma mhabrAcceptedLosses_def (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrAcceptedLosses D useReduction I d = (mhabrRun D useReduction I d).2.2 := by rfl

private lemma getLast_append_singleton :
    ∀ (l : List ℕ) (x : ℕ) (h : l ++ [x] ≠ []), (l ++ [x]).getLast h = x
  | [], _, _ | [_], _, _ => rfl
  | _ :: b :: t, x, _ => getLast_append_singleton (b :: t) x (by simp)
private lemma isChain_append_singleton {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ} (hl : l ≠ []) {x : ℕ},
      l.IsChain R → R (l.getLast hl) x → (l ++ [x]).IsChain R
  | [], hl, _, _, _ => (hl rfl).elim
  | [_], _, _, _, hrel => by simpa using hrel
  | a :: b :: t, _, x, hch, hrel => by
    change List.IsChain R (a :: b :: (t ++ [x]))
    rw [List.isChain_cons_cons] at hch ⊢
    exact ⟨hch.1, isChain_append_singleton (List.cons_ne_nil b t) hch.2 hrel⟩
private lemma isChain_gt_imp_ge : ∀ {l : List ℕ}, l.IsChain (· > ·) → l.IsChain (· ≥ ·)
  | [], _ | [_], _ => by simp
  | _ :: b :: t, h => by
    simp only [List.isChain_cons_cons] at h ⊢; exact ⟨h.1.le, isChain_gt_imp_ge h.2⟩
private def mhabrStateInv (I : Finset (Fin n)) (d initU : ℕ)
    (st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ) : Prop :=
  st.2.1.depth = d ∧ st.1 = empiricalLoss D I st.2.1 ∧ st.1 ≤ initU ∧
    ∃ hne : st.2.2 ≠ [], st.2.2.head? = some initU ∧ st.2.2.getLast hne = st.1 ∧
      st.2.2.IsChain (· > ·)
private lemma mhabrInit_inv (I : Finset (Fin n)) (d : ℕ) :
    mhabrStateInv D I d (cartLoss D I d) (cartLoss D I d, cartTree D I d, [cartLoss D I d]) :=
  ⟨cartTree_depth D I d, cartLoss_def D I d, le_rfl, List.cons_ne_nil _ _, rfl, rfl, by simp⟩
private lemma mhabrNodeStep_inv (useReduction : Bool) (I : Finset (Fin n)) {d initU u : ℕ}
    (hu : nodeDepth u ≤ d) {st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ}
    (hinv : mhabrStateInv D I d initU st) :
    mhabrStateInv D I d initU (mhabrNodeStep D useReduction I d st u) ∧
      (mhabrNodeStep D useReduction I d st u).1 ≤ st.1 := by
  rcases st with ⟨U, T, acc⟩
  rcases hinv with ⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩
  dsimp only at hdepth hloss hle_init hne hhead hlast hchain; rw [mhabrNodeStep_def]; dsimp only
  by_cases hIt : (reachedSamples D I T u).Nonempty
  · simp only [hIt, ↓reduceIte]
    set Ut := empiricalLoss D (reachedSamples D I T u) (T.subtreeAt u)
    set sub := approxTreeSearch D useReduction (reachedSamples D I T u) (d - nodeDepth u)
    by_cases hlt : sub.1 < Ut
    · simp only [hlt, ↓reduceIte]
      have ht : nodeDepth u ≤ T.depth := hdepth ▸ hu
      have hUt_le : Ut ≤ U := hloss ▸ empiricalLoss_subtreeAt_le D I ht
      have hsubD : sub.2.depth = T.depth - nodeDepth u := by
        rw [hdepth, show sub.2 = abrTree D useReduction _ _ from rfl, abrTree_depth]
      have hsubL : sub.1 = empiricalLoss D (reachedSamples D I T u) sub.2 :=
        abrLoss_eq_empiricalLoss D useReduction _ _
      have hadd := empiricalLoss_replaceSubtree_add D I ht hsubD
      rw [← hloss, ← hsubL] at hadd
      have hU' : U - Ut + sub.1 = empiricalLoss D I (T.replaceSubtree u sub.2) := by omega
      have hU'_lt : U - Ut + sub.1 < U := by omega
      have hne' : acc ++ [U - Ut + sub.1] ≠ [] := by simp
      have hhead' : (acc ++ [U - Ut + sub.1]).head? = some initU := by
        cases acc with | nil => exact (hne rfl).elim | cons a t => exact hhead
      refine ⟨⟨by dsimp only; rw [AxisAlignedTree.replaceSubtree_depth, hdepth], hU',
        hU'_lt.le.trans hle_init, hne', hhead', getLast_append_singleton acc _ hne',
        isChain_append_singleton hne hchain (by rw [hlast]; exact hU'_lt)⟩, hU'_lt.le⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩, le_rfl⟩
  · simp only [hIt, ↓reduceIte]
    exact ⟨⟨hdepth, hloss, hle_init, hne, hhead, hlast, hchain⟩, le_rfl⟩
private lemma foldl_mhabrNodeStep_inv (useReduction : Bool) (I : Finset (Fin n)) (d initU : ℕ)
    {us : List ℕ} (hus : ∀ u ∈ us, nodeDepth u ≤ d)
    {st : ℕ × AxisAlignedTree (Fin p) ℝ Y × List ℕ} (hinv : mhabrStateInv D I d initU st) :
    mhabrStateInv D I d initU (us.foldl (mhabrNodeStep D useReduction I d) st) ∧
      (us.foldl (mhabrNodeStep D useReduction I d) st).1 ≤ st.1 := by
  induction us generalizing st with
  | nil => exact ⟨hinv, le_rfl⟩
  | cons u us ih =>
    simp only [List.foldl_cons]
    obtain ⟨hinv1, hle1⟩ := mhabrNodeStep_inv D useReduction I (hus u List.mem_cons_self) hinv
    obtain ⟨hinv2, hle2⟩ := ih (fun v hv ↦ hus v (List.mem_cons_of_mem u hv)) hinv1
    exact ⟨hinv2, hle2.trans hle1⟩
private lemma mhabrRun_inv (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrStateInv D I d (cartLoss D I d) (mhabrRun D useReduction I d) := by
  rw [mhabrRun_def]
  refine (foldl_mhabrNodeStep_inv D useReduction I d (cartLoss D I d) (fun u hu ↦ ?_)
    (mhabrInit_inv D I d)).1
  have hlt := nodeDepth_lt_sub (D := d) (mem_nonLeafAdj.mpr (List.mem_range.mp hu)); omega

/-- `mhabrTree D useReduction I d` has exact depth $d$. -/
@[simp] theorem mhabrTree_depth (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrTree D useReduction I d).depth = d := (mhabrRun_inv D useReduction I d).1
/-- `mhabrLoss D useReduction I d` equals the empirical loss of `mhabrTree D useReduction I d`. -/
theorem mhabrLoss_eq_empiricalLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrLoss D useReduction I d = empiricalLoss D I (mhabrTree D useReduction I d) :=
  (mhabrRun_inv D useReduction I d).2.1
/-- The accepted-loss history `mhabrAcceptedLosses` is always nonempty. -/
theorem mhabrAcceptedLosses_ne_nil (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrAcceptedLosses D useReduction I d ≠ [] := (mhabrRun_inv D useReduction I d).2.2.2.choose
/-- The initial entry $U^{(0)}$ of `mhabrAcceptedLosses` is the `CART` loss $W_d(\mathcal{I})$. -/
@[simp] theorem mhabrAcceptedLosses_head (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrAcceptedLosses D useReduction I d).head? = some (cartLoss D I d) :=
  (mhabrRun_inv D useReduction I d).2.2.2.choose_spec.1
/-- The final entry of `mhabrAcceptedLosses` equals `mhabrLoss D useReduction I d`. -/
theorem mhabrAcceptedLosses_getLast (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (hne : mhabrAcceptedLosses D useReduction I d ≠ []) :
    (mhabrAcceptedLosses D useReduction I d).getLast hne = mhabrLoss D useReduction I d :=
  (mhabrRun_inv D useReduction I d).2.2.2.choose_spec.2.1
/-- Every accepted moving-horizon update strictly decreases total training loss:
$U^{(r+1)} < U^{(r)}$ along `mhabrAcceptedLosses`. -/
theorem mhabrAcceptedLosses_chain_gt (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrAcceptedLosses D useReduction I d).IsChain (· > ·) :=
  (mhabrRun_inv D useReduction I d).2.2.2.choose_spec.2.2
/-- Monotonicity of accepted moving-horizon update losses: $U^{(r+1)} \le U^{(r)}$. -/
theorem mhabrAcceptedLosses_chain_ge (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    (mhabrAcceptedLosses D useReduction I d).IsChain (· ≥ ·) :=
  isChain_gt_imp_ge (mhabrAcceptedLosses_chain_gt D useReduction I d)
/-- `MHABR` never exceeds `CART`: $U_{\mathrm{MHABR}}(\mathcal{I}, d) \le W_d(\mathcal{I})$. -/
theorem mhabrLoss_le_cartLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    mhabrLoss D useReduction I d ≤ cartLoss D I d := (mhabrRun_inv D useReduction I d).2.2.1
/-- The globally optimal depth-$d$ loss never exceeds `mhabrLoss`. -/
theorem optimalLoss_le_mhabrLoss (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ) :
    optimalLoss D d I ≤ mhabrLoss D useReduction I d := by
  rw [mhabrLoss_eq_empiricalLoss]
  exact optimalLoss_le_empiricalLoss D I (mhabrTree_depth D useReduction I d)

/-- For every depth $d \in \mathbb{N}$, `MHABR` never exceeds the root `ABR` loss:
$U_{\mathrm{MHABR}}(\mathcal{I}, d) \le U_{\mathrm{ABR}}(\mathcal{I}, d)$. -/
theorem mhabrLoss_le_abrLoss (useReduction : Bool) (I : Finset (Fin n)) :
    ∀ d : ℕ, mhabrLoss D useReduction I d ≤ abrLoss D useReduction I d
  | 0 => (mhabrLoss_le_cartLoss D useReduction I 0).trans (by rw [cartLoss_zero, abrLoss_zero])
  | 1 => (mhabrLoss_le_cartLoss D useReduction I 1).trans
    (by rw [cartLoss_one_eq_optimalLoss, abrLoss_one_eq_optimalLoss])
  | d' + 2 => by
    have hpow : 2 ≤ 2 ^ (d' + 2 - 1) :=
      (show 2 = 2 ^ 1 from rfl).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (d' + 2 - 1) - 1 = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [mhabrLoss_def, mhabr_def, mhabrRun_def, hm, List.range_succ_eq_map, List.foldl_cons]
    obtain ⟨hinv1, _⟩ :=
      mhabrNodeStep_inv D useReduction I (u := 0) (by simp) (mhabrInit_inv D I (d' + 2))
    have hus : ∀ u ∈ List.map Nat.succ (List.range m), nodeDepth u ≤ d' + 2 := fun u hu ↦ by
      have hmem : u ∈ List.range (2 ^ (d' + 2 - 1) - 1) := by
        rw [hm, List.range_succ_eq_map]; exact List.mem_cons_of_mem 0 hu
      have hlt := nodeDepth_lt_sub (D := d' + 2) (mem_nonLeafAdj.mpr (List.mem_range.mp hmem))
      omega
    refine (foldl_mhabrNodeStep_inv D useReduction I (d' + 2) (cartLoss D I (d' + 2)) hus
      hinv1).2.trans ?_
    rw [mhabrNodeStep_def]; dsimp only
    rw [nodeDepth_zero, Nat.sub_zero, reachedSamples_zero, AxisAlignedTree.subtreeAt_zero_eq,
      ← cartLoss_def]
    by_cases hI : I.Nonempty
    · simp only [hI, ↓reduceIte]
      have habr_le := abrLoss_le_cartLoss D useReduction I (d' + 2)
      rw [abrLoss_def] at habr_le ⊢; split_ifs with hlt <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; simp
/-- At depth $2$, `MHABR` achieves the globally optimal loss $V_2(\mathcal{I})$ with or without
candidate reduction. -/
theorem mhabrLoss_two_eq_optimalLoss (useReduction : Bool) (I : Finset (Fin n)) :
    mhabrLoss D useReduction I 2 = optimalLoss D 2 I :=
  le_antisymm ((mhabrLoss_le_abrLoss D useReduction I 2).trans
    (abrLoss_two_eq_optimalLoss D useReduction I).le) (optimalLoss_le_mhabrLoss D useReduction I 2)
/-- If `ABR` achieves zero misclassification loss at depth $d$, so does `MHABR`. -/
theorem mhabrLoss_eq_zero_of_abrLoss_eq_zero (useReduction : Bool) (I : Finset (Fin n)) (d : ℕ)
    (hzero : abrLoss D useReduction I d = 0) : mhabrLoss D useReduction I d = 0 :=
  Nat.eq_zero_of_le_zero ((mhabrLoss_le_abrLoss D useReduction I d).trans hzero.le)
/-- For $d \ge 2$, if some candidate split $(a, k^*) \in [p] \times \mathcal{K}^a$ has
$V_2(\mathcal{I}, a, k^*) = 0$, then `MHABR` returns zero misclassification loss. -/
theorem mhabrLoss_eq_zero_of_exists_zero_split (useReduction : Bool) (I : Finset (Fin n)) {d : ℕ}
    (hd : 2 ≤ d) (a : Fin p) {kStar : ℕ} (hkStar : kStar ∈ candidateIndices D I a)
    (hzero : splitOptimalLoss D 2 I a kStar = 0) : mhabrLoss D useReduction I d = 0 :=
  mhabrLoss_eq_zero_of_abrLoss_eq_zero D useReduction I d
    (abrLoss_eq_zero_of_exists_zero_split D useReduction I hd a hkStar hzero)
end MovingHorizonRefinement

end Papers.arxiv_2609_38194
