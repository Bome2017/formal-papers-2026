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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_38194.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lipschitz Bounds, Safe Candidate Reduction, and Midpoint Bisection Termination

Boundary analysis of empirical decision-tree loss across nested sample index sets, Lipschitz-type
variation bounds for fixed-split root–subtree objectives with respect to cumulative left-child
sample counts, regional lower bounds, safe candidate-threshold reduction, order-convex interval
invariance under monotone sample counts, and logarithmic midpoint-bisection termination bounds.

## Main declarations
- `Papers.arxiv_2609_38194.updateUpperBound`: iterative incumbent upper-bound update
  $\min(U, v)$.
- `Papers.arxiv_2609_38194.familyOptimalLoss_mono_subset`,
  `Papers.arxiv_2609_38194.familyOptimalLoss_le_add_card_sub`,
  `Papers.arxiv_2609_38194.familyOptimalLoss_diff_bounds`,
  `Papers.arxiv_2609_38194.optimalLoss_mono_subset`,
  `Papers.arxiv_2609_38194.optimalLoss_le_add_card_sub`,
  `Papers.arxiv_2609_38194.optimalLoss_diff_bounds`: sample-subset monotonicity and cardinality
  increment bounds for optimal empirical tree loss.
- `Papers.arxiv_2609_38194.abs_splitOptimalLoss_sub_le`,
  `Papers.arxiv_2609_38194.abs_splitOptimalLoss_sub_le_real`: Lipschitz-type bound
  $|V_d(\mathcal{I}, a, k_1) - V_d(\mathcal{I}, a, k_2)| \le |\zeta(k_1) - \zeta(k_2)|$.
- `Papers.arxiv_2609_38194.regionLowerBound`, `Papers.arxiv_2609_38194.reductionRadius`,
  `Papers.arxiv_2609_38194.reductionSet`,
  `Papers.arxiv_2609_38194.le_of_mem_reductionSet_of_lipschitz`,
  `Papers.arxiv_2609_38194.le_splitOptimalLoss_of_mem_reductionSet`,
  `Papers.arxiv_2609_38194.inf_sdiff_reductionSet_preserve_optimum`,
  `Papers.arxiv_2609_38194.regionLowerBound_le_splitOptimalLoss`: interval lower bounds and
  global-optimum-preserving candidate reduction.
- `Papers.arxiv_2609_38194.midpointIndex`, `Papers.arxiv_2609_38194.selectMidpoint`,
  `Papers.arxiv_2609_38194.branchLeftRegion`, `Papers.arxiv_2609_38194.branchRightRegion`,
  `Papers.arxiv_2609_38194.BisectionDescendant`,
  `Papers.arxiv_2609_38194.bisectionTerminationBound`,
  `Papers.arxiv_2609_38194.card_div_le_of_bisectionDescendant`: midpoint branching, interval
  order-convexity, and logarithmic tolerance-termination guarantees.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex`):
- `\label{ub}`: `updateUpperBound`, `updateUpperBound_le_left`, `updateUpperBound_le_right`.
- `\label{sloss}`, `\label{app1}`: `familyOptimalLoss_mono_subset`,
  `familyOptimalLoss_le_add_card_sub`, `familyOptimalLoss_diff_bounds`, `optimalLoss_mono_subset`,
  `optimalLoss_le_add_card_sub`, `optimalLoss_diff_bounds`.
- `\label{conti}`: `abs_splitOptimalLoss_sub_le`, `abs_splitOptimalLoss_sub_le_real`.
- `\label{lb}`: `regionLowerBound`, `regionLowerBound_le_of_monotone_of_lipschitz`,
  `regionLowerBound_le_splitOptimalLoss`, `subset_reductionSet_of_sub_regionLowerBound_nonpos`,
  `le_splitOptimalLoss_of_sub_regionLowerBound_nonpos`.
- `\label{prune}`: `reductionRadius`, `reductionSet`, `mem_reductionSet_self`,
  `le_of_mem_reductionSet_of_lipschitz`, `min'_insert_image_sdiff_reductionSet_of_lipschitz`,
  `le_splitOptimalLoss_of_mem_reductionSet`, `inf_sdiff_reductionSet_preserve_optimum`,
  `notMem_reductionSet_of_pos_of_le_abs`, `sdiff_reductionSet_eq_filter_of_le`,
  `min'_insert_image_branch_union_of_lipschitz`, `inf_branch_union_preserve_optimum`.
- `\label{terminate}`: `midpointIndex`, `selectMidpoint`, `branchLeftRegion`, `branchRightRegion`,
  `branchLeftRegion_union_branchRightRegion`,
  `card_branchLeftRegion_add_card_branchRightRegion_lt`, `branchLeftRegion_reductionSet_eq_Icc`,
  `branchRightRegion_reductionSet_eq_Icc`, `card_branchLeftRegion_midpointIndex_le`,
  `card_branchRightRegion_midpointIndex_le`, `BisectionDescendant`, `bisectionTerminationBound`,
  `card_le_of_bisectionDescendant_candidateIndices`,
  `card_real_le_of_bisectionDescendant_candidateIndices`,
  `card_le_ceil_of_bisectionDescendant_candidateIndices`,
  `card_div_le_of_bisectionDescendant`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Incumbent Upper-Bound Update -/

/-- Iterative incumbent upper-bound update $\min(U, v)$ after evaluating a candidate split loss
$v$. -/
def updateUpperBound (U val : ℕ) : ℕ := min U val

lemma updateUpperBound_def : updateUpperBound = fun U val ↦ min U val := by rfl

@[simp] lemma updateUpperBound_apply (U val : ℕ) : updateUpperBound U val = min U val := by rfl

/-- Updating the incumbent upper bound never increases the prior incumbent $U$. -/
lemma updateUpperBound_le_left (U val : ℕ) : updateUpperBound U val ≤ U := Nat.min_le_left U val

/-- The updated incumbent upper bound never exceeds the newly evaluated loss $v$. -/
lemma updateUpperBound_le_right (U val : ℕ) : updateUpperBound U val ≤ val :=
  Nat.min_le_right U val

/-! ### Boundary Analysis of Optimal Tree Loss -/

section FamilyBoundaryAnalysis

variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)

/-- Sample-set monotonicity of minimum empirical loss over any nonempty tree family $S$: if
$I_1 \subseteq I_2$, then $L(I_1) \le L(I_2)$. -/
theorem familyOptimalLoss_mono_subset {S : Set (AxisAlignedTree (Fin p) ℝ Y)} (hS : S.Nonempty)
    {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    familyOptimalLoss D S I₁ ≤ familyOptimalLoss D S I₂ := by
  obtain ⟨T₂, hT₂, hloss₂⟩ := exists_mem_empiricalLoss_eq_familyOptimalLoss D hS I₂
  calc familyOptimalLoss D S I₁
      ≤ empiricalLoss D I₁ T₂ := familyOptimalLoss_le_of_mem D I₁ hT₂
    _ ≤ empiricalLoss D I₂ T₂ := empiricalLoss_mono_subset D hsub T₂
    _ = familyOptimalLoss D S I₂ := hloss₂

/-- Sample-extension upper bound on minimum empirical loss over any nonempty tree family $S$: if
$I_1 \subseteq I_2$, then $L(I_2) \le L(I_1) + (|I_2| - |I_1|)$. -/
theorem familyOptimalLoss_le_add_card_sub {S : Set (AxisAlignedTree (Fin p) ℝ Y)} (hS : S.Nonempty)
    {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    familyOptimalLoss D S I₂ ≤ familyOptimalLoss D S I₁ + (I₂.card - I₁.card) := by
  obtain ⟨T₁, hT₁, hloss₁⟩ := exists_mem_empiricalLoss_eq_familyOptimalLoss D hS I₁
  have hle : familyOptimalLoss D S I₂ ≤ empiricalLoss D I₂ T₁ :=
    familyOptimalLoss_le_of_mem D I₂ hT₁
  have hsdiff := empiricalLoss_sdiff_add D hsub T₁
  have hcard_sdiff : (I₂ \ I₁).card = I₂.card - I₁.card := Finset.card_sdiff_of_subset hsub
  have hrem : empiricalLoss D (I₂ \ I₁) T₁ ≤ I₂.card - I₁.card := by
    rw [← hcard_sdiff]
    exact empiricalLoss_le_card D (I₂ \ I₁) T₁
  omega

/-- Signed boundary-analysis inequalities $0 \le L(I_2) - L(I_1) \le |I_2| - |I_1|$ in $\mathbb{Z}$
for any nonempty tree family $S$ and nested sample sets $I_1 \subseteq I_2$. -/
theorem familyOptimalLoss_diff_bounds {S : Set (AxisAlignedTree (Fin p) ℝ Y)} (hS : S.Nonempty)
    {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    0 ≤ (familyOptimalLoss D S I₂ : ℤ) - (familyOptimalLoss D S I₁ : ℤ) ∧
      (familyOptimalLoss D S I₂ : ℤ) - (familyOptimalLoss D S I₁ : ℤ) ≤
        (I₂.card : ℤ) - (I₁.card : ℤ) := by
  have hmono := familyOptimalLoss_mono_subset D hS hsub
  have hadd := familyOptimalLoss_le_add_card_sub D hS hsub
  have hcard : I₁.card ≤ I₂.card := Finset.card_le_card hsub
  omega

end FamilyBoundaryAnalysis

section OptimalLossBoundaryAnalysis

variable {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)

/-- Sample-set monotonicity of optimal depth-$d$ misclassification loss: for $I_1 \subseteq I_2$,
$V_d(I_1) \le V_d(I_2)$. -/
theorem optimalLoss_mono_subset (d : ℕ) {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    optimalLoss D d I₁ ≤ optimalLoss D d I₂ := by
  rw [optimalLoss_def, optimalLoss_def]
  exact familyOptimalLoss_mono_subset D (treesOfDepth_nonempty d) hsub

/-- Sample-extension upper bound on optimal depth-$d$ misclassification loss: for
$I_1 \subseteq I_2$, $V_d(I_2) \le V_d(I_1) + (|I_2| - |I_1|)$. -/
theorem optimalLoss_le_add_card_sub (d : ℕ) {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    optimalLoss D d I₂ ≤ optimalLoss D d I₁ + (I₂.card - I₁.card) := by
  rw [optimalLoss_def, optimalLoss_def]
  exact familyOptimalLoss_le_add_card_sub D (treesOfDepth_nonempty d) hsub

/-- Signed boundary-analysis bounds $0 \le V_d(I_2) - V_d(I_1) \le |I_2| - |I_1|$ in $\mathbb{Z}$
for nested sample sets $I_1 \subseteq I_2$. -/
theorem optimalLoss_diff_bounds (d : ℕ) {I₁ I₂ : Finset (Fin n)} (hsub : I₁ ⊆ I₂) :
    0 ≤ (optimalLoss D d I₂ : ℤ) - (optimalLoss D d I₁ : ℤ) ∧
      (optimalLoss D d I₂ : ℤ) - (optimalLoss D d I₁ : ℤ) ≤ (I₂.card : ℤ) - (I₁.card : ℤ) := by
  rw [optimalLoss_def, optimalLoss_def]
  exact familyOptimalLoss_diff_bounds D (treesOfDepth_nonempty d) hsub

/-! ### Lipschitz-Type Variation Bound on Root–Subtree Split Loss -/

private lemma abs_splitOptimalLoss_succ_sub_le_of_le (d' : ℕ) (I : Finset (Fin n)) (a : Fin p)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    |(splitOptimalLoss D (d' + 1) I a k₁ : ℤ) - (splitOptimalLoss D (d' + 1) I a k₂ : ℤ)| ≤
      |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)| := by
  rw [splitOptimalLoss_succ, splitOptimalLoss_succ]
  have hL := optimalLoss_diff_bounds D d' (leftChildSamples_mono D I a hle)
  have hR := optimalLoss_diff_bounds D d' (rightChildSamples_anti D I a hle)
  have hc₁ : leftSampleCount D I a k₁ ≤ I.card := leftSampleCount_le_card D I a k₁
  have hc₂ : leftSampleCount D I a k₂ ≤ I.card := leftSampleCount_le_card D I a k₂
  have hmono : leftSampleCount D I a k₁ ≤ leftSampleCount D I a k₂ :=
    leftSampleCount_mono D I a hle
  rw [card_leftChildSamples, card_leftChildSamples] at hL
  rw [card_rightChildSamples, card_rightChildSamples, Nat.cast_sub hc₁, Nat.cast_sub hc₂] at hR
  push_cast
  rw [abs_le, abs_sub_comm (leftSampleCount D I a k₁ : ℤ), abs_of_nonneg (by omega)]
  omega

/-- Integer Lipschitz-type inequality $|V_d(I, a, k_1) - V_d(I, a, k_2)| \le
|\zeta(k_1) - \zeta(k_2)|$ for any depth $d \ge 1$ and split indices $k_1, k_2 \in \mathbb{N}$. -/
theorem abs_splitOptimalLoss_sub_le {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (k₁ k₂ : ℕ)
    (hd : 1 ≤ d) :
    |(splitOptimalLoss D d I a k₁ : ℤ) - (splitOptimalLoss D d I a k₂ : ℤ)| ≤
      |(leftSampleCount D I a k₁ : ℤ) - (leftSampleCount D I a k₂ : ℤ)| := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rcases le_total k₁ k₂ with hle | hle
  · exact abs_splitOptimalLoss_succ_sub_le_of_le D d' I a hle
  · rw [abs_sub_comm (splitOptimalLoss D (d' + 1) I a k₁ : ℤ),
      abs_sub_comm (leftSampleCount D I a k₁ : ℤ)]
    exact abs_splitOptimalLoss_succ_sub_le_of_le D d' I a hle

/-- Real-valued Lipschitz-type inequality $|V_d(I, a, k_1) - V_d(I, a, k_2)| \le
|\zeta(k_1) - \zeta(k_2)|$ for any depth $d \ge 1$ and split indices $k_1, k_2 \in \mathbb{N}$. -/
theorem abs_splitOptimalLoss_sub_le_real {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (k₁ k₂ : ℕ)
    (hd : 1 ≤ d) :
    |(splitOptimalLoss D d I a k₁ : ℝ) - (splitOptimalLoss D d I a k₂ : ℝ)| ≤
      |(leftSampleCount D I a k₁ : ℝ) - (leftSampleCount D I a k₂ : ℝ)| := by
  exact_mod_cast abs_splitOptimalLoss_sub_le D I a k₁ k₂ hd

end OptimalLossBoundaryAnalysis

/-! ### Regional Lower Bound and Safe Candidate Reduction -/

/-- Regional lower bound $\min(f(\bar{k}) - |\zeta(\bar{k}) - \zeta(l)|,
f(\bar{k}) - |\zeta(\bar{k}) - \zeta(m)|)$ over an index interval $[l, m]$. -/
def regionLowerBound (ζ f : ℕ → ℕ) (kBar l m : ℕ) : ℤ :=
  min ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ l : ℤ)|) ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ m : ℤ)|)

lemma regionLowerBound_def :
    regionLowerBound = fun ζ f kBar l m ↦
      min ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ l : ℤ)|)
        ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ m : ℤ)|) := by rfl

@[simp] lemma regionLowerBound_apply (ζ f : ℕ → ℕ) (kBar l m : ℕ) :
    regionLowerBound ζ f kBar l m =
      min ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ l : ℤ)|)
        ((f kBar : ℤ) - |(ζ kBar : ℤ) - (ζ m : ℤ)|) := by rfl

/-- Nonnegative reduction radius $\delta(\bar{k}) = f(\bar{k}) - U$ relative to incumbent $U$. -/
def reductionRadius (fkBar U : ℕ) : ℕ := fkBar - U

lemma reductionRadius_def : reductionRadius = fun fkBar U ↦ fkBar - U := by rfl

@[simp] lemma reductionRadius_apply (fkBar U : ℕ) : reductionRadius fkBar U = fkBar - U := by rfl

lemma coe_reductionRadius {fkBar U : ℕ} (hU : U ≤ fkBar) :
    (reductionRadius fkBar U : ℤ) = (fkBar : ℤ) - (U : ℤ) := by
  rw [reductionRadius_apply, Nat.cast_sub hU]

/-- Candidate reduction set $\Delta = \{k \in K \mid |\zeta(k) - \zeta(\bar{k})| \le \delta\}$
around the evaluated split $\bar{k}$. -/
def reductionSet (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ) : Finset ℕ :=
  K.filter (fun k ↦ |(ζ k : ℤ) - (ζ kBar : ℤ)| ≤ (δ : ℤ))

lemma reductionSet_def (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ) :
    reductionSet ζ K kBar δ = K.filter (fun k ↦ |(ζ k : ℤ) - (ζ kBar : ℤ)| ≤ (δ : ℤ)) := by rfl

@[simp] lemma mem_reductionSet_iff {ζ : ℕ → ℕ} {K : Finset ℕ} {kBar δ k : ℕ} :
    k ∈ reductionSet ζ K kBar δ ↔ k ∈ K ∧ |(ζ k : ℤ) - (ζ kBar : ℤ)| ≤ (δ : ℤ) := by
  rw [reductionSet_def, Finset.mem_filter]

@[simp] lemma reductionSet_empty (ζ : ℕ → ℕ) (kBar δ : ℕ) : reductionSet ζ ∅ kBar δ = ∅ := by
  ext k; simp

lemma reductionSet_subset (ζ : ℕ → ℕ) (K : Finset ℕ) (kBar δ : ℕ) :
    reductionSet ζ K kBar δ ⊆ K := by
  rw [reductionSet_def]; exact Finset.filter_subset _ K

/-- The evaluated index $\bar{k} \in K$ always belongs to `reductionSet ζ K kBar δ`. -/
theorem mem_reductionSet_self {ζ : ℕ → ℕ} {K : Finset ℕ} {kBar : ℕ} (hkBar : kBar ∈ K) (δ : ℕ) :
    kBar ∈ reductionSet ζ K kBar δ := by
  rw [mem_reductionSet_iff]
  exact ⟨hkBar, by simp⟩

/-- General Lipschitz safe-pruning principle: if $|f(\bar{k}) - f(k)| \le |\zeta(\bar{k}) -
\zeta(k)|$ for all $k \in K$ and $U \le f(\bar{k})$, then every $k \in \Delta$ satisfies
$U \le f(k)$. -/
theorem le_of_mem_reductionSet_of_lipschitz {ζ f : ℕ → ℕ} {K : Finset ℕ} {kBar U : ℕ}
    (hlip : ∀ k ∈ K, |(f kBar : ℤ) - (f k : ℤ)| ≤ |(ζ kBar : ℤ) - (ζ k : ℤ)|)
    (hU : U ≤ f kBar) {k : ℕ}
    (hk : k ∈ reductionSet ζ K kBar (reductionRadius (f kBar) U)) : U ≤ f k := by
  obtain ⟨hkK, habs⟩ := mem_reductionSet_iff.mp hk
  have hfk := hlip k hkK
  have hsub := le_abs_self ((f kBar : ℤ) - (f k : ℤ))
  rw [abs_sub_comm (ζ k : ℤ), coe_reductionRadius hU] at habs
  omega

/-- Removing `reductionSet` while retaining the incumbent $U \le f(\bar{k})$ preserves the minimum
objective value over any candidate set $K$ on which $f$ is $\zeta$-Lipschitz. -/
theorem min'_insert_image_sdiff_reductionSet_of_lipschitz {ζ f : ℕ → ℕ} {K : Finset ℕ} {kBar U : ℕ}
    (hlip : ∀ k ∈ K, |(f kBar : ℤ) - (f k : ℤ)| ≤ |(ζ kBar : ℤ) - (ζ k : ℤ)|)
    (hU : U ≤ f kBar) :
    (insert U ((K \ reductionSet ζ K kBar (reductionRadius (f kBar) U)).image f)).min'
        (Finset.insert_nonempty _ _) =
      (insert U (K.image f)).min' (Finset.insert_nonempty _ _) := by
  set Δ := reductionSet ζ K kBar (reductionRadius (f kBar) U)
  refine le_antisymm ?_ (Finset.min'_subset _ (Finset.insert_subset_insert U
    (Finset.image_subset_image Finset.sdiff_subset)))
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  rcases Finset.mem_insert.mp hy with hyU | hy'
  · rw [hyU]; exact Finset.min'_le _ _ (Finset.mem_insert_self U _)
  · obtain ⟨k, hkK, rfl⟩ := Finset.mem_image.mp hy'
    by_cases hkΔ : k ∈ Δ
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self U _)).trans
        (le_of_mem_reductionSet_of_lipschitz hlip hU hkΔ)
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr ⟨hkK, hkΔ⟩)))

/-- Reduction-immunity criterion: if $0 < U$, $0 < f(\bar{k})$, and
$f(\bar{k}) \le |\zeta(\bar{k}) - \zeta(k^*)|$, then $k^*$ is not removed by `reductionSet`. -/
theorem notMem_reductionSet_of_pos_of_le_abs {ζ f : ℕ → ℕ} (K : Finset ℕ) {kBar kStar U : ℕ}
    (hU : 0 < U) (hf : 0 < f kBar) (hle : (f kBar : ℤ) ≤ |(ζ kBar : ℤ) - (ζ kStar : ℤ)|) :
    kStar ∉ reductionSet ζ K kBar (reductionRadius (f kBar) U) := by
  rw [mem_reductionSet_iff, reductionRadius_apply, abs_sub_comm]
  intro ⟨_, habs⟩
  omega

/-- Ascending-scan reduction characterization: when $\zeta$ is monotone and $\bar{k} \le k$ for
every $k \in K$, removing `reductionSet ζ K kBar δ` retains precisely $\{k \in K \mid \delta <
\zeta(k) - \zeta(\bar{k})\}$. -/
theorem sdiff_reductionSet_eq_filter_of_le {ζ : ℕ → ℕ} (hmono : Monotone ζ) {K : Finset ℕ}
    {kBar : ℕ} (hle : ∀ k ∈ K, kBar ≤ k) (δ : ℕ) :
    K \ reductionSet ζ K kBar δ = K.filter (fun k ↦ (δ : ℤ) < (ζ k : ℤ) - (ζ kBar : ℤ)) := by
  ext k
  simp only [Finset.mem_sdiff, mem_reductionSet_iff, Finset.mem_filter]
  refine ⟨fun ⟨hkK, hnot⟩ ↦ ⟨hkK, ?_⟩, fun ⟨hkK, hlt⟩ ↦ ⟨hkK, fun ⟨_, habs⟩ ↦ ?_⟩⟩
  · have hζ : ζ kBar ≤ ζ k := hmono (hle k hkK)
    have hgt : (δ : ℤ) < |(ζ k : ℤ) - (ζ kBar : ℤ)| := not_le.mp fun h ↦ hnot ⟨hkK, h⟩
    rw [abs_of_nonneg (by omega)] at hgt
    omega
  · have hsub := le_abs_self ((ζ k : ℤ) - (ζ kBar : ℤ))
    omega

private lemma abs_sub_le_max_endpoints_of_monotoneOn {ζ : ℕ → ℕ} {l m : ℕ}
    (hmono : MonotoneOn ζ (Finset.Icc l m : Set ℕ)) (kBar : ℕ) {k : ℕ}
    (hk : k ∈ Finset.Icc l m) :
    |(ζ kBar : ℤ) - (ζ k : ℤ)| ≤
      max |(ζ kBar : ℤ) - (ζ l : ℤ)| |(ζ kBar : ℤ) - (ζ m : ℤ)| := by
  obtain ⟨hlk, hkm⟩ := Finset.mem_Icc.mp hk
  have hlm : l ≤ m := hlk.trans hkm
  have hl_mem : (l : ℕ) ∈ (Finset.Icc l m : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hlm⟩)
  have hm_mem : (m : ℕ) ∈ (Finset.Icc l m : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlm, le_rfl⟩)
  have hk_mem : (k : ℕ) ∈ (Finset.Icc l m : Set ℕ) := Finset.mem_coe.mpr hk
  have hζlk : ζ l ≤ ζ k := hmono hl_mem hk_mem hlk
  have hζkm : ζ k ≤ ζ m := hmono hk_mem hm_mem hkm
  rcases le_total (ζ kBar) (ζ k) with hbar | hbar
  · rw [abs_of_nonpos (by omega)]
    refine le_max_of_le_right ?_
    rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    refine le_max_of_le_left ?_
    rw [abs_of_nonneg (by omega)]
    omega

/-- General interval lower-bound inequality: when $\zeta$ is monotone on $[l, m]$ and $f$ satisfies
$|f(\bar{k}) - f(k)| \le |\zeta(\bar{k}) - \zeta(k)|$ for $k \in [l, m]$, `regionLowerBound`
minorizes $f(k)$ for every $k \in [l, m]$. -/
theorem regionLowerBound_le_of_monotone_of_lipschitz {ζ f : ℕ → ℕ} {l m : ℕ}
    (hmono : MonotoneOn ζ (Finset.Icc l m : Set ℕ)) (kBar : ℕ)
    (hlip : ∀ k ∈ Finset.Icc l m, |(f kBar : ℤ) - (f k : ℤ)| ≤ |(ζ kBar : ℤ) - (ζ k : ℤ)|)
    {k : ℕ} (hk : k ∈ Finset.Icc l m) :
    regionLowerBound ζ f kBar l m ≤ (f k : ℤ) := by
  have hend := abs_sub_le_max_endpoints_of_monotoneOn hmono kBar hk
  have hfk := hlip k hk
  have hsub := le_abs_self ((f kBar : ℤ) - (f k : ℤ))
  rw [regionLowerBound_apply]
  omega

section SplitOptimalLossGapSet

variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)

/-- Nonpositive optimality gap $U - LB \le 0$ implies that the entire region $K \subseteq [l, m]$
lies inside `reductionSet` whenever $U \le V_d(I, a, \bar{k})$. -/
theorem subset_reductionSet_of_sub_regionLowerBound_nonpos {d : ℕ} (I : Finset (Fin n))
    (a : Fin p) {K : Finset ℕ} {kBar l m U : ℕ} (hK : K ⊆ Finset.Icc l m)
    (hU : U ≤ splitOptimalLoss D d I a kBar)
    (hgap : (U : ℤ) -
      regionLowerBound (leftSampleCount D I a) (splitOptimalLoss D d I a) kBar l m ≤ 0) :
    K ⊆ reductionSet (leftSampleCount D I a) K kBar
      (reductionRadius (splitOptimalLoss D d I a kBar) U) := by
  intro k hkK
  rw [mem_reductionSet_iff, coe_reductionRadius hU, abs_sub_comm]
  refine ⟨hkK, ?_⟩
  have hend := abs_sub_le_max_endpoints_of_monotoneOn
    (fun _ _ _ _ hle ↦ leftSampleCount_mono D I a hle) kBar (hK hkK)
  rw [regionLowerBound_apply] at hgap
  omega

end SplitOptimalLossGapSet

section SplitOptimalLossReduction

variable {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)

/-- Safe candidate reduction for exact split loss: for $d \ge 1$ and $U \le V_d(I, a, \bar{k})$,
every candidate $k$ in `reductionSet` satisfies $U \le V_d(I, a, k)$. -/
theorem le_splitOptimalLoss_of_mem_reductionSet {d : ℕ} (I : Finset (Fin n)) (a : Fin p)
    (K : Finset ℕ) {kBar U : ℕ} (hd : 1 ≤ d) (hU : U ≤ splitOptimalLoss D d I a kBar) {k : ℕ}
    (hk : k ∈ reductionSet (leftSampleCount D I a) K kBar
      (reductionRadius (splitOptimalLoss D d I a kBar) U)) :
    U ≤ splitOptimalLoss D d I a k :=
  le_of_mem_reductionSet_of_lipschitz
    (fun k' _ ↦ abs_splitOptimalLoss_sub_le D I a kBar k' hd) hU hk

/-- Global-optimum preservation under candidate reduction: for $d \ge 1$ and incumbent
$U \le V_d(I, a, \bar{k})$, removing $\Delta$ from $K$ while retaining $U$ leaves the minimum
objective value unchanged. -/
theorem inf_sdiff_reductionSet_preserve_optimum {d : ℕ} (I : Finset (Fin n)) (a : Fin p)
    (K : Finset ℕ) {kBar U : ℕ} (hd : 1 ≤ d) (hU : U ≤ splitOptimalLoss D d I a kBar) :
    (insert U ((K \ reductionSet (leftSampleCount D I a) K kBar
        (reductionRadius (splitOptimalLoss D d I a kBar) U)).image
          (splitOptimalLoss D d I a))).min' (Finset.insert_nonempty _ _) =
      (insert U (K.image (splitOptimalLoss D d I a))).min' (Finset.insert_nonempty _ _) :=
  min'_insert_image_sdiff_reductionSet_of_lipschitz
    (fun k' _ ↦ abs_splitOptimalLoss_sub_le D I a kBar k' hd) hU

/-- Validity of the interval lower bound $LB$ for exact split loss: for $d \ge 1$ and every
$k \in [l, m]$, $LB \le V_d(I, a, k)$. -/
theorem regionLowerBound_le_splitOptimalLoss {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (hd : 1 ≤ d)
    (kBar l m : ℕ) {k : ℕ} (hk : k ∈ Finset.Icc l m) :
    regionLowerBound (leftSampleCount D I a) (splitOptimalLoss D d I a) kBar l m ≤
      (splitOptimalLoss D d I a k : ℤ) :=
  regionLowerBound_le_of_monotone_of_lipschitz
    (fun _ _ _ _ hle ↦ leftSampleCount_mono D I a hle) kBar
    (fun k' _ ↦ abs_splitOptimalLoss_sub_le D I a kBar k' hd) hk

/-- Safe region pruning under nonpositive optimality gap $U - LB \le 0$: for $d \ge 1$ and
$K \subseteq [l, m]$, every candidate $k \in K$ satisfies $U \le V_d(I, a, k)$. -/
theorem le_splitOptimalLoss_of_sub_regionLowerBound_nonpos {d : ℕ} (I : Finset (Fin n))
    (a : Fin p) {K : Finset ℕ} {kBar l m U : ℕ} (hd : 1 ≤ d) (hK : K ⊆ Finset.Icc l m)
    (hgap : (U : ℤ) -
      regionLowerBound (leftSampleCount D I a) (splitOptimalLoss D d I a) kBar l m ≤ 0)
    {k : ℕ} (hkK : k ∈ K) :
    U ≤ splitOptimalLoss D d I a k := by
  have hlb := regionLowerBound_le_splitOptimalLoss D I a hd kBar l m (hK hkK)
  omega

end SplitOptimalLossReduction

/-! ### Midpoint Branching, Interval Order-Convexity, and Bisection Termination -/

/-- Upper-median interval midpoint $\bar{k} = \lceil (l + m) / 2 \rceil = \lfloor (l + m + 1) / 2
\rfloor$. -/
def midpointIndex (l m : ℕ) : ℕ := (l + m + 1) / 2

lemma midpointIndex_def : midpointIndex = fun l m ↦ (l + m + 1) / 2 := by rfl

@[simp] lemma midpointIndex_apply (l m : ℕ) : midpointIndex l m = (l + m + 1) / 2 := by rfl

/-- For $l \le m$, the midpoint $\lceil (l + m) / 2 \rceil$ satisfies $l \le \bar{k} \le m$. -/
theorem midpointIndex_bounds {l m : ℕ} (hlm : l ≤ m) :
    l ≤ midpointIndex l m ∧ midpointIndex l m ≤ m := by
  rw [midpointIndex_apply]; omega

lemma midpointIndex_mem_Icc {l m : ℕ} (hlm : l ≤ m) : midpointIndex l m ∈ Finset.Icc l m :=
  Finset.mem_Icc.mpr (midpointIndex_bounds hlm)

/-- Median element of any nonempty finite candidate set $K \subseteq \mathbb{N}$ at sorted index
$\lfloor |K| / 2 \rfloor$, coinciding with `midpointIndex l m` when $K = [l, m]$. -/
def selectMidpoint (K : Finset ℕ) (hne : K.Nonempty) : ℕ :=
  (K.sort (· ≤ ·))[K.card / 2]'(by
    rw [Finset.length_sort]
    exact Nat.div_lt_self hne.card_pos (by omega))

lemma selectMidpoint_def (K : Finset ℕ) (hne : K.Nonempty) :
    selectMidpoint K hne = (K.sort (· ≤ ·))[K.card / 2]'(by
      rw [Finset.length_sort]
      exact Nat.div_lt_self hne.card_pos (by omega)) := by rfl

/-- `selectMidpoint K hne` always belongs to the candidate set $K$. -/
theorem selectMidpoint_mem (K : Finset ℕ) (hne : K.Nonempty) : selectMidpoint K hne ∈ K := by
  rw [← Finset.mem_sort (r := (· ≤ ·)), selectMidpoint_def]
  exact List.getElem_mem _

private lemma sortedLT_getElem_le_of_le {s : List ℕ} (hs : s.SortedLT) {i j : ℕ}
    (hi : i < s.length) (hj : j < s.length) (hij : i ≤ j) : s[i] ≤ s[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hs.getElem_lt_getElem_of_lt hlt).le

private lemma sort_Icc_getElem_ge (l m : ℕ) :
    ∀ (i : ℕ) (hi : i < ((Finset.Icc l m).sort (· ≤ ·)).length),
      l + i ≤ ((Finset.Icc l m).sort (· ≤ ·))[i]'hi
  | 0, hi => by
    have hmem : ((Finset.Icc l m).sort (· ≤ ·))[0]'hi ∈ Finset.Icc l m := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
    exact (Finset.mem_Icc.mp hmem).1
  | i + 1, hi => by
    have hi' : i < ((Finset.Icc l m).sort (· ≤ ·)).length := Nat.lt_of_succ_lt hi
    have hih := sort_Icc_getElem_ge l m i hi'
    have hlt : ((Finset.Icc l m).sort (· ≤ ·))[i]'hi' <
        ((Finset.Icc l m).sort (· ≤ ·))[i + 1]'hi :=
      (Finset.sortedLT_sort (Finset.Icc l m)).getElem_lt_getElem_of_lt (by omega)
    omega

private lemma sortedLT_add_le_getElem {s : List ℕ} (hs : s.SortedLT) (i : ℕ) :
    ∀ (d : ℕ) (hid : i + d < s.length), s[i]'(by omega) + d ≤ s[i + d]'hid
  | 0, _ => by simp
  | d + 1, hid => by
    have hid' : i + d < s.length := by omega
    have hih := sortedLT_add_le_getElem hs i d hid'
    have h1 : s[i + d]'hid' < s[i + (d + 1)]'hid :=
      hs.getElem_lt_getElem_of_lt (by omega)
    omega

private lemma sort_Icc_getElem {l m : ℕ} (hlm : l ≤ m) (i : ℕ)
    (hi : i < ((Finset.Icc l m).sort (· ≤ ·)).length) :
    ((Finset.Icc l m).sort (· ≤ ·))[i]'hi = l + i := by
  have hlen : ((Finset.Icc l m).sort (· ≤ ·)).length = m + 1 - l := by
    rw [Finset.length_sort, Nat.card_Icc]
  have hlo := sort_Icc_getElem_ge l m i hi
  have hid : i + (m - l - i) < ((Finset.Icc l m).sort (· ≤ ·)).length := by omega
  have hstep := sortedLT_add_le_getElem (Finset.sortedLT_sort (Finset.Icc l m)) i (m - l - i) hid
  have hmem_last : ((Finset.Icc l m).sort (· ≤ ·))[i + (m - l - i)]'hid ∈ Finset.Icc l m := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
  have hhi := (Finset.mem_Icc.mp hmem_last).2
  omega

/-- On any nonempty contiguous interval $[l, m]$ ($l \le m$), `selectMidpoint` equals
`midpointIndex l m`. -/
theorem selectMidpoint_Icc {l m : ℕ} (hlm : l ≤ m) :
    selectMidpoint (Finset.Icc l m) (Finset.nonempty_Icc.mpr hlm) = midpointIndex l m := by
  rw [selectMidpoint_def, sort_Icc_getElem hlm, Nat.card_Icc, midpointIndex_apply]
  omega

/-- Left branched candidate region $\mathcal{K}_L = \{k \in K \setminus \Delta \mid k < \bar{k}\}$
after midpoint reduction. -/
def branchLeftRegion (K Δ : Finset ℕ) (kBar : ℕ) : Finset ℕ := (K \ Δ).filter (· < kBar)

lemma branchLeftRegion_def (K Δ : Finset ℕ) (kBar : ℕ) :
    branchLeftRegion K Δ kBar = (K \ Δ).filter (· < kBar) := by rfl

@[simp] lemma mem_branchLeftRegion_iff {K Δ : Finset ℕ} {kBar k : ℕ} :
    k ∈ branchLeftRegion K Δ kBar ↔ k ∈ K ∧ k ∉ Δ ∧ k < kBar := by
  rw [branchLeftRegion_def, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

/-- Right branched candidate region $\mathcal{K}_R = \{k \in K \setminus \Delta \mid \bar{k} < k\}$
after midpoint reduction. -/
def branchRightRegion (K Δ : Finset ℕ) (kBar : ℕ) : Finset ℕ := (K \ Δ).filter (kBar < ·)

lemma branchRightRegion_def (K Δ : Finset ℕ) (kBar : ℕ) :
    branchRightRegion K Δ kBar = (K \ Δ).filter (kBar < ·) := by rfl

@[simp] lemma mem_branchRightRegion_iff {K Δ : Finset ℕ} {kBar k : ℕ} :
    k ∈ branchRightRegion K Δ kBar ↔ k ∈ K ∧ k ∉ Δ ∧ kBar < k := by
  rw [branchRightRegion_def, Finset.mem_filter, Finset.mem_sdiff, and_assoc]

lemma branchLeftRegion_subset_sdiff (K Δ : Finset ℕ) (kBar : ℕ) :
    branchLeftRegion K Δ kBar ⊆ K \ Δ := by
  rw [branchLeftRegion_def]; exact Finset.filter_subset _ _

lemma branchRightRegion_subset_sdiff (K Δ : Finset ℕ) (kBar : ℕ) :
    branchRightRegion K Δ kBar ⊆ K \ Δ := by
  rw [branchRightRegion_def]; exact Finset.filter_subset _ _

lemma branchLeftRegion_subset (K Δ : Finset ℕ) (kBar : ℕ) : branchLeftRegion K Δ kBar ⊆ K :=
  (branchLeftRegion_subset_sdiff K Δ kBar).trans Finset.sdiff_subset

lemma branchRightRegion_subset (K Δ : Finset ℕ) (kBar : ℕ) : branchRightRegion K Δ kBar ⊆ K :=
  (branchRightRegion_subset_sdiff K Δ kBar).trans Finset.sdiff_subset

/-- `branchLeftRegion` and `branchRightRegion` are disjoint for every pivot $\bar{k}$. -/
theorem disjoint_branchLeftRegion_branchRightRegion (K Δ : Finset ℕ) (kBar : ℕ) :
    Disjoint (branchLeftRegion K Δ kBar) (branchRightRegion K Δ kBar) := by
  rw [Finset.disjoint_left]
  intro k hkL hkR
  have hL := (mem_branchLeftRegion_iff.mp hkL).2.2
  have hR := (mem_branchRightRegion_iff.mp hkR).2.2
  omega

lemma branchLeftRegion_union_branchRightRegion_eq_erase (K Δ : Finset ℕ) (kBar : ℕ) :
    branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar = (K \ Δ).erase kBar := by
  ext k
  simp only [Finset.mem_union, mem_branchLeftRegion_iff, mem_branchRightRegion_iff,
    Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro (⟨hkK, hkΔ, hlt⟩ | ⟨hkK, hkΔ, hgt⟩) <;> exact ⟨by omega, hkK, hkΔ⟩
  · rintro ⟨hne, hkK, hkΔ⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hkK, hkΔ, hlt⟩
    · exact Or.inr ⟨hkK, hkΔ, hgt⟩

/-- Whenever $\bar{k} \in \Delta$, the left and right branched regions partition $K \setminus
\Delta$. -/
theorem branchLeftRegion_union_branchRightRegion {K Δ : Finset ℕ} {kBar : ℕ} (hkBar : kBar ∈ Δ) :
    branchLeftRegion K Δ kBar ∪ branchRightRegion K Δ kBar = K \ Δ := by
  rw [branchLeftRegion_union_branchRightRegion_eq_erase, Finset.erase_eq_of_notMem]
  simp [hkBar]

/-- Strict cardinality decrease under pivot branching: whenever $\bar{k} \in K$, the combined size
of the left and right child regions is strictly less than $|K|$. -/
theorem card_branchLeftRegion_add_card_branchRightRegion_lt {K : Finset ℕ} (Δ : Finset ℕ)
    {kBar : ℕ} (hkBar : kBar ∈ K) :
    (branchLeftRegion K Δ kBar).card + (branchRightRegion K Δ kBar).card < K.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_branchLeftRegion_branchRightRegion K Δ kBar),
    branchLeftRegion_union_branchRightRegion_eq_erase]
  have hsub : (K \ Δ).erase kBar ⊆ K.erase kBar :=
    Finset.erase_subset_erase kBar Finset.sdiff_subset
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hkBar)

lemma card_branchLeftRegion_lt {K : Finset ℕ} (Δ : Finset ℕ) {kBar : ℕ} (hkBar : kBar ∈ K) :
    (branchLeftRegion K Δ kBar).card < K.card := by
  have h := card_branchLeftRegion_add_card_branchRightRegion_lt Δ hkBar; omega

lemma card_branchRightRegion_lt {K : Finset ℕ} (Δ : Finset ℕ) {kBar : ℕ} (hkBar : kBar ∈ K) :
    (branchRightRegion K Δ kBar).card < K.card := by
  have h := card_branchLeftRegion_add_card_branchRightRegion_lt Δ hkBar; omega

/-- Combined reduce-and-branch optimum preservation under a $\zeta$-Lipschitz objective: for
$\bar{k} \in K$ and $U \le f(\bar{k})$, replacing $K$ by $\mathcal{K}_L \cup \mathcal{K}_R$ while
retaining $U$ preserves `min'`. -/
theorem min'_insert_image_branch_union_of_lipschitz {ζ f : ℕ → ℕ} {K : Finset ℕ} {kBar U : ℕ}
    (hkBar : kBar ∈ K)
    (hlip : ∀ k ∈ K, |(f kBar : ℤ) - (f k : ℤ)| ≤ |(ζ kBar : ℤ) - (ζ k : ℤ)|)
    (hU : U ≤ f kBar) :
    (insert U ((branchLeftRegion K (reductionSet ζ K kBar (reductionRadius (f kBar) U)) kBar ∪
        branchRightRegion K (reductionSet ζ K kBar (reductionRadius (f kBar) U)) kBar).image
          f)).min' (Finset.insert_nonempty _ _) =
      (insert U (K.image f)).min' (Finset.insert_nonempty _ _) := by
  rw [branchLeftRegion_union_branchRightRegion (mem_reductionSet_self hkBar _)]
  exact min'_insert_image_sdiff_reductionSet_of_lipschitz hlip hU

/-- Combined reduce-and-branch optimum preservation for exact split loss $V_d(I, a, k)$ ($d \ge 1$)
at any pivot $\bar{k} \in K$ with $U \le V_d(I, a, \bar{k})$. -/
theorem inf_branch_union_preserve_optimum {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y]
    [DecidableEq Y] (D : Dataset n p Y) {d : ℕ} (I : Finset (Fin n)) (a : Fin p) {K : Finset ℕ}
    {kBar U : ℕ} (hd : 1 ≤ d) (hkBar : kBar ∈ K) (hU : U ≤ splitOptimalLoss D d I a kBar) :
    (insert U ((branchLeftRegion K
          (reductionSet (leftSampleCount D I a) K kBar
            (reductionRadius (splitOptimalLoss D d I a kBar) U)) kBar ∪
        branchRightRegion K
          (reductionSet (leftSampleCount D I a) K kBar
            (reductionRadius (splitOptimalLoss D d I a kBar) U)) kBar).image
          (splitOptimalLoss D d I a))).min' (Finset.insert_nonempty _ _) =
      (insert U (K.image (splitOptimalLoss D d I a))).min' (Finset.insert_nonempty _ _) :=
  min'_insert_image_branch_union_of_lipschitz hkBar
    (fun k' _ ↦ abs_splitOptimalLoss_sub_le D I a kBar k' hd) hU

/-- Contiguous-interval invariance on the left branch: if $\zeta$ is monotone on $[l, m]$ and
$\bar{k} \in [l, m]$, then `branchLeftRegion` after `reductionSet` is again a contiguous interval
$[l', m']$. -/
theorem branchLeftRegion_reductionSet_eq_Icc {ζ : ℕ → ℕ} {l m kBar : ℕ}
    (hmono : MonotoneOn ζ (Finset.Icc l m : Set ℕ)) (hkBar : kBar ∈ Finset.Icc l m) (δ : ℕ) :
    ∃ l' m' : ℕ,
      branchLeftRegion (Finset.Icc l m) (reductionSet ζ (Finset.Icc l m) kBar δ) kBar =
        Finset.Icc l' m' := by
  set K := Finset.Icc l m
  set Δ := reductionSet ζ K kBar δ
  set KL := branchLeftRegion K Δ kBar
  rcases KL.eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 0, by simp [hemp]⟩
  · refine ⟨l, KL.max' hne, ?_⟩
    ext k
    simp only [Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨(Finset.mem_Icc.mp (branchLeftRegion_subset K Δ kBar hk)).1,
      Finset.le_max' KL k hk⟩, fun ⟨hlk, hkm'⟩ ↦ ?_⟩
    have hm'_mem : KL.max' hne ∈ KL := Finset.max'_mem KL hne
    obtain ⟨hm'K, hm'notΔ, hm'lt⟩ := mem_branchLeftRegion_iff.mp hm'_mem
    have hkBar_le_m : kBar ≤ m := (Finset.mem_Icc.mp hkBar).2
    have hkK : k ∈ K := Finset.mem_Icc.mpr ⟨hlk, by omega⟩
    have hζ_k_m' : ζ k ≤ ζ (KL.max' hne) :=
      hmono (Finset.mem_coe.mpr hkK) (Finset.mem_coe.mpr hm'K) hkm'
    have hζ_m'_bar : ζ (KL.max' hne) ≤ ζ kBar :=
      hmono (Finset.mem_coe.mpr hm'K) (Finset.mem_coe.mpr hkBar) hm'lt.le
    have hgt : (δ : ℤ) < |(ζ (KL.max' hne) : ℤ) - (ζ kBar : ℤ)| :=
      not_le.mp fun h ↦ hm'notΔ (mem_reductionSet_iff.mpr ⟨hm'K, h⟩)
    rw [abs_of_nonpos (by omega)] at hgt
    refine mem_branchLeftRegion_iff.mpr ⟨hkK, fun hkΔ ↦ ?_, by omega⟩
    have habs := (mem_reductionSet_iff.mp hkΔ).2
    rw [abs_of_nonpos (by omega)] at habs
    omega

/-- Contiguous-interval invariance on the right branch: if $\zeta$ is monotone on $[l, m]$ and
$\bar{k} \in [l, m]$, then `branchRightRegion` after `reductionSet` is again a contiguous interval
$[l', m']$. -/
theorem branchRightRegion_reductionSet_eq_Icc {ζ : ℕ → ℕ} {l m kBar : ℕ}
    (hmono : MonotoneOn ζ (Finset.Icc l m : Set ℕ)) (hkBar : kBar ∈ Finset.Icc l m) (δ : ℕ) :
    ∃ l' m' : ℕ,
      branchRightRegion (Finset.Icc l m) (reductionSet ζ (Finset.Icc l m) kBar δ) kBar =
        Finset.Icc l' m' := by
  set K := Finset.Icc l m
  set Δ := reductionSet ζ K kBar δ
  set KR := branchRightRegion K Δ kBar
  rcases KR.eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 0, by simp [hemp]⟩
  · refine ⟨KR.min' hne, m, ?_⟩
    ext k
    simp only [Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨Finset.min'_le KR k hk,
      (Finset.mem_Icc.mp (branchRightRegion_subset K Δ kBar hk)).2⟩, fun ⟨hl'k, hkm⟩ ↦ ?_⟩
    have hl'_mem : KR.min' hne ∈ KR := Finset.min'_mem KR hne
    obtain ⟨hl'K, hl'notΔ, hl'gt⟩ := mem_branchRightRegion_iff.mp hl'_mem
    have hl_le_kBar : l ≤ kBar := (Finset.mem_Icc.mp hkBar).1
    have hkK : k ∈ K := Finset.mem_Icc.mpr ⟨by omega, hkm⟩
    have hζ_bar_l' : ζ kBar ≤ ζ (KR.min' hne) :=
      hmono (Finset.mem_coe.mpr hkBar) (Finset.mem_coe.mpr hl'K) hl'gt.le
    have hζ_l'_k : ζ (KR.min' hne) ≤ ζ k :=
      hmono (Finset.mem_coe.mpr hl'K) (Finset.mem_coe.mpr hkK) hl'k
    have hgt : (δ : ℤ) < |(ζ (KR.min' hne) : ℤ) - (ζ kBar : ℤ)| :=
      not_le.mp fun h ↦ hl'notΔ (mem_reductionSet_iff.mpr ⟨hl'K, h⟩)
    rw [abs_of_nonneg (by omega)] at hgt
    refine mem_branchRightRegion_iff.mpr ⟨hkK, fun hkΔ ↦ ?_, by omega⟩
    have habs := (mem_reductionSet_iff.mp hkΔ).2
    rw [abs_of_nonneg (by omega)] at habs
    omega

/-- Single-step midpoint bisection bound on the left child of an interval $[l, m]$:
$|\mathcal{K}_L| \le \lfloor |[l, m]| / 2 \rfloor$. -/
theorem card_branchLeftRegion_midpointIndex_le (l m : ℕ) (Δ : Finset ℕ) :
    (branchLeftRegion (Finset.Icc l m) Δ (midpointIndex l m)).card ≤ (Finset.Icc l m).card / 2 := by
  by_cases hlm : l ≤ m
  · have hsub : branchLeftRegion (Finset.Icc l m) Δ (midpointIndex l m) ⊆
        Finset.Ico l (midpointIndex l m) := by
      intro k hk
      obtain ⟨hkIcc, _, hklt⟩ := mem_branchLeftRegion_iff.mp hk
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hkIcc).1, hklt⟩
    calc (branchLeftRegion (Finset.Icc l m) Δ (midpointIndex l m)).card
        ≤ (Finset.Ico l (midpointIndex l m)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc l m).card / 2 := by
          rw [Nat.card_Ico, Nat.card_Icc, midpointIndex_apply]; omega
  · have hemp : Finset.Icc l m = ∅ := Finset.Icc_eq_empty hlm
    simp [hemp, branchLeftRegion_def]

/-- Single-step midpoint bisection bound on the right child of an interval $[l, m]$:
$|\mathcal{K}_R| \le \lfloor |[l, m]| / 2 \rfloor$. -/
theorem card_branchRightRegion_midpointIndex_le (l m : ℕ) (Δ : Finset ℕ) :
    (branchRightRegion (Finset.Icc l m) Δ (midpointIndex l m)).card ≤
      (Finset.Icc l m).card / 2 := by
  by_cases hlm : l ≤ m
  · have hsub : branchRightRegion (Finset.Icc l m) Δ (midpointIndex l m) ⊆
        Finset.Ioc (midpointIndex l m) m := by
      intro k hk
      obtain ⟨hkIcc, _, hkgt⟩ := mem_branchRightRegion_iff.mp hk
      exact Finset.mem_Ioc.mpr ⟨hkgt, (Finset.mem_Icc.mp hkIcc).2⟩
    calc (branchRightRegion (Finset.Icc l m) Δ (midpointIndex l m)).card
        ≤ (Finset.Ioc (midpointIndex l m) m).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc l m).card / 2 := by
          rw [Nat.card_Ioc, Nat.card_Icc, midpointIndex_apply]; omega
  · have hemp : Finset.Icc l m = ∅ := Finset.Icc_eq_empty hlm
    simp [hemp, branchRightRegion_def]

/-- Single-step median bisection bound on the left child of any nonempty finite set $K$:
$|\mathcal{K}_L| \le \lfloor |K| / 2 \rfloor$. -/
theorem card_branchLeftRegion_selectMidpoint_le (K : Finset ℕ) (hne : K.Nonempty)
    (Δ : Finset ℕ) :
    (branchLeftRegion K Δ (selectMidpoint K hne)).card ≤ K.card / 2 := by
  set s := K.sort (· ≤ ·)
  have hlen : s.length = K.card := Finset.length_sort _
  have hs : s.SortedLT := Finset.sortedLT_sort K
  let f : ℕ → ℕ := fun idx ↦ if h : idx < s.length then s[idx] else 0
  have hsub : branchLeftRegion K Δ (selectMidpoint K hne) ⊆
      (Finset.range (K.card / 2)).image f := by
    intro k hk
    obtain ⟨hkK, _, hklt⟩ := mem_branchLeftRegion_iff.mp hk
    have hks : k ∈ s := (Finset.mem_sort (r := (· ≤ ·))).mpr hkK
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hks
    have hmid : K.card / 2 < s.length := by
      rw [hlen]; exact Nat.div_lt_self hne.card_pos (by omega)
    have hidx_lt : idx < K.card / 2 := by
      by_contra hge
      have hle : s[K.card / 2]'hmid ≤ s[idx]'hidx :=
        sortedLT_getElem_le_of_le hs hmid hidx (Nat.le_of_not_lt hge)
      rw [selectMidpoint_def] at hklt
      exact not_lt_of_ge hle hklt
    exact Finset.mem_image.mpr ⟨idx, Finset.mem_range.mpr hidx_lt, by simp [f, hidx]⟩
  calc (branchLeftRegion K Δ (selectMidpoint K hne)).card
      ≤ ((Finset.range (K.card / 2)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (K.card / 2)).card := Finset.card_image_le
    _ = K.card / 2 := Finset.card_range _

/-- Single-step median bisection bound on the right child of any nonempty finite set $K$:
$|\mathcal{K}_R| \le \lfloor |K| / 2 \rfloor$. -/
theorem card_branchRightRegion_selectMidpoint_le (K : Finset ℕ) (hne : K.Nonempty)
    (Δ : Finset ℕ) :
    (branchRightRegion K Δ (selectMidpoint K hne)).card ≤ K.card / 2 := by
  set s := K.sort (· ≤ ·)
  have hlen : s.length = K.card := Finset.length_sort _
  have hs : s.SortedLT := Finset.sortedLT_sort K
  let f : ℕ → ℕ := fun idx ↦ if h : idx < s.length then s[idx] else 0
  have hsub : branchRightRegion K Δ (selectMidpoint K hne) ⊆
      (Finset.Ico (K.card / 2 + 1) K.card).image f := by
    intro k hk
    obtain ⟨hkK, _, hkgt⟩ := mem_branchRightRegion_iff.mp hk
    have hks : k ∈ s := (Finset.mem_sort (r := (· ≤ ·))).mpr hkK
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hks
    have hmid : K.card / 2 < s.length := by
      rw [hlen]; exact Nat.div_lt_self hne.card_pos (by omega)
    have hidx_gt : K.card / 2 < idx := by
      by_contra hle
      have hge : s[idx]'hidx ≤ s[K.card / 2]'hmid :=
        sortedLT_getElem_le_of_le hs hidx hmid (Nat.le_of_not_lt hle)
      rw [selectMidpoint_def] at hkgt
      exact not_lt_of_ge hge hkgt
    refine Finset.mem_image.mpr ⟨idx, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [f, hidx]
  calc (branchRightRegion K Δ (selectMidpoint K hne)).card
      ≤ ((Finset.Ico (K.card / 2 + 1) K.card).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico (K.card / 2 + 1) K.card).card := Finset.card_image_le
    _ ≤ K.card / 2 := by rw [Nat.card_Ico]; omega

/-- Multi-step midpoint bisection-and-reduction ancestry relation: `BisectionDescendant K₀ j K`
asserts that $K$ arises from $K_0$ via $j$ successive median bisection-and-reduction steps. -/
inductive BisectionDescendant (K₀ : Finset ℕ) : ℕ → Finset ℕ → Prop
  /-- Zero bisection steps leave the initial candidate region $K_0$ unchanged. -/
  | zero : BisectionDescendant K₀ 0 K₀
  /-- One left-branching step after removing any reduced subset $\Delta$. -/
  | left {j : ℕ} {K : Finset ℕ} (h : BisectionDescendant K₀ j K) (hne : K.Nonempty)
      (Δ : Finset ℕ) :
      BisectionDescendant K₀ (j + 1) (branchLeftRegion K Δ (selectMidpoint K hne))
  /-- One right-branching step after removing any reduced subset $\Delta$. -/
  | right {j : ℕ} {K : Finset ℕ} (h : BisectionDescendant K₀ j K) (hne : K.Nonempty)
      (Δ : Finset ℕ) :
      BisectionDescendant K₀ (j + 1) (branchRightRegion K Δ (selectMidpoint K hne))

/-- After $j$ successive midpoint bisections starting from $K_0$, any descendant region $K$ has
cardinality at most $\lfloor |K_0| / 2^j \rfloor$. -/
theorem BisectionDescendant.card_le {K₀ K : Finset ℕ} {j : ℕ}
    (h : BisectionDescendant K₀ j K) : K.card ≤ K₀.card / 2 ^ j := by
  induction h with
  | zero => simp
  | left _ hne Δ ih =>
    calc (branchLeftRegion _ Δ (selectMidpoint _ hne)).card
        ≤ _ / 2 := card_branchLeftRegion_selectMidpoint_le _ hne Δ
      _ ≤ (K₀.card / 2 ^ _) / 2 := Nat.div_le_div_right ih
      _ = K₀.card / 2 ^ (_ + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  | right _ hne Δ ih =>
    calc (branchRightRegion _ Δ (selectMidpoint _ hne)).card
        ≤ _ / 2 := card_branchRightRegion_selectMidpoint_le _ hne Δ
      _ ≤ (K₀.card / 2 ^ _) / 2 := Nat.div_le_div_right ih
      _ = K₀.card / 2 ^ (_ + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]

/-- Logarithmic bisection iteration bound $\max(0, \lceil \log_2((n_a + 1) / (n \varepsilon))
\rceil)$ for large-scale tolerance termination. -/
noncomputable def bisectionTerminationBound (na n : ℕ) (ε : ℝ) : ℕ :=
  (max 0 ⌈Real.log (((na + 1 : ℕ) : ℝ) / ((n : ℝ) * ε)) / Real.log 2⌉).toNat

lemma bisectionTerminationBound_def (na n : ℕ) (ε : ℝ) :
    bisectionTerminationBound na n ε =
      (max 0 ⌈Real.log (((na + 1 : ℕ) : ℝ) / ((n : ℝ) * ε)) / Real.log 2⌉).toNat := by rfl

lemma bisectionTerminationBound_eq_natCeil (na n : ℕ) (ε : ℝ) :
    bisectionTerminationBound na n ε =
      ⌈Real.log (((na + 1 : ℕ) : ℝ) / ((n : ℝ) * ε)) / Real.log 2⌉₊ := by
  rw [bisectionTerminationBound_def, ← Int.ceil_toNat]
  set z := ⌈Real.log (((na + 1 : ℕ) : ℝ) / ((n : ℝ) * ε)) / Real.log 2⌉
  omega

section CandidateBisectionBounds

variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (I : Finset (Fin n)) (a : Fin p)

/-- Any region $K$ generated by $j$ midpoint bisections from $\mathcal{K}^a$ satisfies
$|K| \le \lfloor (n_a + 1) / 2^j \rfloor$. -/
theorem card_le_of_bisectionDescendant_candidateIndices {j : ℕ} {K : Finset ℕ}
    (h : BisectionDescendant (candidateIndices D I a) j K) :
    K.card ≤ (numDistinctValues D I a + 1) / 2 ^ j := by
  simpa [card_candidateIndices] using h.card_le

/-- Real-valued size bound $|K| \le (n_a + 1) / 2^j$ after $j$ midpoint bisections from
$\mathcal{K}^a$. -/
theorem card_real_le_of_bisectionDescendant_candidateIndices {j : ℕ} {K : Finset ℕ}
    (h : BisectionDescendant (candidateIndices D I a) j K) :
    (K.card : ℝ) ≤ ((numDistinctValues D I a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
  have hnat := card_le_of_bisectionDescendant_candidateIndices D I a h
  have hmul : K.card * 2 ^ j ≤ numDistinctValues D I a + 1 :=
    (Nat.le_div_iff_mul_le (by positivity)).mp hnat
  have hreal : (K.card : ℝ) * (2 : ℝ) ^ j ≤ ((numDistinctValues D I a + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmul
  exact (le_div_iff₀ (by positivity)).mpr hreal

/-- Ceiling size bound $|K| \le \lceil (n_a + 1) / 2^j \rceil$ after $j$ midpoint bisections from
$\mathcal{K}^a$. -/
theorem card_le_ceil_of_bisectionDescendant_candidateIndices {j : ℕ} {K : Finset ℕ}
    (h : BisectionDescendant (candidateIndices D I a) j K) :
    K.card ≤ ⌈((numDistinctValues D I a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j⌉₊ :=
  Nat.cast_le (α := ℝ).mp
    ((card_real_le_of_bisectionDescendant_candidateIndices D I a h).trans (Nat.le_ceil _))

/-- Tolerance-termination guarantee: for $n > 0$, $\varepsilon > 0$, and any $j \ge
\max(0, \lceil \log_2((n_a + 1) / (n \varepsilon)) \rceil)$, every $j$-step bisection descendant
$K$ of $\mathcal{K}^a$ satisfies $|K| / n \le \varepsilon$. -/
theorem card_div_le_of_bisectionDescendant (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {j : ℕ}
    (hj : bisectionTerminationBound (numDistinctValues D I a) n ε ≤ j) {K : Finset ℕ}
    (hdesc : BisectionDescendant (candidateIndices D I a) j K) :
    (K.card : ℝ) / (n : ℝ) ≤ ε := by
  rw [bisectionTerminationBound_eq_natCeil] at hj
  set M : ℝ := ((numDistinctValues D I a + 1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnε : 0 < (n : ℝ) * ε := mul_pos hn_real hε
  have hq : 0 < M / ((n : ℝ) * ε) := div_pos hM hnε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_div : Real.log (M / ((n : ℝ) * ε)) / Real.log 2 ≤ (j : ℝ) := Nat.ceil_le.mp hj
  have hlog_le : Real.log (M / ((n : ℝ) * ε)) ≤ Real.log ((2 : ℝ) ^ j) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp hlog_div
  have hpow : M / ((n : ℝ) * ε) ≤ (2 : ℝ) ^ j :=
    (Real.log_le_log_iff hq (by positivity)).mp hlog_le
  have hM_le : M ≤ (2 : ℝ) ^ j * ((n : ℝ) * ε) := (div_le_iff₀ hnε).mp hpow
  have hdiv_le : M / (2 : ℝ) ^ j ≤ (n : ℝ) * ε :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcard : (K.card : ℝ) ≤ (n : ℝ) * ε :=
    (card_real_le_of_bisectionDescendant_candidateIndices D I a hdesc).trans hdiv_le
  exact (div_le_iff₀ hn_real).mpr (by linarith)

end CandidateBisectionBounds

end Papers.arxiv_2609_38194
