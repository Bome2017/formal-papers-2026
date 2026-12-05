module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bon A Koo, Edward Ju,
   "Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular
   tree", arXiv:2607.16971 (v1), https://arxiv.org/abs/2607.16971v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.Examples
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conductance
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conjectures
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.TreeWalk
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_16971.FrozenEnvironment
public import Papers.arxiv_2607_16971.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Frontier Conductance Balance, Branching-Number Law, and Long-Time Phase Asymptotics

Formalization of the frontier escape analysis, branching-number scaling closure, fluctuation
concavity gap, and long-time order-parameter and Binder-cumulant asymptotics from Sections 5, 6,
and 7 (`sec:frontier`, Eqs. (10)–(11), Table 1, Fig. 3, `sec:order`, Fig. 5, and `sec:discussion`)
of Bon A. Koo and Edward Ju, *"Occupation-condensation transition of a sublinearly vertex-reinforced
random walk on regular tree"* (`arXiv:2607.16971v1`), under standard Lean axioms:

1. **Frontier conductance reduction to $\mathrm{RW}_{\lambda_{\mathrm{eff}}}$** (Section 5):
   - `frontierEffectiveBias` ($\lambda_{\mathrm{eff}}(\beta, a, n_p) = 1 + \beta n_p^a$) and
     `IsFrontierVertexConfig` (non-root outermost reinforced vertex whose $b$ children are
     unvisited).
   - Edge conductances `frontierEdgeConductance_child` ($= w_x$), `frontierEdgeConductance_parent`
     ($= w_x \lambda_{\mathrm{eff}}$), conductance ratio
     `frontierEdgeConductance_parent_div_child` ($= \lambda_{\mathrm{eff}}$), and exact equality of
     one-step transition laws with `ProbabilityTheory.biasedTreeWalkKernel` both in the frozen
     environment (`frozenWalkKernel_frontier_eq_biasedTreeWalkKernel`,
     `frozenWalkKernel_geometric_eq_biasedTreeWalkKernel`) and along dynamic VRRW trajectories
     (`sublinearTreeVRRW_frontier_condDistrib`, `sublinearTreeVRRW_beta_zero_eq_biasedTreeWalk`).
2. **Critical frontier visit count $n_*(\beta, a, b)$ and Lyons' criterion** (Section 5, Eq. (10)):
   - `criticalVisitCount β a b = ((b - 1 : ℝ) / β) ^ (1 / a)`.
   - Exact drift-reversal equivalence `frontierEffectiveBias_lt_branching_iff`
     ($\lambda_{\mathrm{eff}} < b \iff n_p < n_*(\beta, a, b)$) and specialization of Lyons'
     branching-number criterion (`isTransient_frontierWalk_iff`, `isRecurrent_frontierWalk_iff`,
     `isTransient_frontierWalk_iff_lt_branchingNumber`).
3. **Branching-number closure $\beta_c(a, b) = (b - 1) / \bar{m}(a)^a$** (Section 5, Eq. (11)):
   - `criticalBeta`, `impliedBackboneScale`, and `rescaledCriticalRatio`, with exact inversion
     identities (`impliedBackboneScale_criticalBeta`, `criticalBeta_impliedBackboneScale`),
     parameter-free $(b - 1)$ collapse (`rescaledCriticalRatio_criticalBeta`,
     `empVariance_rescaledCriticalRatio_eq_zero`), closure as $b \to 1^+$
     (`tendsto_criticalBeta_branching_one_right`), divergence at small-$a$ / positive-threshold
     boundaries (`tendsto_criticalBeta_atTop_of_tendsto_zero`,
     `tendsto_criticalBeta_atTop_of_positive_threshold`), and outward shift of the apparent
     threshold with $b$ (`apparentThreshold_strictMono_branching`).
4. **Microscopic fluctuation gap via strict Jensen inequality** (Section 5):
   - Rigorous proof (`effectiveScale_lt_expectedVisits_of_not_ae_const`) that for $0 < a < 1$ and
     any non-degenerate nonnegative random parent visit count $N_p$, strict concavity of $x \mapsto
     x^a$ forces $\bar{m} = (\mathbb{E}[N_p^a])^{1/a} < \mathbb{E}[N_p]$ and strictly increases
     the critical reinforcement threshold $\frac{b - 1}{\mathbb{E}[N_p^a]} >
     \frac{b - 1}{(\mathbb{E}[N_p])^a}$.
5. **Long-time susceptibility scaling and Binder cumulant asymptotics** (Section 6):
   - Measurability (`measurable_treeCondensateFraction`) and universal bound
     `treeCondensateFraction_le_two`, linear susceptibility growth in non-self-averaging regimes
     (`tendsto_condensateSusceptibility_div_time`, `tendsto_condensateSusceptibility_atTop`),
     convergence $U(t) \to 2 / 3$ in the condensed phase
     (`tendsto_binderCumulant_two_thirds_of_ae_tendsto_const`), and convergence
     $U(t) \to 1 - 1 / (3p)$ in the two-mode coexistence regime
     (`tendsto_binderCumulant_bimodal_of_ae_tendsto`).
6. **Long-time phase dichotomy under canonical open conjectures** (Sections 2, 6, and 7):
   - Equivalence of unbounded range and unbounded depth
     (`tendsto_treeMaxDepth_atTop_iff_tendsto_treeRange_atTop`) and conditional theorems on
     `sublinearTreeVRRW` under `TreeVRRWUnboundedRangeConjecture`,
     `TreeVRRWCondensationConjecture`, and `ChenKozmaUpperIntervalConjecture`.

## Main declarations

- **Frontier conductance & Lyons' criterion**: `frontierEffectiveBias`, `IsFrontierVertexConfig`,
  `frontierWalkKernel_frontier_eq_biasedTreeWalkKernel`, `sublinearTreeVRRW_frontier_condDistrib`,
  `criticalVisitCount`, `isTransient_frontierWalk_iff`, `isRecurrent_frontierWalk_iff`,
  `isTransient_frontierWalk_iff_lt_branchingNumber`.
- **Branching-number closure & Jensen gap**: `criticalBeta`, `impliedBackboneScale`,
  `rescaledCriticalRatio`, `empVariance_rescaledCriticalRatio_eq_zero`,
  `tendsto_criticalBeta_branching_one_right`, `tendsto_criticalBeta_atTop_of_tendsto_zero`,
  `apparentThreshold_strictMono_branching`, `effectiveScale_lt_expectedVisits_of_not_ae_const`.
- **Long-time asymptotics & conditional dichotomy**: `measurable_treeCondensateFraction`,
  `treeCondensateFraction_le_two`, `tendsto_condensateSusceptibility_div_time`,
  `tendsto_binderCumulant_two_thirds_of_ae_tendsto_const`,
  `tendsto_binderCumulant_bimodal_of_ae_tendsto`,
  `subcritical_phase_self_averaging_of_condensationConjecture`,
  `supercritical_condensation_with_unbounded_range`, `chenKozma_upperInterval_contrast_tree`.

## Source correspondence

- `main.tex` (`\label{sec:frontier}`, and `\label{sec:discussion}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder PaperLib ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2607_16971

/-! ### 1. Frontier Conductance Balance and Reduction to `RW_{λ_eff}` -/

section FrontierReduction

/-- Effective backtracking bias `λ_eff(β, a, nParent) = 1 + β * nParent ^ a` exerted by an
immediate ancestor with `nParent` prior visits on an outermost frontier vertex. -/
noncomputable def frontierEffectiveBias (β a : ℝ) (nParent : ℕ) : ℝ :=
  1 + β * (nParent : ℝ) ^ a

/-- Definitional expansion of `frontierEffectiveBias`. -/
theorem frontierEffectiveBias_def (β a : ℝ) (nParent : ℕ) :
    frontierEffectiveBias β a nParent = 1 + β * (nParent : ℝ) ^ a := rfl

/-- `frontierEffectiveBias β a nParent` coincides with `frozenVertexWeight β a nParent`. -/
theorem frontierEffectiveBias_eq_frozenVertexWeight (β a : ℝ) (nParent : ℕ) :
    frontierEffectiveBias β a nParent = frozenVertexWeight β a nParent := rfl

/-- `frontierEffectiveBias β a nParent` coincides with `sublinearWeight β a nParent`. -/
theorem frontierEffectiveBias_eq_sublinearWeight (β a : ℝ) (nParent : ℕ) :
    frontierEffectiveBias β a nParent = sublinearWeight β a nParent := rfl

/-- Whenever `0 ≤ β`, `1 ≤ frontierEffectiveBias β a nParent`. -/
theorem one_le_frontierEffectiveBias {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (nParent : ℕ) :
    1 ≤ frontierEffectiveBias β a nParent :=
  le_add_of_nonneg_right (mul_nonneg hβ (Real.rpow_nonneg (Nat.cast_nonneg nParent) a))

/-- Whenever `0 ≤ β`, `frontierEffectiveBias β a nParent` is strictly positive. -/
theorem frontierEffectiveBias_pos {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (nParent : ℕ) :
    0 < frontierEffectiveBias β a nParent :=
  lt_of_lt_of_le zero_lt_one (one_le_frontierEffectiveBias hβ a nParent)

/-- At `β = 0`, `frontierEffectiveBias 0 a nParent = 1`. -/
@[simp, grind =]
theorem frontierEffectiveBias_beta_zero (a : ℝ) (nParent : ℕ) :
    frontierEffectiveBias 0 a nParent = 1 := by
  rw [frontierEffectiveBias_def, zero_mul, add_zero]

/-- Predicate characterizing an outermost reinforced frontier vertex `x` under visit configuration
`n : TreeVertex b → ℕ`: `x ≠ treeRoot b` and all `b` children `x.snoc k.1 k.2` have `0` visits. -/
def IsFrontierVertexConfig {b : ℕ} (n : TreeVertex b → ℕ) (x : TreeVertex b) : Prop :=
  x ≠ treeRoot b ∧ ∀ k : Fin b, n (x.snoc k.1 k.2) = 0

/-- Definitional expansion of `IsFrontierVertexConfig`. -/
theorem isFrontierVertexConfig_def {b : ℕ} (n : TreeVertex b → ℕ) (x : TreeVertex b) :
    IsFrontierVertexConfig n x ↔ x ≠ treeRoot b ∧ ∀ k : Fin b, n (x.snoc k.1 k.2) = 0 :=
  Iff.rfl

private lemma rootedTree_adj_snoc {b : ℕ} (x : TreeVertex b) (k : Fin b) :
    (rootedTree b).Adj x (x.snoc k.1 k.2) := by
  rw [rootedTree_def, SimpleGraph.homogeneousTree_def, SimpleGraph.sphericallySymmetricTree_adj]
  exact Or.inl ⟨k.1, k.2, rfl⟩

private lemma rootedTree_adj_parent {b : ℕ} {x : TreeVertex b} (hx : x ≠ treeRoot b) :
    (rootedTree b).Adj x x.parent :=
  rootedTree_adj_iff_parent.mpr (Or.inr ⟨hx, rfl⟩)

/-- Decomposition of neighbor sums on `rootedTree b` at any non-root vertex `x` into the parent
term and the sum over its `b` children. -/
theorem sum_neighborFinset_rootedTree_of_ne_root {b : ℕ} {M : Type*} [AddCommMonoid M]
    {x : TreeVertex b} (hx : x ≠ treeRoot b) (f : TreeVertex b → M) :
    ∑ u ∈ (rootedTree b).neighborFinset x, f u = f x.parent + ∑ k : Fin b, f (x.snoc k.1 k.2) := by
  let child : Fin b → TreeVertex b := fun k ↦ x.snoc k.1 k.2
  have hchild_inj : Function.Injective child := fun k₁ k₂ h ↦ by
    have hval := congrArg Subtype.val h
    simp only [child, SimpleGraph.SphericallySymmetricVertex.snoc_val,
      List.append_cancel_left_eq, List.cons.injEq, and_true] at hval
    exact Fin.ext hval
  have hnb : (rootedTree b).neighborFinset x = insert x.parent (Finset.univ.image child) := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
      Finset.mem_univ, true_and, child]
    rw [rootedTree_adj_iff_parent]
    refine ⟨?_, ?_⟩
    · rintro (⟨hu, hpar⟩ | ⟨_, hpar⟩)
      · obtain ⟨k, hk, hvu⟩ := (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff
          (deg := fun _ : ℕ ↦ b)).mpr ⟨hu, hpar⟩
        exact Or.inr ⟨⟨k, hk⟩, hvu.symm⟩
      · exact Or.inl hpar.symm
    · rintro (rfl | ⟨k, rfl⟩)
      · exact Or.inr ⟨hx, rfl⟩
      · refine Or.inl ⟨fun hroot ↦ ?_, SimpleGraph.SphericallySymmetricVertex.parent_snoc x k.1 k.2⟩
        have hlen := congrArg vertexDepth hroot
        rw [vertexDepth_root, vertexDepth_snoc] at hlen
        omega
  have hnotMem : x.parent ∉ Finset.univ.image child := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, child, not_exists]
    intro k h
    have hlen := congrArg vertexDepth h
    rw [vertexDepth_snoc, vertexDepth_def, vertexDepth_def,
      SimpleGraph.SphericallySymmetricVertex.parent_val, List.length_dropLast] at hlen
    have hpos : 0 < x.1.length := List.length_pos_of_ne_nil fun hnil ↦ hx (Subtype.ext hnil)
    omega
  rw [hnb, Finset.sum_insert hnotMem, Finset.sum_image fun k₁ _ k₂ _ h ↦ hchild_inj h]

/-- Along any child edge `(x, x.snoc k)` at an outermost frontier vertex `x` (`a ≠ 0`), the
frozen-environment edge conductance `c_{x, u}` equals `w x`. -/
theorem frontierEdgeConductance_child {b : ℕ} {β a : ℝ} (ha : a ≠ 0)
    {n : TreeVertex b → ℕ} {x : TreeVertex b} (hfront : IsFrontierVertexConfig n x) (k : Fin b) :
    frozenEdgeConductance (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v))
        x (x.snoc k.1 k.2) =
      frozenVertexWeight β a (n x) := by
  rw [frozenEdgeConductance_of_adj _ (rootedTree_adj_snoc x k), hfront.2 k,
    frozenVertexWeight_zero β ha, mul_one]

/-- Along the parent edge `(x, x.parent)` at an outermost frontier vertex `x`, the
frozen-environment edge conductance `c_{x, x.parent}` equals
`w x * frontierEffectiveBias β a (n x.parent)`. -/
theorem frontierEdgeConductance_parent {b : ℕ} (β a : ℝ) {n : TreeVertex b → ℕ}
    {x : TreeVertex b} (hfront : IsFrontierVertexConfig n x) :
    frozenEdgeConductance (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v)) x x.parent =
      frozenVertexWeight β a (n x) * frontierEffectiveBias β a (n x.parent) := by
  rw [frozenEdgeConductance_of_adj _ (rootedTree_adj_parent hfront.1),
    frontierEffectiveBias_eq_frozenVertexWeight]

/-- At any outermost frontier vertex `x` (`0 ≤ β`, `a ≠ 0`), the ratio of parent conductance to
child conductance equals `frontierEffectiveBias β a (n x.parent)`. -/
theorem frontierEdgeConductance_parent_div_child {b : ℕ} {β a : ℝ} (hβ : 0 ≤ β) (ha : a ≠ 0)
    {n : TreeVertex b → ℕ} {x : TreeVertex b} (hfront : IsFrontierVertexConfig n x) (k : Fin b) :
    frozenEdgeConductance (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v)) x x.parent /
        frozenEdgeConductance (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v))
          x (x.snoc k.1 k.2) =
      frontierEffectiveBias β a (n x.parent) := by
  rw [frontierEdgeConductance_parent β a hfront, frontierEdgeConductance_child ha hfront k,
    mul_div_cancel_left₀ _ (frozenVertexWeight_pos hβ a (n x)).ne']

/-- Local frozen neighbor weight sum `W_x` at an outermost frontier vertex `x` (`a ≠ 0`):
`W_x = b + frontierEffectiveBias β a (n x.parent)`. -/
theorem frozenWeightSum_frontier {b : ℕ} (β : ℝ) {a : ℝ} (ha : a ≠ 0) {n : TreeVertex b → ℕ}
    {x : TreeVertex b} (hfront : IsFrontierVertexConfig n x) :
    frozenWeightSum (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v)) x =
      (b : ℝ) + frontierEffectiveBias β a (n x.parent) := by
  rw [frozenWeightSum_def, ProbabilityTheory.neighborWeightSum_def,
    sum_neighborFinset_rootedTree_of_ne_root hfront.1, frontierEffectiveBias_eq_frozenVertexWeight]
  have hchild : ∀ k : Fin b, frozenVertexWeight β a (n (x.snoc k.1 k.2)) = 1 := fun k ↦ by
    rw [hfront.2 k, frozenVertexWeight_zero β ha]
  simp_rw [hchild, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, add_comm]

/-- **Exact frontier kernel reduction (frozen environment)**: at any outermost frontier vertex `x`
(`1 ≤ b`, `0 ≤ β`, `a ≠ 0`), the one-step transition law of `frozenWalkKernel` at `x` equals the
one-step transition law at `x` of `ProbabilityTheory.biasedTreeWalkKernel` with backtracking bias
`λ_eff = frontierEffectiveBias β a (n x.parent)`. -/
theorem frozenWalkKernel_frontier_eq_biasedTreeWalkKernel {b : ℕ} (hb : 1 ≤ b) {β a : ℝ}
    (hβ : 0 ≤ β) (ha : a ≠ 0) {n : TreeVertex b → ℕ} {x : TreeVertex b}
    (hfront : IsFrontierVertexConfig n x) :
    frozenWalkKernel (rootedTree b) (fun v ↦ frozenVertexWeight β a (n v))
        (fun v ↦ frozenVertexWeight_pos hβ a (n v)) (treeDegree_pos hb) x =
      ProbabilityTheory.biasedTreeWalkKernel b hb (frontierEffectiveBias β a (n x.parent))
        (frontierEffectiveBias_pos hβ a (n x.parent)) x := by
  let w : TreeVertex b → ℝ := fun v ↦ frozenVertexWeight β a (n v)
  have hw : ∀ v, 0 < w v := fun v ↦ frozenVertexWeight_pos hβ a (n v)
  let lam : ℝ := frontierEffectiveBias β a (n x.parent)
  have hlam : 0 < lam := frontierEffectiveBias_pos hβ a (n x.parent)
  have hW : frozenWeightSum (rootedTree b) w x = (b : ℝ) + lam :=
    frozenWeightSum_frontier β ha hfront
  refine Measure.ext_of_singleton fun u ↦ ?_
  by_cases hadj : (rootedTree b).Adj x u
  · rw [frozenWalkKernel_apply_singleton_of_adj w hw (treeDegree_pos hb) hadj, hW]
    rcases rootedTree_adj_iff_parent.mp hadj with ⟨hu_root, hu_par⟩ | ⟨_, hx_par⟩
    · obtain ⟨k, hk, rfl⟩ := (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff
        (deg := fun _ : ℕ ↦ b)).mpr ⟨hu_root, hu_par⟩
      have hw_child : w (x.snoc k hk) = 1 := by
        dsimp only [w]
        rw [hfront.2 ⟨k, hk⟩, frozenVertexWeight_zero β ha]
      rw [hw_child, ProbabilityTheory.biasedTreeWalkKernel_snoc b hb lam hlam hfront.1 k hk]
    · rw [← hx_par]
      change ENNReal.ofReal (w x.parent / ((b : ℝ) + lam)) =
        ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam x {x.parent}
      rw [ProbabilityTheory.biasedTreeWalkKernel_parent b hb lam hlam hfront.1]
      rfl
  · have hnot1 : frozenWalkKernel (rootedTree b) w hw (treeDegree_pos hb) x {u} = 0 := by
      rw [frozenWalkKernel_def]
      exact ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_not_adj w hw
        (treeDegree_pos hb) hadj
    have hnot2 : ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam x {u} = 0 :=
      ProbabilityTheory.biasedTreeWalkKernel_eq_zero_of_not_adj b hb lam hlam hadj
    rw [hnot1, hnot2]

/-- **Exact frontier kernel reduction (dynamic VRRW)**: almost surely under `sublinearTreeVRRW`
(`1 ≤ b`, `0 ≤ β`, `a ≠ 0`), at every time `t` when `y t` is an outermost frontier vertex
(`IsFrontierVertexConfig (treeVisitCount y t) (y t)`), the conditional distribution of `y (t + 1)`
given the trajectory prefix up to time `t` equals `ProbabilityTheory.biasedTreeWalkKernel` with
backtracking bias `frontierEffectiveBias β a (treeVisitCount y t (y t).parent)`. -/
theorem sublinearTreeVRRW_frontier_condDistrib (b : ℕ) (hb : 1 ≤ b) {β a : ℝ} (hβ : 0 ≤ β)
    (ha : a ≠ 0) :
    ∀ᵐ y ∂sublinearTreeVRRW b hb β a hβ, ∀ t : ℕ,
      IsFrontierVertexConfig (treeVisitCount y t) (y t) →
        ProbabilityTheory.condDistrib (fun z : ℕ → TreeVertex b ↦ z (t + 1))
          (frestrictLe t) (sublinearTreeVRRW b hb β a hβ) (frestrictLe t y) =
        ProbabilityTheory.biasedTreeWalkKernel b hb
          (frontierEffectiveBias β a (treeVisitCount y t (y t).parent))
          (frontierEffectiveBias_pos hβ a (treeVisitCount y t (y t).parent)) (y t) := by
  rw [ae_all_iff]
  intro t
  filter_upwards [sublinearTreeVRRW_step_prob b hb β a hβ t] with y hy hfront
  let w : TreeVertex b → ℝ := fun v ↦ sublinearWeight β a (treeVisitCount y t v)
  let lam : ℝ := frontierEffectiveBias β a (treeVisitCount y t (y t).parent)
  have hlam : 0 < lam := frontierEffectiveBias_pos hβ a (treeVisitCount y t (y t).parent)
  have hW : ∑ u' ∈ (rootedTree b).neighborFinset (y t), w u' = (b : ℝ) + lam := by
    have hw_fv : (fun u' ↦ w u') = fun u' ↦ frozenVertexWeight β a (treeVisitCount y t u') := rfl
    rw [hw_fv]
    simpa [frozenWeightSum_def, ProbabilityTheory.neighborWeightSum_def] using
      frozenWeightSum_frontier β ha hfront
  refine Measure.ext_of_singleton fun u ↦ ?_
  rw [hy u]
  by_cases hadj : (rootedTree b).Adj (y t) u
  · rw [ite_eq_left hadj]
    change ENNReal.ofReal (w u / ∑ u' ∈ (rootedTree b).neighborFinset (y t), w u') =
      ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam (y t) {u}
    rw [hW]
    rcases rootedTree_adj_iff_parent.mp hadj with ⟨hu_root, hu_par⟩ | ⟨_, hy_par⟩
    · obtain ⟨k, hk, rfl⟩ := (SimpleGraph.SphericallySymmetricVertex.eq_snoc_parent_iff
        (deg := fun _ : ℕ ↦ b)).mpr ⟨hu_root, hu_par⟩
      have hw_child : w ((y t).snoc k hk) = 1 := by
        dsimp only [w]
        rw [hfront.2 ⟨k, hk⟩, sublinearWeight_zero β ha]
      rw [hw_child, ProbabilityTheory.biasedTreeWalkKernel_snoc b hb lam hlam hfront.1 k hk]
    · rw [← hy_par]
      have hw_par : w (y t).parent = lam := rfl
      rw [hw_par, ProbabilityTheory.biasedTreeWalkKernel_parent b hb lam hlam hfront.1]
  · rw [ite_eq_right hadj,
      ProbabilityTheory.biasedTreeWalkKernel_eq_zero_of_not_adj b hb lam hlam hadj]

/-- **Global geometric-profile conductance correspondence**: if a frozen vertex weight profile has
exponential depth decay `w v = c * lam ^ (-(vertexDepth v : ℝ) / 2)` (`c > 0`, `lam > 0`), then
the global frozen-environment transition kernel `frozenWalkKernel (rootedTree b) w hw _` is
identical to `ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam` everywhere on `T_b`. -/
theorem frozenWalkKernel_geometric_eq_biasedTreeWalkKernel {b : ℕ} (hb : 1 ≤ b)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {w : TreeVertex b → ℝ} (hw_pos : ∀ v, 0 < w v)
    (hw_eq : ∀ v, w v = c * lam ^ (-(vertexDepth v : ℝ) / 2)) :
    frozenWalkKernel (rootedTree b) w hw_pos (treeDegree_pos hb) =
      ProbabilityTheory.biasedTreeWalkKernel b hb lam hlam := by
  have hw_bi :
      ∀ v, w v = c * ProbabilityTheory.biasedTreeVertexWeight (Real.sqrt lam) v := fun v ↦ by
    rw [hw_eq v, ProbabilityTheory.biasedTreeVertexWeight_def, vertexDepth_def, Real.sqrt_eq_rpow,
      inv_eq_one_div, one_div, ← Real.rpow_neg hlam.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 2
    ring
  rw [ProbabilityTheory.biasedTreeWalkKernel_def]
  refine ProbabilityTheory.Kernel.ext fun v ↦ Measure.ext_of_singleton fun u ↦ ?_
  rw [frozenWalkKernel_def]
  by_cases hadj : (rootedTree b).Adj v u
  · have hadj' : (SimpleGraph.homogeneousTree b).Adj v u := hadj
    rw [ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_adj w hw_pos
        (treeDegree_pos hb) hadj,
      ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_adj
        (ProbabilityTheory.biasedTreeVertexWeight (Real.sqrt lam))
        (ProbabilityTheory.biasedTreeVertexWeight_pos (Real.sqrt_pos.mpr hlam))
        (ProbabilityTheory.degree_pos_homogeneousTree hb) hadj']
    have hnb : (rootedTree b).neighborFinset v =
        (SimpleGraph.homogeneousTree b).neighborFinset v := by
      ext y; simp only [SimpleGraph.mem_neighborFinset]; exact Iff.rfl
    have hsum : ProbabilityTheory.neighborWeightSum (rootedTree b) w v =
        c * ProbabilityTheory.neighborWeightSum (SimpleGraph.homogeneousTree b)
          (ProbabilityTheory.biasedTreeVertexWeight (Real.sqrt lam)) v := by
      rw [ProbabilityTheory.neighborWeightSum_def, ProbabilityTheory.neighborWeightSum_def,
        hnb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ hw_bi y
    rw [hw_bi u, hsum, mul_div_mul_left _ _ hc.ne']
  · have hadj' : ¬ (SimpleGraph.homogeneousTree b).Adj v u := hadj
    rw [ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_not_adj w hw_pos
        (treeDegree_pos hb) hadj,
      ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_not_adj
        (ProbabilityTheory.biasedTreeVertexWeight (Real.sqrt lam))
        (ProbabilityTheory.biasedTreeVertexWeight_pos (Real.sqrt_pos.mpr hlam))
        (ProbabilityTheory.degree_pos_homogeneousTree hb) hadj']

private lemma markovChainLaw_kernel_congr {V : Type*} [MeasurableSpace V] (μ₀ : Measure V)
    {κ₁ κ₂ : ProbabilityTheory.Kernel V V} [h₁ : ProbabilityTheory.IsMarkovKernel κ₁]
    [h₂ : ProbabilityTheory.IsMarkovKernel κ₂] (h : κ₁ = κ₂) :
    TauCeti.Probability.markovChainLaw μ₀ κ₁ = TauCeti.Probability.markovChainLaw μ₀ κ₂ := by
  cases h
  rw [Subsingleton.elim h₁ h₂]

/-- At `β = 0`, `sublinearTreeVRRW` coincides with the trajectory law of the unbiased walk
`biasedTreeWalkKernel b hb 1 zero_lt_one` on `T_b` started at `treeRoot b`. -/
theorem sublinearTreeVRRW_beta_zero_eq_biasedTreeWalk (b : ℕ) (hb : 1 ≤ b) (a : ℝ) :
    sublinearTreeVRRW b hb 0 a le_rfl =
      TauCeti.Probability.markovChainLaw (Measure.dirac (treeRoot b))
        (ProbabilityTheory.biasedTreeWalkKernel b hb 1 zero_lt_one) := by
  rw [sublinearTreeVRRW_beta_zero_eq_markovChainLaw]
  refine markovChainLaw_kernel_congr (Measure.dirac (treeRoot b)) ?_
  simpa [frozenWalkKernel_def] using
    frozenWalkKernel_geometric_eq_biasedTreeWalkKernel (b := b) hb zero_lt_one zero_lt_one
      (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ by simp)

end FrontierReduction

/-! ### 2. Critical Frontier Visit Count `n_*` and Lyons' Criterion -/

section CriticalVisitScale

/-- Critical ancestor visit count `n_*(β, a, b) = ((b - 1) / β) ^ (1 / a)` at which the
local effective bias `1 + β * n_p ^ a` reaches the branching number `b`. -/
noncomputable def criticalVisitCount (β a : ℝ) (b : ℕ) : ℝ :=
  (((b : ℝ) - 1) / β) ^ (1 / a)

/-- Definitional expansion of `criticalVisitCount`. -/
theorem criticalVisitCount_def (β a : ℝ) (b : ℕ) :
    criticalVisitCount β a b = (((b : ℝ) - 1) / β) ^ (1 / a) := rfl

/-- For `2 ≤ b` and `0 < β`, `criticalVisitCount β a b` is strictly positive. -/
theorem criticalVisitCount_pos {b : ℕ} (hb : 2 ≤ b) {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    0 < criticalVisitCount β a b := by
  rw [criticalVisitCount_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  exact Real.rpow_pos_of_pos (div_pos hb1 hβ) _

/-- At branching number `b = 1` and `a ≠ 0`, `criticalVisitCount β a 1 = 0`. -/
@[simp, grind =]
theorem criticalVisitCount_branching_one (β : ℝ) {a : ℝ} (ha : a ≠ 0) :
    criticalVisitCount β a 1 = 0 := by
  rw [criticalVisitCount_def]
  have hzero : (((1 : ℕ) : ℝ) - 1) / β = 0 := by norm_num
  rw [hzero]
  exact Real.zero_rpow (one_div_ne_zero ha)

/-- **Frontier drift-reversal equivalence**: for `2 ≤ b`, `0 < β`, and `0 < a`, the
effective backtracking weight `frontierEffectiveBias β a nParent` is strictly less than `b` if and
only if `nParent < criticalVisitCount β a b`. -/
theorem frontierEffectiveBias_lt_branching_iff {b : ℕ} (hb : 2 ≤ b) {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (nParent : ℕ) :
    frontierEffectiveBias β a nParent < (b : ℝ) ↔
      (nParent : ℝ) < criticalVisitCount β a b := by
  rw [frontierEffectiveBias_def, criticalVisitCount_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hlt_sub : 1 + β * (nParent : ℝ) ^ a < (b : ℝ) ↔
      (nParent : ℝ) ^ a < ((b : ℝ) - 1) / β := by
    rw [lt_div_iff₀' hβ]
    constructor <;> intro h <;> linarith
  rw [hlt_sub]
  constructor
  · intro h
    calc
      (nParent : ℝ) = ((nParent : ℝ) ^ a) ^ (1 / a) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg nParent), mul_one_div_cancel ha.ne', Real.rpow_one]
      _ < (((b : ℝ) - 1) / β) ^ (1 / a) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg nParent) a) h (one_div_pos.mpr ha)
  · intro h
    calc
      (nParent : ℝ) ^ a < ((((b : ℝ) - 1) / β) ^ (1 / a)) ^ a :=
        Real.rpow_lt_rpow (Nat.cast_nonneg nParent) h ha
      _ = ((b : ℝ) - 1) / β := by
        rw [← Real.rpow_mul (div_pos hb1 hβ).le, one_div_mul_cancel ha.ne', Real.rpow_one]

/-- **Frontier recurrence equivalence**: for `2 ≤ b`, `0 < β`, and `0 < a`,
`b ≤ frontierEffectiveBias β a nParent` if and only if
`criticalVisitCount β a b ≤ nParent`. -/
theorem branching_le_frontierEffectiveBias_iff {b : ℕ} (hb : 2 ≤ b) {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (nParent : ℕ) :
    (b : ℝ) ≤ frontierEffectiveBias β a nParent ↔
      criticalVisitCount β a b ≤ (nParent : ℝ) := by
  rw [← not_lt, ← not_lt, frontierEffectiveBias_lt_branching_iff hb hβ ha nParent]

/-- **Lyons' transience criterion at the frontier**: for `2 ≤ b`, `0 < β`, and `0 < a`, the
effective frontier walk `RW_{λ_eff}` with `λ_eff = frontierEffectiveBias β a nParent` is
transient at every vertex `v` if and only if `nParent < criticalVisitCount β a b`. -/
theorem isTransient_frontierWalk_iff {b : ℕ} (hb : 2 ≤ b) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (nParent : ℕ) (v : TreeVertex b) :
    (ProbabilityTheory.biasedTreeWalkKernel b (by omega)
        (frontierEffectiveBias β a nParent)
        (frontierEffectiveBias_pos hβ.le a nParent)).IsTransient v ↔
      (nParent : ℝ) < criticalVisitCount β a b := by
  rw [ProbabilityTheory.isTransient_biasedTreeWalkKernel_iff,
    frontierEffectiveBias_lt_branching_iff hb hβ ha nParent]

/-- **Lyons' recurrence criterion at the frontier**: for `2 ≤ b`, `0 < β`, and `0 < a`, the
effective frontier walk `RW_{λ_eff}` with `λ_eff = frontierEffectiveBias β a nParent` is
recurrent at every vertex `v` if and only if `criticalVisitCount β a b ≤ nParent`. -/
theorem isRecurrent_frontierWalk_iff {b : ℕ} (hb : 2 ≤ b) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (nParent : ℕ) (v : TreeVertex b) :
    (ProbabilityTheory.biasedTreeWalkKernel b (by omega)
        (frontierEffectiveBias β a nParent)
        (frontierEffectiveBias_pos hβ.le a nParent)).IsRecurrent v ↔
      criticalVisitCount β a b ≤ (nParent : ℝ) := by
  rw [ProbabilityTheory.isRecurrent_biasedTreeWalkKernel_iff,
    branching_le_frontierEffectiveBias_iff hb hβ ha nParent]

/-- Branching-number formulation of frontier transience on `T_b`: transience of
`RW_{frontierEffectiveBias β a nParent}` holds iff
`ENNReal.ofReal (frontierEffectiveBias β a nParent)` is strictly less than
`(SimpleGraph.isTree_homogeneousTree b).branchingNumber (treeRoot b)`. -/
theorem isTransient_frontierWalk_iff_lt_branchingNumber {b : ℕ} (hb : 1 ≤ b) {β : ℝ} (hβ : 0 ≤ β)
    (a : ℝ) (nParent : ℕ) (v : TreeVertex b) :
    (ProbabilityTheory.biasedTreeWalkKernel b hb
        (frontierEffectiveBias β a nParent)
        (frontierEffectiveBias_pos hβ a nParent)).IsTransient v ↔
      ENNReal.ofReal (frontierEffectiveBias β a nParent) <
        (SimpleGraph.isTree_homogeneousTree b).branchingNumber (treeRoot b) :=
  ProbabilityTheory.isTransient_biasedTreeWalkKernel_iff_lt_branchingNumber b hb
    (frontierEffectiveBias β a nParent) (frontierEffectiveBias_pos hβ a nParent) v

/-- For fixed `0 < β` and `0 < a`, `criticalVisitCount β a b` is strictly increasing in the
branching number `b ≥ 2`. -/
theorem criticalVisitCount_strictMono_branching {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb : b₁ < b₂)
    {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    criticalVisitCount β a b₁ < criticalVisitCount β a b₂ := by
  rw [criticalVisitCount_def, criticalVisitCount_def]
  have hb1_pos : (0 : ℝ) < ((b₁ : ℝ) - 1) / β := by
    have : (2 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
    exact div_pos (by linarith) hβ
  have hlt : ((b₁ : ℝ) - 1) / β < ((b₂ : ℝ) - 1) / β := by
    have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb
    exact div_lt_div_of_pos_right (by linarith) hβ
  exact Real.rpow_lt_rpow hb1_pos.le hlt (one_div_pos.mpr ha)

/-- For fixed `2 ≤ b` and `0 < a`, `criticalVisitCount β a b` is strictly decreasing in `β > 0`.
-/
theorem criticalVisitCount_strictAnti_beta {b : ℕ} (hb : 2 ≤ b) {β₁ β₂ a : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) (ha : 0 < a) :
    criticalVisitCount β₂ a b < criticalVisitCount β₁ a b := by
  rw [criticalVisitCount_def, criticalVisitCount_def]
  have hb_pos : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ
  exact Real.rpow_lt_rpow (div_pos hb_pos hβ₂).le
    (div_lt_div_of_pos_left hb_pos hβ₁ hβ) (one_div_pos.mpr ha)

end CriticalVisitScale

/-! ### 3. Branching-Number Closure Law `β_c(a, b) = (b - 1) / m̄(a)^a` -/

section BranchingNumberLaw

/-- Branching-number scaling law for the critical reinforcement threshold
`β_c(a, b) = (b - 1) / m̄ ^ a`. -/
noncomputable def criticalBeta (mBar a : ℝ) (b : ℕ) : ℝ :=
  ((b : ℝ) - 1) / mBar ^ a

/-- Definitional expansion of `criticalBeta`. -/
theorem criticalBeta_def (mBar a : ℝ) (b : ℕ) :
    criticalBeta mBar a b = ((b : ℝ) - 1) / mBar ^ a := rfl

/-- Implied effective backbone occupancy scale `m̄(a) = ((b - 1) / β_c) ^ (1 / a)` extracted from
an empirical threshold `β_c`. -/
noncomputable def impliedBackboneScale (betac a : ℝ) (b : ℕ) : ℝ :=
  (((b : ℝ) - 1) / betac) ^ (1 / a)

/-- Definitional expansion of `impliedBackboneScale`. -/
theorem impliedBackboneScale_def (betac a : ℝ) (b : ℕ) :
    impliedBackboneScale betac a b = (((b : ℝ) - 1) / betac) ^ (1 / a) := rfl

/-- Branching-rescaled threshold ratio `g(a) = β_c(a, b) / (b - 1)`. -/
noncomputable def rescaledCriticalRatio (betac : ℝ) (b : ℕ) : ℝ :=
  betac / ((b : ℝ) - 1)

/-- Definitional expansion of `rescaledCriticalRatio`. -/
theorem rescaledCriticalRatio_def (betac : ℝ) (b : ℕ) :
    rescaledCriticalRatio betac b = betac / ((b : ℝ) - 1) := rfl

/-- For `2 ≤ b` and `0 < mBar`, `criticalBeta mBar a b` is finite and strictly positive. -/
theorem criticalBeta_pos {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) {b : ℕ} (hb : 2 ≤ b) :
    0 < criticalBeta mBar a b := by
  rw [criticalBeta_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  exact div_pos hb1 (Real.rpow_pos_of_pos hm a)

/-- At `b = 1` (the unary half-line `T_1`), `criticalBeta mBar a 1 = 0`. -/
@[simp, grind =]
theorem criticalBeta_branching_one (mBar a : ℝ) : criticalBeta mBar a 1 = 0 := by
  rw [criticalBeta_def]
  norm_num

/-- Fundamental crossover balance identity: `criticalBeta mBar a b * mBar ^ a = b - 1` whenever
`0 < mBar`. -/
theorem criticalBeta_mul_rpow {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) (b : ℕ) :
    criticalBeta mBar a b * mBar ^ a = (b : ℝ) - 1 := by
  rw [criticalBeta_def, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm a).ne']

/-- Exact inversion identity (left inverse): for `2 ≤ b`, `0 < mBar`, and `a ≠ 0`,
`impliedBackboneScale (criticalBeta mBar a b) a b = mBar`. -/
theorem impliedBackboneScale_criticalBeta {mBar a : ℝ} (hm : 0 < mBar) (ha : a ≠ 0)
    {b : ℕ} (hb : 2 ≤ b) :
    impliedBackboneScale (criticalBeta mBar a b) a b = mBar := by
  rw [impliedBackboneScale_def, criticalBeta_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hdiv : ((b : ℝ) - 1) / (((b : ℝ) - 1) / mBar ^ a) = mBar ^ a := by
    field_simp [hb1.ne', (Real.rpow_pos_of_pos hm a).ne']
  rw [hdiv, ← Real.rpow_mul hm.le, mul_one_div_cancel ha, Real.rpow_one]

/-- Exact inversion identity (right inverse): for `2 ≤ b`, `0 < betac`, and `a ≠ 0`,
`criticalBeta (impliedBackboneScale betac a b) a b = betac`. -/
theorem criticalBeta_impliedBackboneScale {betac a : ℝ} (hβc : 0 < betac) (ha : a ≠ 0)
    {b : ℕ} (hb : 2 ≤ b) :
    criticalBeta (impliedBackboneScale betac a b) a b = betac := by
  rw [criticalBeta_def, impliedBackboneScale_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hbase : 0 ≤ ((b : ℝ) - 1) / betac := (div_pos hb1 hβc).le
  rw [← Real.rpow_mul hbase, one_div_mul_cancel ha, Real.rpow_one]
  field_simp [hb1.ne', hβc.ne']

/-- **Parameter-free `(b - 1)` collapse law**: for `0 < mBar` and every branching number `b ≥ 2`,
the rescaled ratio `rescaledCriticalRatio (criticalBeta mBar a b) b` equals `(mBar ^ a)⁻¹`,
independent of `b`. -/
theorem rescaledCriticalRatio_criticalBeta {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) {b : ℕ}
    (hb : 2 ≤ b) :
    rescaledCriticalRatio (criticalBeta mBar a b) b = (mBar ^ a)⁻¹ := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  rw [rescaledCriticalRatio_def, criticalBeta_def]
  field_simp [hb1.ne', (Real.rpow_pos_of_pos hm a).ne']

/-- For `0 < mBar` and `2 ≤ b`, `rescaledCriticalRatio (criticalBeta mBar a b) b = mBar ^ (-a)`. -/
theorem rescaledCriticalRatio_criticalBeta_rpow_neg {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) {b : ℕ}
    (hb : 2 ≤ b) :
    rescaledCriticalRatio (criticalBeta mBar a b) b = mBar ^ (-a) := by
  rw [rescaledCriticalRatio_criticalBeta hm a hb, Real.rpow_neg hm.le a]

/-- **Cross-branching invariance**: for `0 < mBar` and any two branching numbers `b₁, b₂ ≥ 2`, the
rescaled ratios `β_c(a, b₁) / (b₁ - 1)` and `β_c(a, b₂) / (b₂ - 1)` are identically equal. -/
theorem rescaledCriticalRatio_eq_across_branching {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) :
    rescaledCriticalRatio (criticalBeta mBar a b₁) b₁ =
      rescaledCriticalRatio (criticalBeta mBar a b₂) b₂ := by
  rw [rescaledCriticalRatio_criticalBeta hm a hb₁, rescaledCriticalRatio_criticalBeta hm a hb₂]

/-- **Exact branching-number proportionality**: for `0 < mBar` and any `b₁, b₂ ≥ 2`,
`criticalBeta mBar a b₂ = (((b₂ : ℝ) - 1) / ((b₁ : ℝ) - 1)) * criticalBeta mBar a b₁`.
In particular, from `b₁ = 2` to `b₂ = 4`, `criticalBeta mBar a 4 = 3 * criticalBeta mBar a 2`. -/
theorem criticalBeta_branching_scale {mBar : ℝ} (hm : 0 < mBar) (a : ℝ) {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) :
    criticalBeta mBar a b₂ =
      (((b₂ : ℝ) - 1) / ((b₁ : ℝ) - 1)) * criticalBeta mBar a b₁ := by
  rw [criticalBeta_def, criticalBeta_def]
  have hb1_ne : (b₁ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
    linarith
  field_simp [hb1_ne, (Real.rpow_pos_of_pos hm a).ne']

/-- **Monotone fan-out with `b`**: for `0 < mBar` and `b₁ < b₂`,
`criticalBeta mBar a b₁ < criticalBeta mBar a b₂`. -/
theorem criticalBeta_strictMono_branching {mBar : ℝ} (hm : 0 < mBar) (a : ℝ)
    {b₁ b₂ : ℕ} (hb : b₁ < b₂) :
    criticalBeta mBar a b₁ < criticalBeta mBar a b₂ := by
  rw [criticalBeta_def, criticalBeta_def]
  have hlt : (b₁ : ℝ) - 1 < (b₂ : ℝ) - 1 := by
    have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb
    linarith
  exact div_lt_div_of_pos_right hlt (Real.rpow_pos_of_pos hm a)

/-- **Zero empirical dispersion of the rescaled ratio**: for `0 < mBar`, across any nonempty finite
set `s` of branching numbers `b ≥ 2`, the empirical mean of
`b ↦ rescaledCriticalRatio (criticalBeta mBar a b) b`
equals `(mBar ^ a)⁻¹` and its empirical variance equals `0`. -/
theorem empVariance_rescaledCriticalRatio_eq_zero {mBar : ℝ} (hm : 0 < mBar) (a : ℝ)
    {s : Finset ℕ} (hs_ne : s.Nonempty) (hs : ∀ b ∈ s, 2 ≤ b) :
    (∑ b ∈ s, (rescaledCriticalRatio (criticalBeta mBar a b) b -
      ((∑ b' ∈ s, rescaledCriticalRatio (criticalBeta mBar a b') b') / (s.card : ℝ))) ^ 2) /
      (s.card : ℝ) = 0 := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  have hconst : ∀ b ∈ s, rescaledCriticalRatio (criticalBeta mBar a b) b = (mBar ^ a)⁻¹ :=
    fun b hb ↦ rescaledCriticalRatio_criticalBeta hm a (hs b hb)
  have hmean : (∑ b' ∈ s, rescaledCriticalRatio (criticalBeta mBar a b') b') / (s.card : ℝ) =
      (mBar ^ a)⁻¹ := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hcard_pos.ne']
  rw [hmean]
  have hzero : ∀ b ∈ s,
      (rescaledCriticalRatio (criticalBeta mBar a b) b - (mBar ^ a)⁻¹) ^ 2 = 0 := fun b hb ↦ by
    rw [hconst b hb, sub_self, sq_eq_zero_iff]
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_div]

/-- **Closure as branching disappears (`b → 1⁺`)**: for fixed `mBar` and `a`, the continuous
branching curve `b ↦ (b - 1) / mBar ^ a` converges to `0` as `b → 1⁺`, matching
`criticalBeta mBar a 1 = 0`. -/
theorem tendsto_criticalBeta_branching_one_right (mBar a : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ (b - 1) / mBar ^ a) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hcont : Continuous (fun b : ℝ ↦ (b - 1) / mBar ^ a) :=
    (continuous_id.sub continuous_const).div_const (mBar ^ a)
  have hlim : Filter.Tendsto (fun b : ℝ ↦ (b - 1) / mBar ^ a) (nhds 1) (nhds 0) := by
    simpa [sub_self, zero_div] using hcont.tendsto 1
  exact hlim.mono_left nhdsWithin_le_nhds

/-- **Monotonicity of `β_c(a, b)` in `a`**: for any `2 ≤ b`, if `0 < mBar a₁` and
`mBar a₁ ^ a₁ < mBar a₂ ^ a₂` (in particular, if `1 < mBar` is constant and `a₁ < a₂`), then
`criticalBeta (mBar a₂) a₂ b < criticalBeta (mBar a₁) a₁ b`. -/
theorem criticalBeta_strictAnti_exponent {b : ℕ} (hb : 2 ≤ b) (mBar : ℝ → ℝ) {a₁ a₂ : ℝ}
    (hm₁ : 0 < mBar a₁) (hpow : mBar a₁ ^ a₁ < mBar a₂ ^ a₂) :
    criticalBeta (mBar a₂) a₂ b < criticalBeta (mBar a₁) a₁ b := by
  rw [criticalBeta_def, criticalBeta_def]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  exact div_lt_div_of_pos_left hb1 (Real.rpow_pos_of_pos hm₁ a₁) hpow

/-- **Divergence of `β_c(a, b)` at a small-`a` / positive-threshold boundary**: for any `2 ≤ b`
and endpoint `a₀ : ℝ`, if `mBar a ^ a → 0` through strictly positive values as `a → a₀⁺`, then
`criticalBeta (mBar a) a b → +∞` as `a → a₀⁺`. -/
theorem tendsto_criticalBeta_atTop_of_tendsto_zero {b : ℕ} (hb : 2 ≤ b) (mBar : ℝ → ℝ)
    (a₀ : ℝ) (hlim : Filter.Tendsto (fun a ↦ mBar a ^ a)
      (nhdsWithin a₀ (Set.Ioi a₀)) (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Tendsto (fun a ↦ criticalBeta (mBar a) a b)
      (nhdsWithin a₀ (Set.Ioi a₀)) Filter.atTop := by
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hinv : Filter.Tendsto (fun a ↦ (mBar a ^ a)⁻¹)
      (nhdsWithin a₀ (Set.Ioi a₀)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hlim
  have hmul : Filter.Tendsto (fun a ↦ ((b : ℝ) - 1) * (mBar a ^ a)⁻¹)
      (nhdsWithin a₀ (Set.Ioi a₀)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hb1 hinv
  simpa [criticalBeta_def, div_eq_mul_inv] using hmul

/-- If a genuine positive threshold `a₀ > 0` exists where `mBar a → 0⁺` as `a → a₀⁺`, then
`mBar a ^ a → 0⁺` and hence `criticalBeta (mBar a) a b → +∞` as `a → a₀⁺`. -/
theorem tendsto_criticalBeta_atTop_of_positive_threshold {b : ℕ} (hb : 2 ≤ b) (mBar : ℝ → ℝ)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hm_lim : Filter.Tendsto mBar (nhdsWithin a₀ (Set.Ioi a₀)) (nhdsWithin 0 (Set.Ioi 0))) :
    Filter.Tendsto (fun a ↦ criticalBeta (mBar a) a b)
      (nhdsWithin a₀ (Set.Ioi a₀)) Filter.atTop := by
  refine tendsto_criticalBeta_atTop_of_tendsto_zero hb mBar a₀ ?_
  rw [tendsto_nhdsWithin_iff] at hm_lim ⊢
  refine ⟨?_, ?_⟩
  · have hm_nhds : Filter.Tendsto mBar (nhdsWithin a₀ (Set.Ioi a₀)) (nhds 0) := hm_lim.1
    have ha_nhds : Filter.Tendsto (fun a : ℝ ↦ a) (nhdsWithin a₀ (Set.Ioi a₀)) (nhds a₀) :=
      continuousAt_id.continuousWithinAt
    have hrpow : Filter.Tendsto (fun a : ℝ ↦ mBar a ^ a)
        (nhdsWithin a₀ (Set.Ioi a₀)) (nhds ((0 : ℝ) ^ a₀)) :=
      hm_nhds.rpow ha_nhds (Or.inr ha₀)
    simpa [Real.zero_rpow ha₀.ne'] using hrpow
  · filter_upwards [hm_lim.2] with a ha
    exact Real.rpow_pos_of_pos ha a

/-- **Outward shift of the apparent threshold with `b`**: suppose the rescaled curve
`g(a) = mBar(a) ^ (-a)` is strictly decreasing on `S : Set ℝ`. If for a fixed reinforcement cap
`βmax > 0` and two branching numbers `2 ≤ b₁ < b₂`, the apparent crossover points `a₁, a₂ ∈ S`
satisfy `(b₁ - 1) * g a₁ = βmax` and `(b₂ - 1) * g a₂ = βmax`, then `a₁ < a₂`. -/
theorem apparentThreshold_strictMono_branching {S : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictAntiOn g S) {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb : b₁ < b₂)
    {βmax a₁ a₂ : ℝ} (hβmax : 0 < βmax) (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hcross₁ : ((b₁ : ℝ) - 1) * g a₁ = βmax) (hcross₂ : ((b₂ : ℝ) - 1) * g a₂ = βmax) :
    a₁ < a₂ := by
  have hb1_pos : (0 : ℝ) < (b₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
    linarith
  have hb_lt : (b₁ : ℝ) - 1 < (b₂ : ℝ) - 1 := by
    have : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb
    linarith
  have hb2_pos : (0 : ℝ) < (b₂ : ℝ) - 1 := hb1_pos.trans hb_lt
  have hg₂_lt_g₁ : g a₂ < g a₁ := by
    rw [show g a₂ = βmax / ((b₂ : ℝ) - 1) by
          exact eq_div_of_mul_eq hb2_pos.ne' (by linarith [hcross₂]),
        show g a₁ = βmax / ((b₁ : ℝ) - 1) by
          exact eq_div_of_mul_eq hb1_pos.ne' (by linarith [hcross₁])]
    exact div_lt_div_of_pos_left hβmax hb1_pos hb_lt
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hg₂_lt_g₁
  · exact absurd (hg ha₂ ha₁ hlt) (not_lt_of_gt hg₂_lt_g₁)

end BranchingNumberLaw

/-! ### 4. Microscopic Fluctuation Gap via Strict Jensen Inequality -/

section JensenConcavityGap

/-- **Microscopic fluctuation concavity gap**: let `0 < a < 1`, and let `N : Ω → ℝ`
be a nonnegative random variable on a probability space `(Ω, P)` with `N ∈ L¹(P)` and
`N ^ a ∈ L¹(P)` that is not almost surely constant. Then:
1. `∫ ω, N ω ^ a ∂P < (∫ ω, N ω ∂P) ^ a` (strict Jensen gap from strict concavity of `x ↦ x ^ a`),
2. `0 < ∫ ω, N ω ^ a ∂P` and `0 < ∫ ω, N ω ∂P`,
3. the effective occupancy scale `mBar := (∫ ω, N ω ^ a ∂P) ^ (1 / a)` is strictly smaller than
   the mean visit count `∫ ω, N ω ∂P`, and
4. for every branching number `b ≥ 2`, the fluctuation-renormalized threshold
   `((b : ℝ) - 1) / ∫ ω, N ω ^ a ∂P` strictly exceeds the mean-field plug-in threshold
   `criticalBeta (∫ ω, N ω ∂P) a b`. -/
theorem effectiveScale_lt_expectedVisits_of_not_ae_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {N : Ω → ℝ}
    (hN_nonneg : ∀ᵐ ω ∂P, 0 ≤ N ω)
    (hN_int : Integrable N P)
    (hNa_int : Integrable (fun ω ↦ N ω ^ a) P)
    (hN_not_const : ¬ ∃ c : ℝ, N =ᵐ[P] fun _ ↦ c) :
    ∫ ω, N ω ^ a ∂P < (∫ ω, N ω ∂P) ^ a ∧
      0 < ∫ ω, N ω ^ a ∂P ∧
      0 < ∫ ω, N ω ∂P ∧
      (∫ ω, N ω ^ a ∂P) ^ (1 / a) < ∫ ω, N ω ∂P ∧
      ∀ b : ℕ, 2 ≤ b →
        criticalBeta (∫ ω, N ω ∂P) a b < criticalBeta ((∫ ω, N ω ^ a ∂P) ^ (1 / a)) a b := by
  have hp : 1 < 1 / a := one_lt_one_div ha₀ ha₁
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / a)) :=
    strictConvexOn_rpow hp
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 / a)) (Set.Ici (0 : ℝ)) :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / a)).continuousOn
  let Y : Ω → ℝ := fun ω ↦ N ω ^ a
  have hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    hN_nonneg.mono fun ω hω ↦ Real.rpow_nonneg hω a
  have hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.Ici (0 : ℝ) :=
    hY_nonneg.mono fun ω hω ↦ hω
  have hcomp_eq : (fun x : ℝ ↦ x ^ (1 / a)) ∘ Y =ᵐ[P] N :=
    hN_nonneg.mono fun ω hω ↦ by
      simp only [Function.comp_apply, Y]
      rw [← Real.rpow_mul hω, mul_one_div_cancel ha₀.ne', Real.rpow_one]
  have hcomp_int : Integrable ((fun x : ℝ ↦ x ^ (1 / a)) ∘ Y) P :=
    hN_int.congr hcomp_eq.symm
  have hstrict : (∫ ω, N ω ^ a ∂P) ^ (1 / a) < ∫ ω, N ω ∂P := by
    have hj := hconv.ae_eq_const_or_map_average_lt hcont isClosed_Ici hY_mem hNa_int hcomp_int
    rcases hj with hconst | hlt
    · refine absurd ⟨(∫ ω, Y ω ∂P) ^ (1 / a), ?_⟩ hN_not_const
      filter_upwards [hN_nonneg, hconst] with ω hω hYω
      have hYω' : Y ω = ∫ ω', Y ω' ∂P := by simpa [average_eq_integral] using hYω
      calc
        N ω = (Y ω) ^ (1 / a) := by
          dsimp only [Y]
          rw [← Real.rpow_mul hω, mul_one_div_cancel ha₀.ne', Real.rpow_one]
        _ = (∫ ω', Y ω' ∂P) ^ (1 / a) := by rw [hYω']
    · simp only [average_eq_integral] at hlt
      change (∫ x, Y x ∂P) ^ (1 / a) < ∫ x, ((fun x : ℝ ↦ x ^ (1 / a)) ∘ Y) x ∂P at hlt
      rwa [integral_congr_ae hcomp_eq] at hlt
  have hEY_nonneg : 0 ≤ ∫ ω, N ω ^ a ∂P := integral_nonneg_of_ae hY_nonneg
  have hEY_pos : 0 < ∫ ω, N ω ^ a ∂P := by
    refine lt_of_le_of_ne hEY_nonneg fun hzero ↦ ?_
    have hY_zero : Y =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hY_nonneg hNa_int).mp hzero.symm
    refine hN_not_const ⟨0, ?_⟩
    filter_upwards [hN_nonneg, hY_zero] with ω hω hYω
    have hYω' : N ω ^ a = 0 := hYω
    calc
      N ω = (N ω ^ a) ^ (1 / a) := by
        rw [← Real.rpow_mul hω, mul_one_div_cancel ha₀.ne', Real.rpow_one]
      _ = (0 : ℝ) ^ (1 / a) := by rw [hYω']
      _ = 0 := Real.zero_rpow (one_div_ne_zero ha₀.ne')
  have hmBar_pos : 0 < (∫ ω, N ω ^ a ∂P) ^ (1 / a) :=
    Real.rpow_pos_of_pos hEY_pos (1 / a)
  have hEN_pos : 0 < ∫ ω, N ω ∂P := hmBar_pos.trans hstrict
  have hmBar_pow : ((∫ ω, N ω ^ a ∂P) ^ (1 / a)) ^ a = ∫ ω, N ω ^ a ∂P := by
    rw [← Real.rpow_mul hEY_nonneg, one_div_mul_cancel ha₀.ne', Real.rpow_one]
  have hgap : ∫ ω, N ω ^ a ∂P < (∫ ω, N ω ∂P) ^ a := by
    rw [← hmBar_pow]
    exact Real.rpow_lt_rpow hmBar_pos.le hstrict ha₀
  refine ⟨hgap, hEY_pos, hEN_pos, hstrict, fun b hb ↦ ?_⟩
  rw [criticalBeta_def, criticalBeta_def, hmBar_pow]
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  exact div_lt_div_of_pos_left hb1 hEY_pos hgap

end JensenConcavityGap

/-! ### 5. Long-Time Susceptibility Scaling and Binder Cumulant Asymptotics -/

section StatisticalAsymptotics

private lemma measurable_eq_pi {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [Countable V] (i j : ℕ) :
    MeasurableSet {x : ℕ → V | x i = x j} := by
  let p : (ℕ → V) → V × V := fun x ↦ (x i, x j)
  have hp : Measurable p := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hdiag : MeasurableSet {q : V × V | q.1 = q.2} := MeasurableSet.of_discrete
  exact hp hdiag

private lemma measurable_finset_sup_nat {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s' ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s')
    have ih' : Measurable (fun x ↦ s'.sup (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sup_insert] using hfa.max ih'

/-- For every `b`, `t`, and `u`, `x ↦ treeVisitCount x t u` is measurable on trajectory space. -/
theorem measurable_treeVisitCount (b t : ℕ) (u : TreeVertex b) :
    Measurable (fun x : ℕ → TreeVertex b ↦ treeVisitCount x t u) := by
  have heq : (fun x : ℕ → TreeVertex b ↦ treeVisitCount x t u) =
      fun x ↦ ∑ i ∈ Finset.Iic t, if x i = u then (1 : ℕ) else 0 := by
    ext x
    rw [treeVisitCount_def, ProbabilityTheory.walkVisitCount_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum (Finset.Iic t) fun i _ ↦ ?_
  have hmeas_set : MeasurableSet {x : ℕ → TreeVertex b | x i = u} :=
    (measurableSet_singleton (u : TreeVertex b)).preimage (measurable_pi_apply i)
  exact Measurable.ite hmeas_set measurable_const measurable_const

/-- For every `b` and `t`, `x ↦ treeMaxVisitCount x t` is measurable on trajectory space. -/
theorem measurable_treeMaxVisitCount (b t : ℕ) :
    Measurable (fun x : ℕ → TreeVertex b ↦ treeMaxVisitCount x t) := by
  have heq : (fun x : ℕ → TreeVertex b ↦ treeMaxVisitCount x t) =
      fun x ↦ (Finset.Iic t).sup
        (fun i ↦ ∑ j ∈ Finset.Iic t, if x j = x i then (1 : ℕ) else 0) := by
    ext x
    rw [treeMaxVisitCount_def, ProbabilityTheory.walkMaxVisitCount_def,
      ProbabilityTheory.walkVisitedFinset_def, Finset.sup_image]
    refine Finset.sup_congr rfl fun i _ ↦ ?_
    change ProbabilityTheory.walkVisitCount x t (x i) = _
    rw [ProbabilityTheory.walkVisitCount_def, Finset.card_filter]
  rw [heq]
  refine measurable_finset_sup_nat (Finset.Iic t) _ fun i _ ↦ ?_
  refine Finset.measurable_sum (Finset.Iic t) fun j _ ↦ ?_
  exact Measurable.ite (measurable_eq_pi j i) measurable_const measurable_const

/-- For every `b` and `t`, `x ↦ treeCondensateFraction x t` is measurable on trajectory space. -/
theorem measurable_treeCondensateFraction (b t : ℕ) :
    Measurable (fun x : ℕ → TreeVertex b ↦ treeCondensateFraction x t) := by
  have heq : (fun x : ℕ → TreeVertex b ↦ treeCondensateFraction x t) =
      fun x ↦ ((treeMaxVisitCount x t : ℕ) : ℝ) / (t : ℝ) := by
    ext x
    rw [treeCondensateFraction_def, ProbabilityTheory.walkCondensateFraction_def,
      ← treeMaxVisitCount_def]
  rw [heq]
  exact (measurable_from_top.comp (measurable_treeMaxVisitCount b t)).div_const (t : ℝ)

/-- At any time `t` and vertex `u`, `treeVisitCount x t u ≤ t + 1`. -/
theorem treeVisitCount_le_succ {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) (u : TreeVertex b) :
    treeVisitCount x t u ≤ t + 1 := by
  rw [treeVisitCount_def, ProbabilityTheory.walkVisitCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Iic t)

/-- At any time `t`, `treeMaxVisitCount x t ≤ t + 1`. -/
theorem treeMaxVisitCount_le_succ {b : ℕ} (x : ℕ → TreeVertex b) (t : ℕ) :
    treeMaxVisitCount x t ≤ t + 1 := by
  rw [treeMaxVisitCount_def, ProbabilityTheory.walkMaxVisitCount_def]
  exact Finset.sup_le fun u _ ↦ treeVisitCount_le_succ x t u

/-- Universal upper bound on the condensate fraction: for all `1 ≤ t` and all trajectories `x`,
`treeCondensateFraction x t ≤ ((t + 1 : ℕ) : ℝ) / (t : ℝ)` and
`treeCondensateFraction x t ≤ 2`. -/
theorem treeCondensateFraction_le_two {b : ℕ} (x : ℕ → TreeVertex b) {t : ℕ} (ht : 1 ≤ t) :
    treeCondensateFraction x t ≤ ((t + 1 : ℕ) : ℝ) / (t : ℝ) ∧
      treeCondensateFraction x t ≤ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hmax : (treeMaxVisitCount x t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
    exact_mod_cast treeMaxVisitCount_le_succ x t
  rw [treeCondensateFraction_def, ProbabilityTheory.walkCondensateFraction_def,
    ← treeMaxVisitCount_def]
  have h1 : (treeMaxVisitCount x t : ℝ) / (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / (t : ℝ) :=
    div_le_div_of_nonneg_right hmax ht_pos.le
  have h2 : ((t + 1 : ℕ) : ℝ) / (t : ℝ) ≤ 2 := by
    rw [div_le_iff₀ ht_pos]
    push_cast
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  exact ⟨h1, h1.trans h2⟩

/-- Identity `χ(t) / t = Var(m₁(t))` for all `1 ≤ t`. -/
theorem condensateSusceptibility_div_time {b : ℕ} (P : Measure (ℕ → TreeVertex b))
    {t : ℕ} (ht : 1 ≤ t) :
    condensateSusceptibility P t / (t : ℝ) =
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P := by
  have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'
  rw [condensateSusceptibility_def, mul_div_cancel_left₀ _ ht_ne]

/-- **Linear susceptibility scaling**: if `Var(m₁(t)) → v` as `t → ∞`, then
`condensateSusceptibility P t / t → v` as `t → ∞`. -/
theorem tendsto_condensateSusceptibility_div_time {b : ℕ} (P : Measure (ℕ → TreeVertex b))
    {v : ℝ}
    (hvar : Filter.Tendsto (fun t : ℕ ↦
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P) Filter.atTop (nhds v)) :
    Filter.Tendsto (fun t : ℕ ↦ condensateSusceptibility P t / (t : ℝ))
      Filter.atTop (nhds v) := by
  refine hvar.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  exact (condensateSusceptibility_div_time P ht).symm

/-- **Linear divergence of susceptibility in non-self-averaging regimes**: if `Var(m₁(t)) → v`
with `0 < v`, then `condensateSusceptibility P t → +∞` as `t → ∞`. -/
theorem tendsto_condensateSusceptibility_atTop_of_tendsto_pos {b : ℕ}
    (P : Measure (ℕ → TreeVertex b)) {v : ℝ} (hv : 0 < v)
    (hvar : Filter.Tendsto (fun t : ℕ ↦
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P) Filter.atTop (nhds v)) :
    Filter.Tendsto (fun t : ℕ ↦ condensateSusceptibility P t) Filter.atTop Filter.atTop := by
  simp_rw [condensateSusceptibility_def]
  exact Filter.Tendsto.atTop_mul_pos hv tendsto_natCast_atTop_atTop hvar

/-- **Moment convergence via dominated convergence**: under any probability measure `P` on
`ℕ → TreeVertex b`, if `treeCondensateFraction x t → M x` as `t → ∞` almost surely, then for
every `k : ℕ`, `∫ x, treeCondensateFraction x t ^ k ∂P → ∫ x, M x ^ k ∂P` as `t → ∞`. -/
theorem tendsto_moment_of_ae_tendsto_condensateFraction {b : ℕ}
    (P : Measure (ℕ → TreeVertex b)) [IsProbabilityMeasure P]
    {M : (ℕ → TreeVertex b) → ℝ}
    (hlim : ∀ᵐ x ∂P, Filter.Tendsto (fun t : ℕ ↦ treeCondensateFraction x t)
      Filter.atTop (nhds (M x))) (k : ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ ∫ x, treeCondensateFraction x t ^ k ∂P)
      Filter.atTop (nhds (∫ x, M x ^ k ∂P)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (2 : ℝ) ^ k) ?_ ?_ (integrable_const ((2 : ℝ) ^ k)) ?_
  · exact Eventually.of_forall fun t ↦
      ((measurable_treeCondensateFraction b t).pow_const k).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    refine Eventually.of_forall fun x ↦ ?_
    have h0 : 0 ≤ treeCondensateFraction x t := treeCondensateFraction_nonneg x t
    have h2 : treeCondensateFraction x t ≤ 2 := (treeCondensateFraction_le_two x ht).2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
    exact pow_le_pow_left₀ h0 h2 k
  · filter_upwards [hlim] with x hx
    exact (continuous_pow k).continuousAt.tendsto.comp hx

/-- **Long-time variance limit**: under any probability measure `P` on `ℕ → TreeVertex b`, if
`treeCondensateFraction x t → M x` almost surely, then `Var(m₁(t)) → Var(M)` and
`condensateSusceptibility P t / t → Var(M)` as `t → ∞`. -/
theorem tendsto_variance_of_ae_tendsto_condensateFraction {b : ℕ}
    (P : Measure (ℕ → TreeVertex b)) [IsProbabilityMeasure P]
    {M : (ℕ → TreeVertex b) → ℝ}
    (hlim : ∀ᵐ x ∂P, Filter.Tendsto (fun t : ℕ ↦ treeCondensateFraction x t)
      Filter.atTop (nhds (M x))) :
    Filter.Tendsto (fun t : ℕ ↦
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P)
      Filter.atTop (nhds (ProbabilityTheory.variance M P)) := by
  have hM_meas : AEStronglyMeasurable M P :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun t ↦ (measurable_treeCondensateFraction b t).aestronglyMeasurable) hlim
  have hmem_t : ∀ t : ℕ, MemLp (fun x ↦ treeCondensateFraction x t) 2 P := fun t ↦ by
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 : (fun x : ℕ → TreeVertex b ↦ treeCondensateFraction x 0) = fun _ ↦ 0 := by
        ext x
        rw [treeCondensateFraction_def, ProbabilityTheory.walkCondensateFraction_def,
          Nat.cast_zero, div_zero]
      exact h0 ▸ memLp_const (0 : ℝ)
    · refine MemLp.of_bound (measurable_treeCondensateFraction b t).aestronglyMeasurable 2
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (treeCondensateFraction_nonneg x t)]
      exact (treeCondensateFraction_le_two x (Nat.pos_of_ne_zero ht)).2
  have hM_bound : ∀ᵐ x ∂P, ‖M x‖ ≤ 2 := by
    filter_upwards [hlim] with x hx
    refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hx) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    change ‖treeCondensateFraction x t‖ ≤ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (treeCondensateFraction_nonneg x t)]
    exact (treeCondensateFraction_le_two x ht).2
  have hmem_M : MemLp M 2 P := MemLp.of_bound hM_meas 2 hM_bound
  have h2 := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 2
  have h1 := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 1
  simp only [pow_one] at h1
  have hvar_eq : (fun t : ℕ ↦ ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P) =
      fun t : ℕ ↦
        (∫ x, treeCondensateFraction x t ^ 2 ∂P) - (∫ x, treeCondensateFraction x t ∂P) ^ 2 := by
    ext t; rw [ProbabilityTheory.variance_eq_sub (hmem_t t)]; simp [Pi.pow_apply]
  rw [hvar_eq, ProbabilityTheory.variance_eq_sub hmem_M]
  simpa [Pi.pow_apply] using h2.sub (h1.pow 2)

/-- **Binder cumulant limit `U(t) → 2 / 3` in the condensed phase**: if under a probability
measure `P` on `ℕ → TreeVertex b` (such as `sublinearTreeVRRW`), the condensate fraction
`treeCondensateFraction x t` converges almost surely as `t → ∞` to a nonzero constant `c ≠ 0`,
then the fourth-order Binder cumulant `binderCumulant (fun x ↦ treeCondensateFraction x t) P`
converges to `2 / 3` as `t → ∞`. -/
theorem tendsto_binderCumulant_two_thirds_of_ae_tendsto_const {b : ℕ}
    (P : Measure (ℕ → TreeVertex b)) [IsProbabilityMeasure P]
    {c : ℝ} (hc : c ≠ 0)
    (hlim : ∀ᵐ x ∂P, Filter.Tendsto (fun t : ℕ ↦ treeCondensateFraction x t)
      Filter.atTop (nhds c)) :
    Filter.Tendsto (fun t : ℕ ↦ binderCumulant (fun x ↦ treeCondensateFraction x t) P)
      Filter.atTop (nhds (2 / 3)) := by
  have h4 := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 4
  have h2 := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 2
  have h4' : Filter.Tendsto (fun t : ℕ ↦ ∫ x, treeCondensateFraction x t ^ 4 ∂P)
      Filter.atTop (nhds (c ^ 4)) := by
    simpa [integral_const, Measure.real, measure_univ] using h4
  have h2' : Filter.Tendsto (fun t : ℕ ↦ ∫ x, treeCondensateFraction x t ^ 2 ∂P)
      Filter.atTop (nhds (c ^ 2)) := by
    simpa [integral_const, Measure.real, measure_univ] using h2
  have hdenom : 3 * (c ^ 2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (pow_ne_zero 2 hc))
  have hdiv : Filter.Tendsto
      (fun t : ℕ ↦
        (∫ x, treeCondensateFraction x t ^ 4 ∂P) /
          (3 * (∫ x, treeCondensateFraction x t ^ 2 ∂P) ^ 2))
      Filter.atTop (nhds (c ^ 4 / (3 * (c ^ 2) ^ 2))) :=
    h4'.div ((h2'.pow 2).const_mul 3) hdenom
  have hval : (1 : ℝ) - c ^ 4 / (3 * (c ^ 2) ^ 2) = 2 / 3 := by field_simp [hc]; ring
  simp_rw [binderCumulant_def]
  have hsub : Filter.Tendsto
      (fun t : ℕ ↦
        (1 : ℝ) - (∫ x, treeCondensateFraction x t ^ 4 ∂P) /
          (3 * (∫ x, treeCondensateFraction x t ^ 2 ∂P) ^ 2))
      Filter.atTop (nhds (1 - c ^ 4 / (3 * (c ^ 2) ^ 2))) :=
    tendsto_const_nhds.sub hdiv
  rwa [hval] at hsub

/-- **Binder cumulant limit in the two-mode coexistence regime**: if `M` has pushforward law
`P.map M = ENNReal.ofReal p • Measure.dirac c + ENNReal.ofReal (1 - p) • Measure.dirac 0`
(`0 < p`, `c ≠ 0`) and `treeCondensateFraction x t → M x` almost surely under `P`, then
`binderCumulant (fun x ↦ treeCondensateFraction x t) P → 1 - 1 / (3 * p)` (strictly negative when
`p < 1 / 3`) and `condensateSusceptibility P t / t → p * (1 - p) * c ^ 2`. -/
theorem tendsto_binderCumulant_bimodal_of_ae_tendsto {b : ℕ}
    (P : Measure (ℕ → TreeVertex b)) [IsProbabilityMeasure P]
    {M : (ℕ → TreeVertex b) → ℝ}
    {p c : ℝ} (hp₀ : 0 < p) (hc : c ≠ 0)
    (hlaw : P.map M = ENNReal.ofReal p • Measure.dirac c +
      ENNReal.ofReal (1 - p) • Measure.dirac 0)
    (hlim : ∀ᵐ x ∂P, Filter.Tendsto (fun t : ℕ ↦ treeCondensateFraction x t)
      Filter.atTop (nhds (M x))) :
    Filter.Tendsto (fun t : ℕ ↦ binderCumulant (fun x ↦ treeCondensateFraction x t) P)
        Filter.atTop (nhds (1 - 1 / (3 * p))) ∧
      Filter.Tendsto (fun t : ℕ ↦ condensateSusceptibility P t / (t : ℝ))
        Filter.atTop (nhds (p * (1 - p) * c ^ 2)) := by
  have hM_meas : AEStronglyMeasurable M P :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun t ↦ (measurable_treeCondensateFraction b t).aestronglyMeasurable) hlim
  have hmoment_eq : ∀ k : ℕ, 0 < k → ∫ x, M x ^ k ∂P = p * c ^ k := fun k hk ↦ by
    have hpow_meas : AEStronglyMeasurable (fun y : ℝ ↦ y ^ k) (P.map M) :=
      (continuous_pow k).aestronglyMeasurable
    have hint_map : ∫ y : ℝ, y ^ k ∂(P.map M) = ∫ x, M x ^ k ∂P :=
      integral_map hM_meas.aemeasurable hpow_meas
    rw [← hint_map, hlaw]
    let μ₁ : Measure ℝ := ENNReal.ofReal p • Measure.dirac c
    let μ₂ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac 0
    change ∫ y : ℝ, y ^ k ∂(μ₁ + μ₂) = p * c ^ k
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp₀.le, zero_pow hk.ne']
    simp
  have h4 : Filter.Tendsto (fun t : ℕ ↦ ∫ x, treeCondensateFraction x t ^ 4 ∂P)
      Filter.atTop (nhds (p * c ^ 4)) := by
    have h4_raw := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 4
    rwa [hmoment_eq 4 (by omega)] at h4_raw
  have h2 : Filter.Tendsto (fun t : ℕ ↦ ∫ x, treeCondensateFraction x t ^ 2 ∂P)
      Filter.atTop (nhds (p * c ^ 2)) := by
    have h2_raw := tendsto_moment_of_ae_tendsto_condensateFraction P hlim 2
    rwa [hmoment_eq 2 (by omega)] at h2_raw
  have hdenom : 3 * (p * c ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero hp₀.ne' (pow_ne_zero 2 hc)))
  have hU_lim : Filter.Tendsto (fun t : ℕ ↦ binderCumulant (fun x ↦ treeCondensateFraction x t) P)
      Filter.atTop (nhds (1 - 1 / (3 * p))) := by
    have hdiv := h4.div ((h2.pow 2).const_mul 3) hdenom
    have hval : (1 : ℝ) - (p * c ^ 4) / (3 * (p * c ^ 2) ^ 2) = 1 - 1 / (3 * p) := by field_simp
    simp_rw [binderCumulant_def]
    have hsub : Filter.Tendsto (fun t : ℕ ↦
        (1 : ℝ) - (∫ x, treeCondensateFraction x t ^ 4 ∂P) /
          (3 * (∫ x, treeCondensateFraction x t ^ 2 ∂P) ^ 2))
      Filter.atTop (nhds (1 - (p * c ^ 4) / (3 * (p * c ^ 2) ^ 2))) :=
      tendsto_const_nhds.sub hdiv
    rwa [hval] at hsub
  have hvar_lim : Filter.Tendsto (fun t : ℕ ↦
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P)
      Filter.atTop (nhds (p * (1 - p) * c ^ 2)) := by
    have hmem_M : MemLp M 2 P := by
      refine MemLp.of_bound hM_meas |c| ?_
      rw [ae_iff]
      have hmeas_set : MeasurableSet {y : ℝ | ¬ ‖y‖ ≤ |c|} :=
        (measurableSet_le measurable_norm measurable_const).compl
      change P (M ⁻¹' {y : ℝ | ¬ ‖y‖ ≤ |c|}) = 0
      rw [← Measure.map_apply_of_aemeasurable hM_meas.aemeasurable hmeas_set, hlaw]
      simp [add_apply, abs_nonneg c]
    have hvar_M : ProbabilityTheory.variance M P = p * (1 - p) * c ^ 2 := by
      have h2_eq : ∫ x, M x ^ 2 ∂P = p * c ^ 2 := hmoment_eq 2 (by omega)
      have h1_eq : ∫ x, M x ∂P = p * c := by simpa [pow_one] using hmoment_eq 1 (by omega)
      rw [ProbabilityTheory.variance_eq_sub hmem_M]
      simp only [Pi.pow_apply, h2_eq, h1_eq]; ring
    rw [← hvar_M]
    exact tendsto_variance_of_ae_tendsto_condensateFraction P hlim
  exact ⟨hU_lim, tendsto_condensateSusceptibility_div_time P hvar_lim⟩

end StatisticalAsymptotics

/-! ### 6. Long-Time Spreading–Condensation Dichotomy under Open Conjectures -/

section ConditionalConjectureCorollaries

/-- **Range divergence iff maximum-depth divergence**: along any nearest-neighbor trajectory `x` on
`T_b` starting at `treeRoot b`, `treeMaxDepth x t → ∞` if and only if `treeRange x t → ∞`. -/
theorem tendsto_treeMaxDepth_atTop_iff_tendsto_treeRange_atTop {b : ℕ} {x : ℕ → TreeVertex b}
    (hx0 : x 0 = treeRoot b) (hxstep : ∀ s : ℕ, (rootedTree b).Adj (x s) (x (s + 1))) :
    Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop ↔
      Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop := by
  refine ⟨fun hd ↦ ?_, fun hr ↦ ?_⟩
  · exact tendsto_atTop_mono (fun t ↦ le_trans (Nat.le_succ _)
      (treeMaxDepth_add_one_le_treeRange hx0 hxstep t)) hd
  · rw [Filter.tendsto_atTop_atTop] at hr ⊢
    intro M
    let hT := SimpleGraph.isTree_homogeneousTree b
    let ball := hT.ballFinset (treeRoot b) M
    obtain ⟨N, hN⟩ := hr (ball.card + 1)
    refine ⟨N, fun t ht ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : treeVisitedFinset x t ⊆ ball := by
      intro v hv
      rw [hT.mem_ballFinset_iff, SimpleGraph.vertexLength_def, ← rootedTree_def,
        ← vertexDepth_eq_dist]
      exact (vertexDepth_le_treeMaxDepth hv).trans hlt.le
    have hcard : treeRange x t ≤ ball.card := by
      rw [treeRange_def, ProbabilityTheory.walkRange_def, ← treeVisitedFinset_def]
      exact Finset.card_le_card hsub
    have hge := hN t ht
    omega

/-- **Unbounded range without localization under `TreeVRRWUnboundedRangeConjecture`**: for all
`2 ≤ b`, `0 < a < 1`, and `0 ≤ β`, if `ProbabilityTheory.TreeVRRWUnboundedRangeConjecture b a β`
holds, then almost surely under `sublinearTreeVRRW b (by omega) β a hβ`, the visited range
`treeRange x t`, the maximum visited depth `treeMaxDepth x t`, and `(treeRange x t : ℝ)⁻¹` diverge /
converge to `0` as `t → ∞`. -/
theorem ae_tendsto_treeRange_and_depth_of_unboundedRangeConjecture
    {b : ℕ} {a β : ℝ} (hb : 2 ≤ b) (ha₀ : 0 < a) (ha₁ : a < 1) (hβ : 0 ≤ β)
    (hconj : ProbabilityTheory.TreeVRRWUnboundedRangeConjecture b a β) :
    ∀ᵐ x ∂sublinearTreeVRRW b (by omega) β a hβ,
      Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ (treeRange x t : ℝ)⁻¹) Filter.atTop (nhds 0) := by
  have hunb : ∀ᵐ x ∂sublinearTreeVRRW b (by omega) β a hβ,
      Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop :=
    (ProbabilityTheory.treeVRRWUnboundedRangeConjecture_iff b a β).mp hconj hb ha₀ ha₁ hβ
  filter_upwards [ae_isWalk_sublinearTreeVRRW b (by omega) β a hβ, hunb] with x ⟨hx0, hxstep⟩ hrx
  have hdx : Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop :=
    (tendsto_treeMaxDepth_atTop_iff_tendsto_treeRange_atTop hx0 hxstep).mpr hrx
  have hinv : Filter.Tendsto (fun t ↦ (treeRange x t : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop (tendsto_natCast_atTop_atTop.comp hrx)
  exact ⟨hrx, hdx, hinv⟩

/-- **Subcritical self-averaging spreading phase under `TreeVRRWCondensationConjecture`**: for
`2 ≤ b` and `0 < a < 1`, if `ProbabilityTheory.TreeVRRWCondensationConjecture b a` holds, then there
exists `βc > 0` such that for every `0 ≤ β < βc`, under
`P := sublinearTreeVRRW b (by omega) β a hβ`:
1. `treeCondensateFraction x t → 0` almost surely,
2. `treeRange x t → ∞` and `treeMaxDepth x t → ∞` almost surely,
3. the ensemble mean `∫ x, treeCondensateFraction x t ∂P` and variance `Var(m₁(t))` converge to `0`
   (self-averaging), and `condensateSusceptibility P t / t → 0`. -/
theorem subcritical_phase_self_averaging_of_condensationConjecture
    {b : ℕ} {a : ℝ} (hb : 2 ≤ b) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hconj : ProbabilityTheory.TreeVRRWCondensationConjecture b a) :
    ∃ βc : ℝ, ∃ (_ : 0 < βc), ∀ β : ℝ, ∀ (hβ : 0 ≤ β), β < βc →
      let P := sublinearTreeVRRW b (by omega) β a hβ
      (∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeCondensateFraction x t) Filter.atTop (nhds 0)) ∧
        (∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop) ∧
        (∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop) ∧
        Filter.Tendsto (fun t ↦ ∫ x, treeCondensateFraction x t ∂P) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P)
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t ↦ condensateSusceptibility P t / (t : ℝ))
          Filter.atTop (nhds 0) := by
  obtain ⟨βc, hβc_pos, hsub, _⟩ :=
    (ProbabilityTheory.treeVRRWCondensationConjecture_iff b a).mp hconj hb ha₀ ha₁
  refine ⟨βc, hβc_pos, fun β hβ hβ_lt ↦ ?_⟩
  dsimp only
  let P := sublinearTreeVRRW b (by omega) β a hβ
  have hm1_ae :
      ∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeCondensateFraction x t) Filter.atTop (nhds 0) :=
    hsub β hβ hβ_lt
  have hrange_ae :
      ∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop := by
    filter_upwards [hm1_ae] with x hx
    exact tendsto_treeRange_atTop_of_tendsto_condensateFraction_zero hx
  have hdepth_ae :
      ∀ᵐ x ∂P, Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop := by
    filter_upwards [ae_isWalk_sublinearTreeVRRW b (by omega) β a hβ, hrange_ae] with
      x ⟨hx0, hxstep⟩ hr
    exact (tendsto_treeMaxDepth_atTop_iff_tendsto_treeRange_atTop hx0 hxstep).mpr hr
  have hmean :
      Filter.Tendsto (fun t ↦ ∫ x, treeCondensateFraction x t ∂P) Filter.atTop (nhds 0) := by
    simpa [pow_one, integral_const, Measure.real, measure_univ] using
      tendsto_moment_of_ae_tendsto_condensateFraction P hm1_ae 1
  have hvar : Filter.Tendsto (fun t ↦
      ProbabilityTheory.variance (fun x ↦ treeCondensateFraction x t) P) Filter.atTop (nhds 0) := by
    have hvar_raw := tendsto_variance_of_ae_tendsto_condensateFraction P hm1_ae
    have hvar_zero :
        ProbabilityTheory.variance (fun _ : ℕ → TreeVertex b ↦ (0 : ℝ)) P = 0 := by
      rw [ProbabilityTheory.variance_eq_sub (memLp_const (0 : ℝ))]
      simp
    rwa [hvar_zero] at hvar_raw
  exact ⟨hm1_ae, hrange_ae, hdepth_ae, hmean, hvar,
    tendsto_condensateSusceptibility_div_time P hvar⟩

/-- **Supercritical occupation condensation with unbounded range**: under
`TreeVRRWCondensationConjecture b a` and `∀ β ≥ 0, TreeVRRWUnboundedRangeConjecture b a β`
(`2 ≤ b`, `0 < a < 1`), there exists `βc > 0` such that for every `β > βc`, the supercritical
measure `sublinearTreeVRRW b (by omega) β a _` assigns strictly positive probability to
trajectories having **both** a strictly positive limiting condensate fraction `liminf m₁(t) > 0`
**and** diverging visited range and maximum depth (`R(t) → ∞` and `D(t) → ∞`). -/
theorem supercritical_condensation_with_unbounded_range
    {b : ℕ} {a : ℝ} (hb : 2 ≤ b) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hcond : ProbabilityTheory.TreeVRRWCondensationConjecture b a)
    (hunb : ∀ β : ℝ, 0 ≤ β → ProbabilityTheory.TreeVRRWUnboundedRangeConjecture b a β) :
    ∃ βc : ℝ, ∃ (hβc : 0 < βc), ∀ β : ℝ, ∀ (hβ : βc < β),
      let P := sublinearTreeVRRW b (by omega) β a (hβc.trans hβ).le
      0 < P {x | 0 < Filter.liminf (fun t ↦ treeCondensateFraction x t) Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop} := by
  obtain ⟨βc, hβc_pos, _, hsup⟩ :=
    (ProbabilityTheory.treeVRRWCondensationConjecture_iff b a).mp hcond hb ha₀ ha₁
  refine ⟨βc, hβc_pos, fun β hβ ↦ ?_⟩
  dsimp only
  let P := sublinearTreeVRRW b (by omega) β a (hβc_pos.trans hβ).le
  have hpos_raw :
      0 < P {x | 0 < Filter.liminf (fun t ↦ treeCondensateFraction x t) Filter.atTop} :=
    hsup β hβ
  have hae_unb : ∀ᵐ x ∂P,
      Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop := by
    filter_upwards [ae_tendsto_treeRange_and_depth_of_unboundedRangeConjecture hb ha₀ ha₁
      (hβc_pos.trans hβ).le (hunb β (hβc_pos.trans hβ).le)] with x hx
    exact ⟨hx.1, hx.2.1⟩
  have hset_ae :
      ({x | 0 < Filter.liminf (fun t ↦ treeCondensateFraction x t) Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeRange x t) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun t ↦ treeMaxDepth x t) Filter.atTop Filter.atTop} :
        Set (ℕ → TreeVertex b)) =ᵐ[P]
      {x | 0 < Filter.liminf (fun t ↦ treeCondensateFraction x t) Filter.atTop} := by
    filter_upwards [hae_unb] with x ⟨hr, hd⟩
    simp [hr, hd]
  rwa [measure_congr hset_ae]

/-- **One-dimensional Chen–Kozma upper-interval contrast**: for
`1 / 2 ≤ a < 1`, `0 < β`, and `2 ≤ b`, assuming
`ProbabilityTheory.ChenKozmaUpperIntervalConjecture a β` and
`ProbabilityTheory.TreeVRRWCondensationConjecture b a`:
1. on the integer line `ℤ` (`SimpleGraph.intLineGraph`), every site is visited infinitely often
   almost surely, whereas
2. on the regular tree `T_b` (`rootedTree b`), there exists a sharp positive threshold `βc > 0`
   separating subcritical spreading (`0 ≤ β' < βc`) from supercritical condensation (`βc < β'`). -/
theorem chenKozma_upperInterval_contrast_tree
    {b : ℕ} {a β : ℝ} (hb : 2 ≤ b) (ha₀ : 1 / 2 ≤ a) (ha₁ : a < 1) (hβ : 0 < β)
    (hck : ProbabilityTheory.ChenKozmaUpperIntervalConjecture a β)
    (hcond : ProbabilityTheory.TreeVRRWCondensationConjecture b a) :
    (∀ᵐ x ∂ProbabilityTheory.vrrwPathMeasure SimpleGraph.intLineGraph
        (fun v ↦ SimpleGraph.degree_intLineGraph v ▸ Nat.zero_lt_two)
        (fun n : ℕ ↦ 1 + β * (n : ℝ) ^ a)
        (fun n ↦ ProbabilityTheory.sublinearVRRWWeight_pos hβ.le a n) (0 : ℤ),
        ∀ v : ℤ, ∃ᶠ t in Filter.atTop, x t = v) ∧
      (∃ βc : ℝ, ∃ (hβc : 0 < βc),
        (∀ β' : ℝ, ∀ (hβ' : 0 ≤ β'), β' < βc →
          ∀ᵐ x ∂sublinearTreeVRRW b (by omega) β' a hβ',
            Filter.Tendsto (fun t ↦ treeCondensateFraction x t) Filter.atTop (nhds 0)) ∧
        (∀ β' : ℝ, ∀ (hβ'_gt : βc < β'),
          0 < sublinearTreeVRRW b (by omega) β' a (hβc.trans hβ'_gt).le
            {x | 0 < Filter.liminf (fun t ↦ treeCondensateFraction x t) Filter.atTop})) := by
  have ha_pos : 0 < a := by linarith
  have h1d := (ProbabilityTheory.chenKozmaUpperIntervalConjecture_iff a β).mp hck ha₀ ha₁ hβ
  obtain ⟨βc, hβc, hsub, hsup⟩ :=
    (ProbabilityTheory.treeVRRWCondensationConjecture_iff b a).mp hcond hb ha_pos ha₁
  exact ⟨h1d, βc, hβc, fun β' hβ' hlt ↦ hsub β' hβ' hlt, fun β' hgt ↦ hsup β' hgt⟩

end ConditionalConjectureCorollaries

/-! ### 7. Non-Vacuity Benchmarks on Binary/Regular Trees and Fluctuating Frontier Visits -/

section Benchmarks

/-- Concrete frontier threshold benchmark on the binary tree `T_2`
(`b = 2`, `a = 1 / 2`, `β = 1 / 2`):
- `criticalVisitCount (1 / 2) (1 / 2) 2 = 4`,
- at `nParent = 3 < 4`, `frontierEffectiveBias (1 / 2) (1 / 2) 3 = (1 + √3) / 2 < 2` and the
  effective frontier walk is transient,
- at `nParent = 4 ≥ 4`, `frontierEffectiveBias (1 / 2) (1 / 2) 4 = 2` and the effective frontier
  walk is recurrent. -/
theorem benchmark_frontier_threshold_binary :
    criticalVisitCount (1 / 2) (1 / 2) 2 = 4 ∧
      (ProbabilityTheory.biasedTreeWalkKernel 2 (by omega)
        (frontierEffectiveBias (1 / 2) (1 / 2) 3)
        (frontierEffectiveBias_pos (by norm_num) (1 / 2) 3)).IsTransient (treeRoot 2) ∧
      (ProbabilityTheory.biasedTreeWalkKernel 2 (by omega)
        (frontierEffectiveBias (1 / 2) (1 / 2) 4)
        (frontierEffectiveBias_pos (by norm_num) (1 / 2) 4)).IsRecurrent (treeRoot 2) := by
  have hcrit : criticalVisitCount (1 / 2) (1 / 2) 2 = 4 := by
    rw [criticalVisitCount_def]
    have hbase : (((2 : ℕ) : ℝ) - 1) / (1 / 2 : ℝ) = 2 := by norm_num
    have hexp : 1 / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]
    norm_num
  have htr : (ProbabilityTheory.biasedTreeWalkKernel 2 (by omega)
      (frontierEffectiveBias (1 / 2) (1 / 2) 3)
      (frontierEffectiveBias_pos (by norm_num) (1 / 2) 3)).IsTransient (treeRoot 2) := by
    rw [isTransient_frontierWalk_iff (by omega) (by norm_num) (by norm_num) 3 (treeRoot 2), hcrit]
    norm_num
  have hrec : (ProbabilityTheory.biasedTreeWalkKernel 2 (by omega)
      (frontierEffectiveBias (1 / 2) (1 / 2) 4)
      (frontierEffectiveBias_pos (by norm_num) (1 / 2) 4)).IsRecurrent (treeRoot 2) := by
    rw [isRecurrent_frontierWalk_iff (by omega) (by norm_num) (by norm_num) 4 (treeRoot 2), hcrit]
    norm_num
  exact ⟨hcrit, htr, hrec⟩

/-- Concrete branching-number `(b - 1)` collapse benchmark for `mBar = 1 / 4`, `a = 1 / 2` across
`b ∈ {2, 3, 4}`: `β_c(1 / 2, b)` equals `2, 4, 6` while all rescaled ratios collapse to `2`. -/
theorem benchmark_branching_collapse :
    criticalBeta (1 / 4) (1 / 2) 2 = 2 ∧
      criticalBeta (1 / 4) (1 / 2) 3 = 4 ∧
      criticalBeta (1 / 4) (1 / 2) 4 = 6 ∧
      rescaledCriticalRatio (criticalBeta (1 / 4) (1 / 2) 2) 2 = 2 ∧
      rescaledCriticalRatio (criticalBeta (1 / 4) (1 / 2) 4) 4 = 2 := by
  have hhalf : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hinv : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 2 := by
    rw [hhalf]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [criticalBeta_def, hhalf]; norm_num
  · rw [criticalBeta_def, hhalf]; norm_num
  · rw [criticalBeta_def, hhalf]; norm_num
  · rw [rescaledCriticalRatio_criticalBeta (by norm_num) (1 / 2) (by omega), hinv]
  · rw [rescaledCriticalRatio_criticalBeta (by norm_num) (1 / 2) (by omega), hinv]

/-- Non-vacuity witness for `effectiveScale_lt_expectedVisits_of_not_ae_const`: on the two-point
frontier parent visit distribution `P = (1 / 2) • δ_1 + (1 / 2) • δ_8` at `a = 2 / 3`, `b = 2`,
the random variable `N = id` satisfies every hypothesis of
`effectiveScale_lt_expectedVisits_of_not_ae_const`, yielding strict concavity gap
`∫ x ^ (2 / 3) < (∫ x) ^ (2 / 3)`, strict scale gap `(∫ x ^ (2 / 3)) ^ (1 / (2 / 3)) < ∫ x`,
and strict critical reinforcement gap
`criticalBeta (∫ x) (2 / 3) 2 < criticalBeta ((∫ x ^ (2 / 3)) ^ (1 / (2 / 3))) (2 / 3) 2`. -/
theorem benchmark_jensen_frontier_fluctuation (P : Measure ℝ)
    (hP : P = (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 8) :
    IsProbabilityMeasure P ∧
      ∫ x, x ^ (2 / 3 : ℝ) ∂P < (∫ x, x ∂P) ^ (2 / 3 : ℝ) ∧
      (∫ x, x ^ (2 / 3 : ℝ) ∂P) ^ (1 / (2 / 3 : ℝ)) < ∫ x, x ∂P ∧
      criticalBeta (∫ x, x ∂P) (2 / 3) 2 <
        criticalBeta ((∫ x, x ^ (2 / 3 : ℝ) ∂P) ^ (1 / (2 / 3 : ℝ))) (2 / 3) 2 := by
  let μ₁ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let μ₂ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (8 : ℝ)
  have hP' : P = μ₁ + μ₂ := hP
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hP']
    change μ₁ Set.univ + μ₂ Set.univ = 1
    simp only [μ₁, μ₂, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hnonneg : ∀ᵐ x ∂P, 0 ≤ x := by
    rw [hP', ae_iff]
    change μ₁ {x : ℝ | ¬ 0 ≤ x} + μ₂ {x : ℝ | ¬ 0 ≤ x} = 0
    simp [μ₁, μ₂]
  have hhalf_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hint1 : Integrable (fun x : ℝ ↦ x) P := by
    rw [hP']
    have h1 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
    have h8 : Integrable (fun x : ℝ ↦ x) (Measure.dirac (8 : ℝ)) := integrable_dirac (by simp)
    exact (h1.smul_measure hhalf_ne_top).add_measure (h8.smul_measure hhalf_ne_top)
  have hinta : Integrable (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) P := by
    rw [hP']
    have h1 : Integrable (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) (Measure.dirac (1 : ℝ)) :=
      integrable_dirac (by simp)
    have h8 : Integrable (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) (Measure.dirac (8 : ℝ)) :=
      integrable_dirac (by simp)
    exact (h1.smul_measure hhalf_ne_top).add_measure (h8.smul_measure hhalf_ne_top)
  have hnot_const : ¬ ∃ c : ℝ, (fun x : ℝ ↦ x) =ᵐ[P] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    rw [hP'] at hc
    change ∀ᵐ x : ℝ ∂(μ₁ + μ₂), x = c at hc
    rw [ae_iff] at hc
    have hmeas : MeasurableSet {x : ℝ | x ≠ c} := measurableSet_singleton c |>.compl
    have hzero : μ₁ {x : ℝ | x ≠ c} + μ₂ {x : ℝ | x ≠ c} = 0 := hc
    have h1_not : ¬ ((1 : ℝ) ≠ c) := fun h ↦ by
      have h1_pos : 0 < μ₁ {x : ℝ | x ≠ c} + μ₂ {x : ℝ | x ≠ c} := by
        simp [μ₁, Measure.dirac_apply' _ hmeas, h]
      exact h1_pos.ne' hzero
    have h8_not : ¬ ((8 : ℝ) ≠ c) := fun h ↦ by
      have h8_pos : 0 < μ₁ {x : ℝ | x ≠ c} + μ₂ {x : ℝ | x ≠ c} := by
        simp [μ₂, Measure.dirac_apply' _ hmeas, h]
      exact h8_pos.ne' hzero
    have h18 : (1 : ℝ) = 8 := (not_not.mp h1_not).trans (not_not.mp h8_not).symm
    norm_num at h18
  have hres := @effectiveScale_lt_expectedVisits_of_not_ae_const ℝ _ P hprob (2 / 3 : ℝ)
    (by norm_num) (by norm_num) (fun x : ℝ ↦ x) hnonneg hint1 hinta hnot_const
  exact ⟨hprob, hres.1, hres.2.2.2.1, hres.2.2.2.2 2 (by omega)⟩

end Benchmarks

end Papers.arxiv_2607_16971

end
