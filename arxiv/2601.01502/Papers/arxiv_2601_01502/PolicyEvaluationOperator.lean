module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milind Nakul, Tianjiao Li, Ashwin
   Pananjady, "Multiscale replay: A robust algorithm for stochastic variational inequalities
   with a Markovian buffer", arXiv:2601.01502, https://arxiv.org/abs/2601.01502. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2601_01502.Defs

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Policy Evaluation in Reinforcement Learning: MRP, Projected Bellman VI, and TD Operator

This module formalizes the reinforcement learning Markov reward process setup, Bellman and
projected Bellman equations, stationary `L²(π)` transition contraction, Lipschitz and
strong-monotonicity regularity of the projected Bellman operator on `rlWeightedGram`, the
counterexample to unweighted Gram strong monotonicity, and the stochastic temporal-difference
operator (stationary expectation, parameter Lipschitzness, and state-dependent noise variance) from
Nakul, Li, and Pananjady, *"Multiscale replay: A robust algorithm for stochastic variational
inequalities with a Markovian buffer"* (`arXiv:2601.01502`).

## Main declarations

- **Markov reward process and Bellman contraction**: `rlExpectedReward`, `rlBellmanOp`,
  `rlTrueValue`, `rlBellmanOp_rlTrueValue`, `eq_rlTrueValue_of_bellman`, `rlTransition_piL2_le`,
  `rlBellmanOp_piL2_contraction`.
- **Feature Gram matrices and projected Bellman operator**: `rlFeatureMatrix`, `rlUnweightedGram`,
  `rlWeightedGram`, `rlWeightedGram_posDef_of_linearIndependent`, `rlOperator`,
  `rlOperator_eq_matrix`, `rlOperator_stronglyMonotone`, `rlOperator_lipschitz`, `rlFixedPoint`,
  `rlOperator_rlFixedPoint`, `rlFixedPoint_isVISolution`, `erratum_rl_cov_matrix_counterexample`.
- **Stochastic TD operator and conditional variance**: `RLRawSample`, `RLSample`,
  `rlStochOperator`, `rlStationaryPairMeasure`, `rlStationarySampleMeasure`,
  `isProbabilityMeasure_rlStationarySampleMeasure`, `integral_rlStochOperator_stationary`,
  `rlStochOperator_lipschitz1`, `rlNoiseSigma`, `rlNoiseZeta`, `rl_hasStateDependentNoise`.

## Source correspondence

- `\label{sec:RL}`: `rlExpectedReward`, `rlBellmanOp`, `rlTrueValue`,
  `rlTransition_piL2_le`, `rlFeatureMatrix`, `rlUnweightedGram`, `rlWeightedGram`, `rlOperator`,
  `rlOperator_eq_matrix`, `rlOperator_lipschitz`, `rlOperator_stronglyMonotone`, `rlFixedPoint`,
  `rlStochOperator`.
- `\label{sec:pf_corollary_RL_1}` (Lipschitz and conditional noise bounds):
  `rlStochOperator_lipschitz1`, `rlNoiseSigma`, `rlNoiseZeta`, `rl_hasStateDependentNoise`.

## Formalization Notes

**Stationary weighting of the feature Gram matrix (`arXiv:2601.01502`, `\label{sec:RL}` and
`\label{corollary:RL_1}`)**: The text defines `Q_{i,j} := ⟨ψ_i, ψ_j⟩` with the unweighted
Euclidean inner product (`rlUnweightedGram`), while `F(θ) = Ψ Π (I - γ P) Ψᵀ θ - Ψ Π r` weights
state inner products by `Π = diag(π)`. Its Lipschitz and strong-monotonicity moduli are governed by
`Q_π = Ψ Π Ψᵀ` (`rlWeightedGram π ψ`), matching `Q = I` when the basis is `Π`-orthonormal.
`erratum_rl_cov_matrix_counterexample` constructs an ergodic `2`-state MRP with `Q = 1` where `F`
fails `(1 - γ) * λ_min(Q)`-strong monotonicity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Finset Matrix
open scoped InnerProductSpace MeasureTheory Topology ENNReal NNReal ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_01502

/-! ### Markov Reward Process, Bellman Fixed Point, and Stationary `L²(π)` Contraction -/

section MarkovRewardProcess

variable {S : Type*} [Fintype S]

/-- Expected one-step instantaneous reward `r(s) = ∑ s', R s s' * P s s'` of a Markov reward
process at state `s`. -/
def rlExpectedReward (P : Matrix S S ℝ) (R : S → S → ℝ) (s : S) : ℝ :=
  ∑ s', R s s' * P s s'

/-- Definitional expansion of `rlExpectedReward`. -/
theorem rlExpectedReward_def (P : Matrix S S ℝ) (R : S → S → ℝ) :
    rlExpectedReward P R = fun s ↦ ∑ s', R s s' * P s s' := by rfl

/-- Evaluation lemma for `rlExpectedReward`. -/
@[simp, grind =]
theorem rlExpectedReward_apply (P : Matrix S S ℝ) (R : S → S → ℝ) (s : S) :
    rlExpectedReward P R s = ∑ s', R s s' * P s s' := by rfl

/-- Policy-evaluation Bellman operator `(T v)(s) = r(s) + γ * (P *ᵥ v)(s)` of a Markov reward
process `(S, P, R, γ)`. -/
def rlBellmanOp (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  rlExpectedReward P R + γ • (P *ᵥ v)

/-- Definitional expansion of `rlBellmanOp`. -/
theorem rlBellmanOp_def (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (v : S → ℝ) :
    rlBellmanOp P R γ v = rlExpectedReward P R + γ • (P *ᵥ v) := by rfl

/-- Evaluation lemma for `rlBellmanOp`. -/
@[simp, grind =]
theorem rlBellmanOp_apply (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    rlBellmanOp P R γ v s = rlExpectedReward P R s + γ * (P *ᵥ v) s := by rfl

/-- Difference of two Bellman evaluations equals `γ • (P *ᵥ (v₁ - v₂))`. -/
theorem rlBellmanOp_sub (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (v₁ v₂ : S → ℝ) :
    rlBellmanOp P R γ v₁ - rlBellmanOp P R γ v₂ = γ • (P *ᵥ (v₁ - v₂)) := by
  ext s; simp [rlBellmanOp_apply, Matrix.mulVec_sub, mul_sub]

private lemma rowStochastic_mulVec_norm_le {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1) (v : S → ℝ) (s : S) :
    |(P *ᵥ v) s| ≤ ‖v‖ := by
  calc |(P *ᵥ v) s| ≤ ∑ s', |P s s' * v s'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', P s s' * |v s'| := Finset.sum_congr rfl fun s' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP_nonneg s s')]
    _ ≤ ∑ s', P s s' * ‖v‖ := Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s') (hP_nonneg s s')
    _ = ‖v‖ := by rw [← Finset.sum_mul, hP_sum s, one_mul]

private lemma rowStochastic_pow_mulVec_norm_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (t : ℕ) (v : S → ℝ) (s : S) : |((P ^ t) *ᵥ v) s| ≤ ‖v‖ := by
  induction t generalizing v s with
  | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s
  | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (rowStochastic_mulVec_norm_le hP_nonneg hP_sum ((P ^ t) *ᵥ v) s).trans
        ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun s' ↦ by
          simpa only [Real.norm_eq_abs] using ih v s')

/-- Infinite-horizon discounted value function
`v*(s) = ∑' t : ℕ, γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s` of a Markov reward process. -/
def rlTrueValue [DecidableEq S] (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s

/-- Definitional expansion of `rlTrueValue`. -/
theorem rlTrueValue_def [DecidableEq S] (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ) (s : S) :
    rlTrueValue P R γ s = ∑' t : ℕ, γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s := by rfl

private lemma summable_rlTrueValue_term [DecidableEq S] {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    Summable (fun t : ℕ ↦ γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right
    ‖rlExpectedReward P R‖) fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_mul_of_nonneg_left
    (rowStochastic_pow_mulVec_norm_le hP_nonneg hP_sum t (rlExpectedReward P R) s)
    (pow_nonneg hγ0 t)

/-- The infinite-horizon discounted value function `rlTrueValue P R γ` satisfies the Bellman
fixed-point equation `rlBellmanOp P R γ v* = v*` when `P` is row-stochastic and `0 ≤ γ < 1`. -/
theorem rlBellmanOp_rlTrueValue [DecidableEq S] {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rlBellmanOp P R γ (rlTrueValue P R γ) = rlTrueValue P R γ := by
  ext s
  rw [rlTrueValue_def, (summable_rlTrueValue_term hP_nonneg hP_sum R hγ0 hγ1 s).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Matrix.one_mulVec, rlBellmanOp_apply]
  congr 1
  have hmul : (P *ᵥ rlTrueValue P R γ) s =
      ∑' t : ℕ, γ ^ t * ((P ^ (t + 1)) *ᵥ rlExpectedReward P R) s := by
    change ∑ s', P s s' * ∑' t : ℕ, γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s' = _
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun s' _ ↦
      (summable_rlTrueValue_term hP_nonneg hP_sum R hγ0 hγ1 s').mul_left (P s s')]
    refine tsum_congr fun t ↦ ?_
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ s', P s s' * (γ ^ t * ((P ^ t) *ᵥ rlExpectedReward P R) s') =
      γ ^ t * ∑ s', P s s' * ((P ^ t) *ᵥ rlExpectedReward P R) s'
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, ← tsum_mul_left]
  exact tsum_congr fun t ↦ by rw [pow_succ']; ring

/-- Uniqueness of the Bellman fixed point: any `v : S → ℝ` satisfying `rlBellmanOp P R γ v = v`
under `0 ≤ γ < 1` and row-stochastic `P` coincides with `rlTrueValue P R γ`. -/
theorem eq_rlTrueValue_of_bellman [DecidableEq S] {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    {R : S → S → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : rlBellmanOp P R γ v = v) : v = rlTrueValue P R γ := by
  have hdiff : v - rlTrueValue P R γ = γ • (P *ᵥ (v - rlTrueValue P R γ)) := by
    rw [← rlBellmanOp_sub P R γ, hv, rlBellmanOp_rlTrueValue hP_nonneg hP_sum R hγ0 hγ1]
  have hnorm : ‖v - rlTrueValue P R γ‖ ≤ γ * ‖v - rlTrueValue P R γ‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))).mpr fun s ↦ ?_
    have hs : (v - rlTrueValue P R γ) s = γ * (P *ᵥ (v - rlTrueValue P R γ)) s := congrFun hdiff s
    rw [Real.norm_eq_abs, hs, abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left
      (rowStochastic_mulVec_norm_le hP_nonneg hP_sum (v - rlTrueValue P R γ) s) hγ0
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (v - rlTrueValue P R γ)]) (norm_nonneg _)))

/-- Stationary `L²(π)` nonexpansiveness of a row-stochastic transition matrix `P`: if `π ≥ 0`
satisfies `π P = π` (`Matrix.vecMul π P = π`), then
`∑ s, π s * ((P *ᵥ v) s) ^ 2 ≤ ∑ s, π s * (v s) ^ 2` for every `v : S → ℝ`. -/
theorem rlTransition_piL2_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π) (v : S → ℝ) :
    ∑ s, π s * ((P *ᵥ v) s) ^ 2 ≤ ∑ s, π s * (v s) ^ 2 := by
  have hrow : ∀ s, ((P *ᵥ v) s) ^ 2 ≤ ∑ s', P s s' * (v s') ^ 2 := fun s ↦ by
    have hrew : (P *ᵥ v) s = ∑ s', Real.sqrt (P s s') * (Real.sqrt (P s s') * v s') :=
      Finset.sum_congr rfl fun s' _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hP_nonneg s s')]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s' ↦ Real.sqrt (P s s')) (fun s' ↦ Real.sqrt (P s s') * v s')
    have h1 : ∑ s', Real.sqrt (P s s') ^ 2 = 1 := by
      rw [← hP_sum s]; exact Finset.sum_congr rfl fun s' _ ↦ Real.sq_sqrt (hP_nonneg s s')
    have h2 : ∑ s', (Real.sqrt (P s s') * v s') ^ 2 = ∑ s', P s s' * (v s') ^ 2 :=
      Finset.sum_congr rfl fun s' _ ↦ by rw [mul_pow, Real.sq_sqrt (hP_nonneg s s')]
    rw [hrew]; rwa [h1, one_mul, h2] at hcs
  calc ∑ s, π s * ((P *ᵥ v) s) ^ 2
      ≤ ∑ s, π s * ∑ s', P s s' * (v s') ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hrow s) (hπ_nonneg s)
    _ = ∑ s', (∑ s, π s * P s s') * (v s') ^ 2 := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ s', π s' * (v s') ^ 2 := Finset.sum_congr rfl fun s' _ ↦ by
        simpa only [Matrix.vecMul, dotProduct] using congrArg (· * (v s') ^ 2) (congrFun hπ_stat s')

/-- Stationary `L²(π)` `γ`-contraction of the Bellman operator `rlBellmanOp P R γ`. -/
theorem rlBellmanOp_piL2_contraction {P : Matrix S S ℝ} {π : S → ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) (γ : ℝ) (v₁ v₂ : S → ℝ) :
    ∑ s, π s * (rlBellmanOp P R γ v₁ s - rlBellmanOp P R γ v₂ s) ^ 2 ≤
      γ ^ 2 * ∑ s, π s * (v₁ s - v₂ s) ^ 2 := by
  calc ∑ s, π s * (rlBellmanOp P R γ v₁ s - rlBellmanOp P R γ v₂ s) ^ 2
      = γ ^ 2 * ∑ s, π s * ((P *ᵥ (v₁ - v₂)) s) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : rlBellmanOp P R γ v₁ s - rlBellmanOp P R γ v₂ s = γ * (P *ᵥ (v₁ - v₂)) s :=
          congrFun (rlBellmanOp_sub P R γ v₁ v₂) s
        rw [hs, mul_pow]; ring
    _ ≤ γ ^ 2 * ∑ s, π s * (v₁ s - v₂ s) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (rlTransition_piL2_le hP_nonneg hP_sum hπ_nonneg hπ_stat (v₁ - v₂)) (sq_nonneg γ)

end MarkovRewardProcess

/-! ### Feature Gram Matrices, Projected Bellman Operator, and Regularity -/

section ProjectedBellman

section FeatureMatrixDef

variable {S : Type*} {d : ℕ}

/-- Feature matrix `Ψ ∈ ℝ^{d × S}` with entries `Ψ i s = ψ s i`. -/
def rlFeatureMatrix (ψ : S → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) S ℝ :=
  Matrix.of fun i s ↦ ψ s i

/-- Evaluation lemma for `rlFeatureMatrix`. -/
@[simp, grind =]
theorem rlFeatureMatrix_apply (ψ : S → EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : S) :
    rlFeatureMatrix ψ i s = ψ s i := by rfl

end FeatureMatrixDef

variable {S : Type*} [Fintype S] {d : ℕ}

/-- Unweighted feature Gram matrix `Q = Ψ Ψᵀ ∈ ℝ^{d × d}` with entries
`Q i j = ∑ s, ψ s i * ψ s j`. -/
def rlUnweightedGram (ψ : S → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ s, ψ s i * ψ s j

/-- Definitional expansion of `rlUnweightedGram`. -/
theorem rlUnweightedGram_def (ψ : S → EuclideanSpace ℝ (Fin d)) :
    rlUnweightedGram ψ = Matrix.of fun i j ↦ ∑ s, ψ s i * ψ s j := by rfl

/-- Evaluation lemma for `rlUnweightedGram`. -/
@[simp, grind =]
theorem rlUnweightedGram_apply (ψ : S → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rlUnweightedGram ψ i j = ∑ s, ψ s i * ψ s j := by rfl

/-- Unweighted Gram matrix factorization `rlUnweightedGram ψ = Ψ * Ψᵀ`. -/
theorem rlUnweightedGram_eq_mul_transpose (ψ : S → EuclideanSpace ℝ (Fin d)) :
    rlUnweightedGram ψ = rlFeatureMatrix ψ * (rlFeatureMatrix ψ)ᵀ := by
  ext i j; simp [Matrix.mul_apply]

/-- Symmetry (`IsHermitian`) of `rlUnweightedGram ψ`. -/
theorem rlUnweightedGram_isHermitian (ψ : S → EuclideanSpace ℝ (Fin d)) :
    (rlUnweightedGram ψ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, rlUnweightedGram_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Stationary-weighted feature Gram matrix `Q_π = Ψ Π Ψᵀ ∈ ℝ^{d × d}` with entries
`Q_π i j = ∑ s, π s * (ψ s i * ψ s j)`. -/
def rlWeightedGram (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ s, π s * (ψ s i * ψ s j)

/-- Definitional expansion of `rlWeightedGram`. -/
theorem rlWeightedGram_def (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d)) :
    rlWeightedGram π ψ = Matrix.of fun i j ↦ ∑ s, π s * (ψ s i * ψ s j) := by rfl

/-- Evaluation lemma for `rlWeightedGram`. -/
@[simp, grind =]
theorem rlWeightedGram_apply (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rlWeightedGram π ψ i j = ∑ s, π s * (ψ s i * ψ s j) := by rfl

/-- Matrix factorization `rlWeightedGram π ψ = Ψ * diagonal π * Ψᵀ`. -/
theorem rlWeightedGram_eq_mul_diagonal_transpose [DecidableEq S] (π : S → ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) :
    rlWeightedGram π ψ = rlFeatureMatrix ψ * Matrix.diagonal π * (rlFeatureMatrix ψ)ᵀ := by
  ext i j; rw [Matrix.mul_apply]
  simp only [rlWeightedGram_apply, Matrix.mul_diagonal, rlFeatureMatrix_apply,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Symmetry (`IsHermitian`) of `rlWeightedGram π ψ`. -/
theorem rlWeightedGram_isHermitian (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d)) :
    (rlWeightedGram π ψ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, rlWeightedGram_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear form identity `⟪θ₁, Q_π θ₂⟫_ℝ = ∑ s, π s * (⟪ψ s, θ₁⟫_ℝ * ⟪ψ s, θ₂⟫_ℝ)`. -/
theorem rlWeightedGram_inner_eq (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ₁, (rlWeightedGram π ψ).toEuclideanLin θ₂⟫_ℝ =
      ∑ s, π s * (⟪ψ s, θ₁⟫_ℝ * ⟪ψ s, θ₂⟫_ℝ) := by
  change ⟪θ₁, Matrix.toEuclideanCLM (𝕜 := ℝ) (rlWeightedGram π ψ) θ₂⟫_ℝ = _
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, rlWeightedGram_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin d, θ₁.ofLp i * ∑ j : Fin d, (∑ s, π s * (ψ s i * ψ s j)) * θ₂.ofLp j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ s, π s * ((θ₁.ofLp i * ψ s i) * (θ₂.ofLp j * ψ s j)) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ s, ∑ i : Fin d, ∑ j : Fin d, π s * ((θ₁.ofLp i * ψ s i) * (θ₂.ofLp j * ψ s j)) := by
        calc ∑ i : Fin d, ∑ j : Fin d, ∑ s, _
            = ∑ i : Fin d, ∑ s, ∑ j : Fin d, _ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s, ∑ i : Fin d, ∑ j : Fin d, _ := Finset.sum_comm
    _ = ∑ s, π s * ((∑ i : Fin d, θ₁.ofLp i * ψ s i) * (∑ j : Fin d, θ₂.ofLp j * ψ s j)) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

/-- Quadratic form identity `⟪θ, Q_π θ⟫_ℝ = ∑ s, π s * ⟪ψ s, θ⟫_ℝ ^ 2`. -/
theorem rlWeightedGram_quad_eq (π : S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ⟪θ, (rlWeightedGram π ψ).toEuclideanLin θ⟫_ℝ = ∑ s, π s * ⟪ψ s, θ⟫_ℝ ^ 2 := by
  rw [rlWeightedGram_inner_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `rlWeightedGram π ψ` under nonnegative weights `π ≥ 0`. -/
theorem rlWeightedGram_posSemidef {π : S → ℝ} (hπ : ∀ s, 0 ≤ π s)
    (ψ : S → EuclideanSpace ℝ (Fin d)) : (rlWeightedGram π ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rlWeightedGram_isHermitian π ψ, fun x ↦ ?_⟩
  let xLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hquad := rlWeightedGram_quad_eq π ψ xLp
  change ⟪xLp, Matrix.toEuclideanCLM (𝕜 := ℝ) (rlWeightedGram π ψ) xLp⟫_ℝ = _ at hquad
  rw [Matrix.inner_toEuclideanCLM] at hquad
  change 0 ≤ star x ⬝ᵥ rlWeightedGram π ψ *ᵥ x; rw [star_trivial]
  change 0 ≤ xLp.ofLp ⬝ᵥ rlWeightedGram π ψ *ᵥ xLp.ofLp
  rw [hquad]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (sq_nonneg _)

/-- Positive definiteness of `rlWeightedGram π ψ` when `π` has strictly positive entries and the
feature coordinate functions `i ↦ (s ↦ ψ s i)` are linearly independent. -/
theorem rlWeightedGram_posDef_of_linearIndependent {π : S → ℝ} (hπ : ∀ s, 0 < π s)
    {ψ : S → EuclideanSpace ℝ (Fin d)}
    (hlin : LinearIndependent ℝ (fun (i : Fin d) (s : S) ↦ ψ s i)) :
    (rlWeightedGram π ψ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (rlWeightedGram_isHermitian π ψ).isSymm
    fun x hx ↦ ?_
  let xLp : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hquad := rlWeightedGram_quad_eq π ψ xLp
  change ⟪xLp, Matrix.toEuclideanCLM (𝕜 := ℝ) (rlWeightedGram π ψ) xLp⟫_ℝ = _ at hquad
  rw [Matrix.inner_toEuclideanCLM] at hquad
  change 0 < xLp.ofLp ⬝ᵥ rlWeightedGram π ψ *ᵥ xLp.ofLp
  rw [hquad]
  have hne : (∑ i : Fin d, x i • (fun s : S ↦ ψ s i)) ≠ 0 :=
    fun h0 ↦ hx (funext (Fintype.linearIndependent_iff.mp hlin x h0))
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, (∑ i : Fin d, x i • (fun s : S ↦ ψ s i)) s₀ ≠ 0 := by
    by_contra ha; push Not at ha; exact hne (funext ha)
  have hin : ⟪ψ s₀, xLp⟫_ℝ ≠ 0 := by
    rw [PiLp.inner_apply]
    simpa only [xLp, WithLp.ofLp_toLp, Finset.sum_apply, Pi.smul_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul] using hs₀
  exact Finset.sum_pos' (fun s _ ↦ mul_nonneg (hπ s).le (sq_nonneg _))
    ⟨s₀, Finset.mem_univ s₀, mul_pos (hπ s₀) (sq_pos_of_ne_zero hin)⟩

/-- Projected Bellman variational inequality operator
`F(θ) = ∑ s, π s • ((⟪ψ s, θ⟫_ℝ - r(s) - γ * ∑ s', P s s' * ⟪ψ s', θ⟫_ℝ) • ψ s)`, corresponding
to `Ψ Π (Ψᵀ θ - r - γ P Ψᵀ θ)` on `EuclideanSpace ℝ (Fin d)`. -/
def rlOperator (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ s, π s • ((⟪ψ s, θ⟫_ℝ - rlExpectedReward P R s - γ * ∑ s', P s s' * ⟪ψ s', θ⟫_ℝ) • ψ s)

/-- Definitional expansion of `rlOperator`. -/
theorem rlOperator_def (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    rlOperator π P R γ ψ θ =
      ∑ s, π s • ((⟪ψ s, θ⟫_ℝ - rlExpectedReward P R s -
        γ * ∑ s', P s s' * ⟪ψ s', θ⟫_ℝ) • ψ s) := by rfl

/-- Decomposition of `rlOperator` isolating `(rlWeightedGram π ψ).toEuclideanLin θ`. -/
theorem rlOperator_eq_weightedGram_sub (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    rlOperator π P R γ ψ θ =
      (rlWeightedGram π ψ).toEuclideanLin θ -
        ∑ s, π s • (rlExpectedReward P R s • ψ s) -
        γ • ∑ s, π s • ((∑ s', P s s' * ⟪ψ s', θ⟫_ℝ) • ψ s) := by
  ext i
  have hQ : ((rlWeightedGram π ψ).toEuclideanLin θ) i =
      ∑ s, π s * (⟪ψ s, θ⟫_ℝ * ψ s i) := by
    change ((rlWeightedGram π ψ) *ᵥ θ.ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, rlWeightedGram_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    calc ∑ j : Fin d, (∑ s, π s * (ψ s i * ψ s j)) * θ.ofLp j
        = ∑ j : Fin d, ∑ s, π s * ((θ.ofLp j * ψ s j) * ψ s i) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ s, π s * ((∑ j : Fin d, θ.ofLp j * ψ s j) * ψ s i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, Finset.sum_mul]
  rw [rlOperator_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hQ]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix-vector formulation `rlOperator π P R γ ψ θ = Ψ Π (Ψᵀ θ - r - γ P Ψᵀ θ)` connecting
`rlOperator` to `(rlWeightedGram π ψ)` and the projected Bellman equation. -/
theorem rlOperator_eq_matrix [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ)
    (γ : ℝ) (ψ : S → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    (rlOperator π P R γ ψ θ).ofLp =
      (rlFeatureMatrix ψ * Matrix.diagonal π) *ᵥ
        ((rlFeatureMatrix ψ)ᵀ *ᵥ θ.ofLp - rlExpectedReward P R -
          γ • (P *ᵥ ((rlFeatureMatrix ψ)ᵀ *ᵥ θ.ofLp))) ∧
    (rlOperator π P R γ ψ θ = 0 ↔
      rlWeightedGram π ψ *ᵥ θ.ofLp =
        (rlFeatureMatrix ψ * Matrix.diagonal π) *ᵥ rlExpectedReward P R +
          γ • ((rlFeatureMatrix ψ * Matrix.diagonal π * P * (rlFeatureMatrix ψ)ᵀ) *ᵥ θ.ofLp)) := by
  have hpsiT : (rlFeatureMatrix ψ)ᵀ *ᵥ θ.ofLp = fun s ↦ ⟪ψ s, θ⟫_ℝ := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, rlFeatureMatrix_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hvec : (rlOperator π P R γ ψ θ).ofLp =
      (rlFeatureMatrix ψ * Matrix.diagonal π) *ᵥ
        ((rlFeatureMatrix ψ)ᵀ *ᵥ θ.ofLp - rlExpectedReward P R -
          γ • (P *ᵥ ((rlFeatureMatrix ψ)ᵀ *ᵥ θ.ofLp))) := by
    ext i; rw [rlOperator_def, hpsiT]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.mul_diagonal, rlFeatureMatrix_apply, Pi.sub_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hvec, ?_⟩
  rw [← WithLp.ofLp_eq_zero, hvec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
    rlWeightedGram_eq_mul_diagonal_transpose]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  constructor <;> intro h <;> ext i <;>
    (have hi := congrFun h i
     simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
     linarith)

private lemma rlOperator_sub_eq (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ) (γ : ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    let u : S → ℝ := fun s ↦ ⟪ψ s, θ₁ - θ₂⟫_ℝ
    rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂ =
      ∑ s, π s • ((u s - γ * (P *ᵥ u) s) • ψ s) := by
  intro u; ext i; rw [rlOperator_def, rlOperator_def]
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hu : ⟪ψ s, θ₁⟫_ℝ - ⟪ψ s, θ₂⟫_ℝ = u s := (inner_sub_right _ _ _).symm
  have hPu : ∑ s', P s s' * ⟪ψ s', θ₁⟫_ℝ - ∑ s', P s s' * ⟪ψ s', θ₂⟫_ℝ = (P *ᵥ u) s := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [← mul_sub, ← inner_sub_right]
  calc π s * ((⟪ψ s, θ₁⟫_ℝ - rlExpectedReward P R s - γ * ∑ s', P s s' * ⟪ψ s', θ₁⟫_ℝ) * ψ s i) -
        π s * ((⟪ψ s, θ₂⟫_ℝ - rlExpectedReward P R s - γ * ∑ s', P s s' * ⟪ψ s', θ₂⟫_ℝ) * ψ s i)
      = π s * (((⟪ψ s, θ₁⟫_ℝ - ⟪ψ s, θ₂⟫_ℝ) -
          γ * (∑ s', P s s' * ⟪ψ s', θ₁⟫_ℝ - ∑ s', P s s' * ⟪ψ s', θ₂⟫_ℝ)) * ψ s i) := by ring
    _ = π s * ((u s - γ * (P *ᵥ u) s) * ψ s i) := by rw [hu, hPu]

section SpectralRegularity

variable [Nonempty (Fin d)]

/-- Strong monotonicity of `rlOperator π P R γ ψ` on any subset `X` with modulus
`(1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue` when `0 ≤ γ ≤ 1` and `P` is
row-stochastic with stationary distribution `π ≥ 0`. -/
theorem rlOperator_stronglyMonotone {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsStronglyMonotoneOn X (rlOperator π P R γ ψ)
      ((1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue) := by
  rw [isStronglyMonotoneOn_iff]; intro θ₁ _ θ₂ _
  set δ := θ₁ - θ₂; set u : S → ℝ := fun s ↦ ⟪ψ s, δ⟫_ℝ
  have hsub := rlOperator_sub_eq π P R γ ψ θ₁ θ₂
  have hinner : ⟪rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂, δ⟫_ℝ =
      ∑ s, π s * (u s) ^ 2 - γ * ∑ s, π s * (u s * (P *ᵥ u) s) := by
    rw [hsub, sum_inner]; simp_rw [real_inner_smul_left]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by dsimp [u]; ring
  have hcross : ∑ s, π s * (u s * (P *ᵥ u) s) ≤ ∑ s, π s * (u s) ^ 2 := by
    have hpt : ∀ s, π s * (u s * (P *ᵥ u) s) ≤
        (1 / 2 : ℝ) * (π s * (u s) ^ 2) + (1 / 2 : ℝ) * (π s * ((P *ᵥ u) s) ^ 2) := fun s ↦ by
      have hsq : 0 ≤ (u s - (P *ᵥ u) s) ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left (show u s * (P *ᵥ u) s ≤
        (1 / 2 : ℝ) * (u s) ^ 2 + (1 / 2 : ℝ) * ((P *ᵥ u) s) ^ 2 by linarith) (hπ_nonneg s)
      linarith
    have hs := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hpt s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    linarith [rlTransition_piL2_le hP_nonneg hP_sum hπ_nonneg hπ_stat u]
  have hquad : (rlWeightedGram_isHermitian π ψ).minEigenvalue * ‖δ‖ ^ 2 ≤
      ∑ s, π s * (u s) ^ 2 := by
    rw [← rlWeightedGram_quad_eq π ψ δ]
    simpa only [RCLike.re_to_real] using
      (rlWeightedGram_isHermitian π ψ).minEigenvalue_mul_norm_sq_le_re_inner δ
  calc ((1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue) * ‖δ‖ ^ 2
      = (1 - γ) * ((rlWeightedGram_isHermitian π ψ).minEigenvalue * ‖δ‖ ^ 2) := by ring
    _ ≤ (1 - γ) * ∑ s, π s * (u s) ^ 2 := mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr hγ1)
    _ ≤ ∑ s, π s * (u s) ^ 2 - γ * ∑ s, π s * (u s * (P *ᵥ u) s) := by
        linarith [mul_le_mul_of_nonneg_left hcross hγ0]
    _ = ⟪rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂, δ⟫_ℝ := hinner.symm

/-- Lipschitz continuity of `rlOperator π P R γ ψ` on any subset `X` with Lipschitz constant
`(1 + γ) * (rlWeightedGram_isHermitian π ψ).maxEigenvalue` when `0 ≤ γ` and `P` is row-stochastic
with stationary distribution `π ≥ 0`. -/
theorem rlOperator_lipschitz {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsLipschitzOnSet X (rlOperator π P R γ ψ)
      ((1 + γ) * (rlWeightedGram_isHermitian π ψ).maxEigenvalue) := by
  rw [isLipschitzOnSet_iff]; intro θ₁ _ θ₂ _
  set hQπ := rlWeightedGram_isHermitian π ψ
  have hQπ_psd := rlWeightedGram_posSemidef hπ_nonneg ψ
  have hmax_nn : 0 ≤ hQπ.maxEigenvalue := by
    have h := hQπ_psd.l2_opNorm_eq_maxEigenvalue
    have hc : hQπ_psd.isHermitian.maxEigenvalue = hQπ.maxEigenvalue := rfl
    rw [← hc, ← h]; exact norm_nonneg (rlWeightedGram π ψ)
  set z := rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂; set δ := θ₁ - θ₂
  set u : S → ℝ := fun s ↦ ⟪ψ s, δ⟫_ℝ
  set w : S → ℝ := fun s ↦ u s - γ * (P *ᵥ u) s
  set v : S → ℝ := fun s ↦ ⟪ψ s, z⟫_ℝ
  have hz_sq : ‖z‖ ^ 2 = ∑ s, π s * (w s * v s) := by
    rw [← real_inner_self_eq_norm_sq]
    have hsub := rlOperator_sub_eq π P R γ ψ θ₁ θ₂
    dsimp only at hsub
    have hz_eq : z = ∑ s, π s • (w s • ψ s) := hsub
    nth_rw 1 [hz_eq]
    rw [sum_inner]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left]
  have hcs : ‖z‖ ^ 4 ≤ (∑ s, π s * (w s) ^ 2) * (∑ s, π s * (v s) ^ 2) := by
    have hrew : ∑ s, π s * (w s * v s) =
        ∑ s, (Real.sqrt (π s) * w s) * (Real.sqrt (π s) * v s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← mul_assoc (Real.sqrt (π s) * w s), mul_assoc (Real.sqrt (π s)),
          mul_comm (w s) (Real.sqrt (π s)), ← mul_assoc (Real.sqrt (π s)),
          Real.mul_self_sqrt (hπ_nonneg s), mul_assoc]
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hz_sq, hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s ↦ Real.sqrt (π s) * w s) (fun s ↦ Real.sqrt (π s) * v s)).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
      rw [mul_pow, Real.sq_sqrt (hπ_nonneg s)]
  have hw_bound : ∑ s, π s * (w s) ^ 2 ≤ (1 + γ) ^ 2 * (hQπ.maxEigenvalue * ‖δ‖ ^ 2) := by
    have hpt : ∀ s, π s * (w s) ^ 2 ≤
        (1 + γ) * (π s * (u s) ^ 2) + (γ + γ ^ 2) * (π s * ((P *ᵥ u) s) ^ 2) := fun s ↦ by
      have hsq : 0 ≤ (u s + (P *ᵥ u) s) ^ 2 := sq_nonneg _
      have hγ_neg := mul_le_mul_of_nonneg_left
        (show -2 * (u s * (P *ᵥ u) s) ≤ (u s) ^ 2 + ((P *ᵥ u) s) ^ 2 by linarith) hγ0
      have hw_s : (w s) ^ 2 ≤ (1 + γ) * (u s) ^ 2 + (γ + γ ^ 2) * ((P *ᵥ u) s) ^ 2 := by
        dsimp [w]; nlinarith
      linarith [mul_le_mul_of_nonneg_left hw_s (hπ_nonneg s)]
    have hsum_w := Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ hpt s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_w
    have hc := mul_le_mul_of_nonneg_left
      (rlTransition_piL2_le hP_nonneg hP_sum hπ_nonneg hπ_stat u) (by positivity : 0 ≤ γ + γ ^ 2)
    have hwu : ∑ s, π s * (w s) ^ 2 ≤ (1 + γ) ^ 2 * ∑ s, π s * (u s) ^ 2 := by linarith
    have hu_max : ∑ s, π s * (u s) ^ 2 ≤ hQπ.maxEigenvalue * ‖δ‖ ^ 2 := by
      rw [← rlWeightedGram_quad_eq π ψ δ]
      simpa only [RCLike.re_to_real] using hQπ.re_inner_le_maxEigenvalue_mul_norm_sq δ
    exact hwu.trans (mul_le_mul_of_nonneg_left hu_max (sq_nonneg (1 + γ)))
  have hv_bound : ∑ s, π s * (v s) ^ 2 ≤ hQπ.maxEigenvalue * ‖z‖ ^ 2 := by
    rw [← rlWeightedGram_quad_eq π ψ z]
    simpa only [RCLike.re_to_real] using hQπ.re_inner_le_maxEigenvalue_mul_norm_sq z
  have hprod : ‖z‖ ^ 4 ≤ ((1 + γ) * hQπ.maxEigenvalue * ‖δ‖) ^ 2 * ‖z‖ ^ 2 := by
    have hm := mul_le_mul hw_bound hv_bound
      (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ_nonneg s) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (mul_nonneg hmax_nn (sq_nonneg _)))
    calc ‖z‖ ^ 4 ≤ ((1 + γ) ^ 2 * (hQπ.maxEigenvalue * ‖δ‖ ^ 2)) *
            (hQπ.maxEigenvalue * ‖z‖ ^ 2) := hcs.trans hm
      _ = ((1 + γ) * hQπ.maxEigenvalue * ‖δ‖) ^ 2 * ‖z‖ ^ 2 := by ring
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0]; positivity
  · have h4 : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ ((1 + γ) * hQπ.maxEigenvalue * ‖δ‖) ^ 2 * ‖z‖ ^ 2 := by
      simpa only [show ‖z‖ ^ 4 = ‖z‖ ^ 2 * ‖z‖ ^ 2 by ring] using hprod
    exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp
      (le_of_mul_le_mul_right h4 (sq_pos_of_ne_zero hz0))

/-- Existence and uniqueness of the projected Bellman fixed point `θ̄` satisfying
`rlOperator π P R γ ψ θ̄ = 0` when `(rlWeightedGram π ψ).PosDef`, `0 ≤ γ < 1`, and `P` is
row-stochastic with stationary distribution `π ≥ 0`. -/
theorem existsUnique_rlOperator_eq_zero {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ψ : S → EuclideanSpace ℝ (Fin d)} (hQπ : (rlWeightedGram π ψ).PosDef) :
    ∃! θBar : EuclideanSpace ℝ (Fin d), rlOperator π P R γ ψ θBar = 0 := by
  let b : EuclideanSpace ℝ (Fin d) := ∑ s, π s • (rlExpectedReward P R s • ψ s)
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun θ ↦ ∑ s, π s • ((⟪ψ s, θ⟫_ℝ - γ * ∑ s', P s s' * ⟪ψ s', θ⟫_ℝ) • ψ s)
      map_add' := fun θ₁ θ₂ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← smul_add, ← add_smul]; congr 2
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c θ ↦ by
        simp only [RingHom.id_apply]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [smul_comm c (π s)]; congr 1; rw [smul_smul]; congr 1
        have hsum : ∑ s', P s s' * ⟪ψ s', c • θ⟫_ℝ = c * ∑ s', P s s' * ⟪ψ s', θ⟫_ℝ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
        rw [real_inner_smul_right, hsum]; ring }
  have hF_eq : ∀ θ, rlOperator π P R γ ψ θ = A θ - b := fun θ ↦ by
    ext i; rw [rlOperator_def]
    simp only [A, b, LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmono := rlOperator_stronglyMonotone hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1.le ψ
    Set.univ
  have hμ_pos : 0 < (1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue := by
    have hc : (rlWeightedGram_isHermitian π ψ).minEigenvalue = hQπ.isHermitian.minEigenvalue := rfl
    rw [hc]; exact mul_pos (sub_pos.mpr hγ1) hQπ.minEigenvalue_pos
  have hinj : Function.Injective A := fun θ₁ θ₂ hAeq ↦ by
    have hF12 : rlOperator π P R γ ψ θ₁ - rlOperator π P R γ ψ θ₂ = 0 := by
      rw [hF_eq θ₁, hF_eq θ₂, hAeq, sub_self]
    have hsm := (isStronglyMonotoneOn_iff.mp hmono) θ₁ (Set.mem_univ _) θ₂ (Set.mem_univ _)
    rw [hF12, inner_zero_left] at hsm
    have hsq := nonpos_of_mul_nonpos_right hsm hμ_pos
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (θ₁ - θ₂)])
      (norm_nonneg _)))
  obtain ⟨θBar, hAθ⟩ := LinearMap.surjective_of_injective hinj b
  refine ⟨θBar, by dsimp only; rw [hF_eq, hAθ, sub_self], fun θ' hθ' ↦ hinj ?_⟩
  have h1 : A θ' - b = 0 := by rwa [← hF_eq]
  rw [sub_eq_zero.mp h1, hAθ]

/-- Unique projected Bellman fixed point `θ̄ : EuclideanSpace ℝ (Fin d)` solving
`rlOperator π P R γ ψ θ̄ = 0`. -/
def rlFixedPoint {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ψ : S → EuclideanSpace ℝ (Fin d)} (hQπ : (rlWeightedGram π ψ).PosDef) :
    EuclideanSpace ℝ (Fin d) :=
  (existsUnique_rlOperator_eq_zero hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ).choose

/-- The projected Bellman operator vanishes at `rlFixedPoint`. -/
@[simp]
theorem rlOperator_rlFixedPoint {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ψ : S → EuclideanSpace ℝ (Fin d)} (hQπ : (rlWeightedGram π ψ).PosDef) :
    rlOperator π P R γ ψ
      (rlFixedPoint hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ) = 0 :=
  (existsUnique_rlOperator_eq_zero hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ).choose_spec.1

/-- Uniqueness characterization of `rlFixedPoint`. -/
theorem eq_rlFixedPoint_iff {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ψ : S → EuclideanSpace ℝ (Fin d)} (hQπ : (rlWeightedGram π ψ).PosDef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    θ = rlFixedPoint hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ ↔
      rlOperator π P R γ ψ θ = 0 :=
  ⟨fun h ↦ h ▸ rlOperator_rlFixedPoint hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ,
    (existsUnique_rlOperator_eq_zero hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1
      hQπ).choose_spec.2 θ⟩

/-- Whenever `rlFixedPoint` belongs to `X`, it solves the variational inequality for `rlOperator`
on `X`. -/
theorem rlFixedPoint_isVISolution {π : S → ℝ} {P : Matrix S S ℝ}
    (hP_nonneg : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_stat : Matrix.vecMul π P = π)
    (R : S → S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ψ : S → EuclideanSpace ℝ (Fin d)} (hQπ : (rlWeightedGram π ψ).PosDef)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hmem : rlFixedPoint hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ ∈ X) :
    IsVISolution X (rlOperator π P R γ ψ)
      (rlFixedPoint hP_nonneg hP_sum hπ_nonneg hπ_stat R hγ0 hγ1 hQπ) := by
  rw [isVISolution_iff]
  exact ⟨hmem, fun x _ ↦ by rw [rlOperator_rlFixedPoint, inner_zero_left]⟩

end SpectralRegularity

end ProjectedBellman

/-! ### Counterexample to Unweighted Feature Gram Strong Monotonicity -/

section CovMatrixCounterexample

/-- Explicit `2`-state (`S = Fin 2`), `1`-dimensional (`d = 1`) ergodic Markov reward process
with strictly positive transition probabilities, unique strictly positive stationary distribution
`π = ![99 / 100, 1 / 100]`, discount `γ = 1 / 2`, and an orthonormal feature vector `ψ` with
unweighted Gram matrix `Q = 1` of minimum eigenvalue `1`, on which `rlOperator π P R γ ψ` fails
`(1 - γ) * λ_min(Q)`-strong monotonicity whereas it satisfies `(1 - γ) * λ_min(Q_π)`-strong
monotonicity for `Q_π = rlWeightedGram π ψ`. -/
theorem erratum_rl_cov_matrix_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![99 / 100, 1 / 100], ![99 / 100, 1 / 100]]
    let π : Fin 2 → ℝ := ![99 / 100, 1 / 100]
    let R : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let γ : ℝ := 1 / 2
    let ψ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ))]
    (∀ s s', 0 < P s s') ∧ (∀ s, ∑ s', P s s' = 1) ∧
    (∀ s, 0 < π s) ∧ (∑ s, π s = 1) ∧ Matrix.vecMul π P = π ∧
    (∀ π' : Fin 2 → ℝ, ∑ s, π' s = 1 → Matrix.vecMul π' P = π' → π' = π) ∧
    0 < γ ∧ γ < 1 ∧ LinearIndependent ℝ (fun (i : Fin 1) (s : Fin 2) ↦ ψ s i) ∧
    rlUnweightedGram ψ = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    (rlUnweightedGram_isHermitian ψ).minEigenvalue = 1 ∧
    (rlWeightedGram π ψ).PosDef ∧
    ¬ IsStronglyMonotoneOn (Metric.closedBall 0 1) (rlOperator π P R γ ψ)
        ((1 - γ) * (rlUnweightedGram_isHermitian ψ).minEigenvalue) ∧
    IsStronglyMonotoneOn Set.univ (rlOperator π P R γ ψ)
      ((1 - γ) * (rlWeightedGram_isHermitian π ψ).minEigenvalue) := by
  intro P π R γ ψ
  have hP_pos : ∀ s s', 0 < P s s' := by intro s s'; fin_cases s <;> fin_cases s' <;> simp [P]
  have hP_sum : ∀ s, ∑ s', P s s' = 1 := by
    intro s; fin_cases s <;> simp [P, Fin.sum_univ_two] <;> norm_num
  have hπ_pos : ∀ s, 0 < π s := by intro s; fin_cases s <;> simp [π]
  have hπ_sum : ∑ s, π s = 1 := by simp [π, Fin.sum_univ_two]; norm_num
  have hπ_stat : Matrix.vecMul π P = π := by
    ext j; fin_cases j <;> simp [P, π, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hπ_uniq : ∀ π' : Fin 2 → ℝ, ∑ s, π' s = 1 → Matrix.vecMul π' P = π' → π' = π := by
    intro π' hsum hst; rw [Fin.sum_univ_two] at hsum
    have h0 := congrFun hst 0; have h1 := congrFun hst 1
    simp only [P, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    ext j; fin_cases j
    · change π' 0 = 99 / 100; linarith
    · change π' 1 = 1 / 100; linarith
  have hlin : LinearIndependent ℝ (fun (i : Fin 1) (s : Fin 2) ↦ ψ s i) := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    simpa [ψ] using congrFun hc 1
  have hQ_one : rlUnweightedGram ψ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [rlUnweightedGram, ψ, Fin.sum_univ_two]
  have hQ_min : (rlUnweightedGram_isHermitian ψ).minEigenvalue = 1 := by
    rw [(rlUnweightedGram_isHermitian ψ).minEigenvalue_congr hQ_one Matrix.isHermitian_one,
      Matrix.IsHermitian.minEigenvalue_one]
  have hQπ_pd := rlWeightedGram_posDef_of_linearIndependent hπ_pos hlin
  have hnot_mono : ¬ IsStronglyMonotoneOn (Metric.closedBall 0 1) (rlOperator π P R γ ψ)
      ((1 - γ) * (rlUnweightedGram_isHermitian ψ).minEigenvalue) := by
    rw [isStronglyMonotoneOn_iff]; intro h
    let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by simp [e₁, EuclideanSpace.norm_sq_eq]
      nlinarith [norm_nonneg e₁]
    have hineq := h e₁ (by rw [Metric.mem_closedBall, dist_zero_right, he₁_norm])
      0 (Metric.mem_closedBall_self zero_le_one)
    have hF0 : rlOperator π P R γ ψ 0 = 0 := by
      ext i; fin_cases i; simp [rlOperator_def, rlExpectedReward_apply, R]
    have hFe1 : (rlOperator π P R γ ψ e₁) 0 = 199 / 20000 := by
      simp [rlOperator_def, rlExpectedReward_apply, π, P, R, γ, ψ, e₁, Fin.sum_univ_two,
        PiLp.inner_apply]; norm_num
    have hin : ⟪rlOperator π P R γ ψ e₁ - rlOperator π P R γ ψ 0, e₁⟫_ℝ = 199 / 20000 := by
      rw [hF0, sub_zero, PiLp.inner_apply, Fin.sum_univ_one]; simp [e₁, hFe1]
    rw [hQ_min, sub_zero, he₁_norm, hin] at hineq; norm_num [γ] at hineq
  exact ⟨hP_pos, hP_sum, hπ_pos, hπ_sum, hπ_stat, hπ_uniq, by norm_num [γ], by norm_num [γ],
    hlin, hQ_one, hQ_min, hQπ_pd, hnot_mono,
    rlOperator_stronglyMonotone (fun s s' ↦ (hP_pos s s').le) hP_sum
      (fun s ↦ (hπ_pos s).le) hπ_stat R (by norm_num [γ]) (by norm_num [γ]) ψ Set.univ⟩

end CovMatrixCounterexample

/-! ### Stochastic TD Operator, Stationary Expectation, Noise, TV Mixing, and MER Bound -/

section StochasticTDAndCorollary1

/-- Ambient `L²`-metric transition sample space `(ψ₁, (ψ₂, r))` for policy evaluation in `ℝ^d`,
equipped with Euclidean product metric
`dist z₁ z₂ = √(‖ψ₁ - ψ₁'‖ ^ 2 + ‖ψ₂ - ψ₂'‖ ^ 2 + |r - r'| ^ 2)`. -/
abbrev RLRawSample (d : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ))

/-- Bounded transition sample space
`{z : RLRawSample d // ‖ψ₁‖ ≤ D_ψ ∧ ‖ψ₂‖ ≤ D_ψ ∧ |r| ≤ Rbar}` for policy evaluation with
feature norm bound `D_ψ` and reward bound `Rbar`. -/
abbrev RLSample (d : ℕ) (D_ψ Rbar : ℝ) : Type :=
  {z : RLRawSample d //
    ‖z.fst‖ ≤ D_ψ ∧ ‖z.snd.fst‖ ≤ D_ψ ∧ |z.snd.snd| ≤ Rbar}

/-- Constructor for an ambient transition sample `(ψ₁, (ψ₂, r)) : RLRawSample d`. -/
def mkRLRawSample {d : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : RLRawSample d :=
  WithLp.toLp 2 (ψ₁, WithLp.toLp 2 (ψ₂, r))

/-- First feature vector projection of `mkRLRawSample`. -/
@[simp]
theorem mkRLRawSample_fst {d : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (mkRLRawSample ψ₁ ψ₂ r).fst = ψ₁ := by rfl

/-- Second feature vector projection of `mkRLRawSample`. -/
@[simp]
theorem mkRLRawSample_snd_fst {d : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (mkRLRawSample ψ₁ ψ₂ r).snd.fst = ψ₂ := by rfl

/-- Reward projection of `mkRLRawSample`. -/
@[simp]
theorem mkRLRawSample_snd_snd {d : ℕ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (mkRLRawSample ψ₁ ψ₂ r).snd.snd = r := by rfl

/-- Constructor for a bounded transition sample in `RLSample d D_ψ Rbar`. -/
def mkRLSample {d : ℕ} {D_ψ Rbar : ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h₁ : ‖ψ₁‖ ≤ D_ψ) (h₂ : ‖ψ₂‖ ≤ D_ψ) (hr : |r| ≤ Rbar) : RLSample d D_ψ Rbar :=
  ⟨mkRLRawSample ψ₁ ψ₂ r, h₁, h₂, hr⟩

/-- First feature vector projection of `mkRLSample`. -/
@[simp]
theorem mkRLSample_fst {d : ℕ} {D_ψ Rbar : ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h₁ : ‖ψ₁‖ ≤ D_ψ) (h₂ : ‖ψ₂‖ ≤ D_ψ) (hr : |r| ≤ Rbar) :
    (mkRLSample ψ₁ ψ₂ r h₁ h₂ hr).1.fst = ψ₁ := by rfl

/-- Second feature vector projection of `mkRLSample`. -/
@[simp]
theorem mkRLSample_snd_fst {d : ℕ} {D_ψ Rbar : ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h₁ : ‖ψ₁‖ ≤ D_ψ) (h₂ : ‖ψ₂‖ ≤ D_ψ) (hr : |r| ≤ Rbar) :
    (mkRLSample ψ₁ ψ₂ r h₁ h₂ hr).1.snd.fst = ψ₂ := by rfl

/-- Reward projection of `mkRLSample`. -/
@[simp]
theorem mkRLSample_snd_snd {d : ℕ} {D_ψ Rbar : ℝ} (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h₁ : ‖ψ₁‖ ≤ D_ψ) (h₂ : ‖ψ₂‖ ≤ D_ψ) (hr : |r| ≤ Rbar) :
    (mkRLSample ψ₁ ψ₂ r h₁ h₂ hr).1.snd.snd = r := by rfl

/-- Closedness of the bounded transition sample set in `RLRawSample d`. -/
theorem isClosed_rlSampleSet (d : ℕ) (D_ψ Rbar : ℝ) :
    IsClosed {z : RLRawSample d | ‖z.fst‖ ≤ D_ψ ∧ ‖z.snd.fst‖ ≤ D_ψ ∧ |z.snd.snd| ≤ Rbar} :=
  (isClosed_le (by fun_prop : Continuous fun z : RLRawSample d ↦ ‖z.fst‖) continuous_const).inter
    ((isClosed_le (by fun_prop : Continuous fun z : RLRawSample d ↦ ‖z.snd.fst‖)
        continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun z : RLRawSample d ↦ |z.snd.snd|)
        continuous_const))

/-- Completeness of `RLSample d D_ψ Rbar` (closed subset of `RLRawSample d`). -/
theorem completeSpace_rlSample (d : ℕ) (D_ψ Rbar : ℝ) :
    CompleteSpace (RLSample d D_ψ Rbar) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_rlSampleSet d D_ψ Rbar).isComplete

/-- Standard Borel space structure on `RLSample d D_ψ Rbar` (closed subset of a Polish space). -/
theorem standardBorelSpace_rlSample (d : ℕ) (D_ψ Rbar : ℝ) :
    StandardBorelSpace (RLSample d D_ψ Rbar) :=
  (isClosed_rlSampleSet d D_ψ Rbar).measurableSet.standardBorel

local instance instCompleteSpaceRLSample (d : ℕ) (D_ψ Rbar : ℝ) :
    CompleteSpace (RLSample d D_ψ Rbar) :=
  completeSpace_rlSample d D_ψ Rbar

local instance instStandardBorelSpaceRLSample (d : ℕ) (D_ψ Rbar : ℝ) :
    StandardBorelSpace (RLSample d D_ψ Rbar) :=
  standardBorelSpace_rlSample d D_ψ Rbar

/-- Exact Euclidean distance formula on `RLRawSample d`:
`dist z₁ z₂ = √(‖z₁.fst - z₂.fst‖ ^ 2 + ‖z₁.snd.fst - z₂.snd.fst‖ ^ 2 +
|z₁.snd.snd - z₂.snd.snd| ^ 2)`. -/
theorem dist_rlRawSample_eq {d : ℕ} (z₁ z₂ : RLRawSample d) :
    dist z₁ z₂ = Real.sqrt (‖z₁.fst - z₂.fst‖ ^ 2 +
      ‖z₁.snd.fst - z₂.snd.fst‖ ^ 2 + |z₁.snd.snd - z₂.snd.snd| ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [WithLp.prod_dist_eq_add h2_pos z₁ z₂, WithLp.prod_dist_eq_add h2_pos z₁.snd z₂.snd, h2]
  have hsnd_nn : 0 ≤ dist z₁.snd.fst z₂.snd.fst ^ (2 : ℝ) + dist z₁.snd.snd z₂.snd.snd ^ (2 : ℝ) :=
    add_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  rw [← Real.rpow_mul hsnd_nn, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  congr 1; simp only [Real.rpow_two, dist_eq_norm, Real.norm_eq_abs, add_assoc]

/-- Stochastic TD operator on raw transition samples:
`rlStochOperatorRaw γ θ z = (⟪z.fst, θ⟫_ℝ - z.snd.snd - γ * ⟪z.snd.fst, θ⟫_ℝ) • z.fst`. -/
def rlStochOperatorRaw {d : ℕ} (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : RLRawSample d) : EuclideanSpace ℝ (Fin d) :=
  (⟪z.fst, θ⟫_ℝ - z.snd.snd - γ * ⟪z.snd.fst, θ⟫_ℝ) • z.fst

/-- Definitional expansion of `rlStochOperatorRaw`. -/
theorem rlStochOperatorRaw_def {d : ℕ} (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : RLRawSample d) :
    rlStochOperatorRaw γ θ z = (⟪z.fst, θ⟫_ℝ - z.snd.snd - γ * ⟪z.snd.fst, θ⟫_ℝ) • z.fst := by rfl

/-- Stochastic TD operator on bounded transition samples `RLSample d D_ψ Rbar`. -/
def rlStochOperator {d : ℕ} {D_ψ Rbar : ℝ} (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : RLSample d D_ψ Rbar) : EuclideanSpace ℝ (Fin d) :=
  rlStochOperatorRaw γ θ z.1

/-- Definitional expansion of `rlStochOperator`. -/
theorem rlStochOperator_def {d : ℕ} {D_ψ Rbar : ℝ} (γ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (z : RLSample d D_ψ Rbar) :
    rlStochOperator γ θ z = (⟪z.1.fst, θ⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ⟫_ℝ) • z.1.fst := by
  rfl

/-- Joint continuity of `Function.uncurry (rlStochOperator γ)`. -/
theorem continuous_uncurry_rlStochOperator {d : ℕ} {D_ψ Rbar : ℝ} (γ : ℝ) :
    Continuous (Function.uncurry (rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ)) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × RLSample d D_ψ Rbar ↦ p.2.1.fst) :=
    by fun_prop
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × RLSample d D_ψ Rbar ↦ p.2.1.snd.fst) :=
    by fun_prop
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × RLSample d D_ψ Rbar ↦ p.2.1.snd.snd) :=
    by fun_prop
  exact (((h1.inner continuous_fst).sub h3).sub
    (continuous_const.mul (h2.inner continuous_fst))).smul h1

/-- Joint Borel measurability of `Function.uncurry (rlStochOperator γ)`. -/
theorem measurable_uncurry_rlStochOperator {d : ℕ} {D_ψ Rbar : ℝ} (γ : ℝ) :
    Measurable (Function.uncurry (rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ)) :=
  (continuous_uncurry_rlStochOperator γ).measurable

/-- Stationary transition-pair measure `∑ (s, s'), π s * P s s' • δ_{(s, s')}` on `S × S`. -/
def rlStationaryPairMeasure {S : Type*} [Fintype S] [MeasurableSpace S]
    (π : S → ℝ) (P : Matrix S S ℝ) : Measure (S × S) :=
  ∑ p : S × S, ENNReal.ofReal (π p.1 * P p.1 p.2) • Measure.dirac p

/-- Pushforward of `rlStationaryPairMeasure π P` to the bounded sample space `RLSample d D_ψ Rbar`
under the feature-reward embedding `(s, s') ↦ (ψ s, ψ s', R s s')`. -/
def rlStationarySampleMeasure {S : Type*} [Fintype S] [MeasurableSpace S] {d : ℕ} {D_ψ Rbar : ℝ}
    (π : S → ℝ) (P : Matrix S S ℝ) (R : S → S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar) : Measure (RLSample d D_ψ Rbar) :=
  (rlStationaryPairMeasure π P).map
    (fun p : S × S ↦ mkRLSample (ψ p.1) (ψ p.2) (R p.1 p.2) (hψ p.1) (hψ p.2) (hR p.1 p.2))

/-- `rlStationarySampleMeasure` is a probability measure whenever `π` is a probability vector and
`P` is row-stochastic. -/
theorem isProbabilityMeasure_rlStationarySampleMeasure {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ} {D_ψ Rbar : ℝ}
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ_nn : ∀ s, 0 ≤ π s) (hπ_sum : ∑ s, π s = 1)
    (hP_nn : ∀ s s', 0 ≤ P s s') (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar) :
    IsProbabilityMeasure (rlStationarySampleMeasure π P R ψ hψ hR) := by
  refine ⟨?_⟩
  rw [rlStationarySampleMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, rlStationaryPairMeasure, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (hπ_nn p.1) (hP_nn p.1 p.2)),
    Fintype.sum_prod_type]
  have h1 : ∑ s, ∑ s', π s * P s s' = 1 := by
    calc ∑ s, ∑ s', π s * P s s' = ∑ s, π s * ∑ s', P s s' :=
          Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ s, π s := Finset.sum_congr rfl fun s _ ↦ by rw [hP_sum s, mul_one]
      _ = 1 := hπ_sum
  rw [h1, ENNReal.ofReal_one]

private lemma rlStationaryPairMeasure_integral {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ_nn : ∀ s, 0 ≤ π s) (hP_nn : ∀ s s', 0 ≤ P s s') (f : S × S → E) :
    ∫ q, f q ∂(rlStationaryPairMeasure π P) = ∑ p : S × S, (π p.1 * P p.1 p.2) • f p := by
  rw [rlStationaryPairMeasure]
  have hint_dir : ∀ p : S × S,
      Integrable f (ENNReal.ofReal (π p.1 * P p.1 p.2) • Measure.dirac p) := fun p ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure fun p _ ↦ hint_dir p]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (hπ_nn p.1) (hP_nn p.1 p.2))]

private lemma rlStochOperator_stationary_sum_eq {S : Type*} [Fintype S] {d : ℕ}
    {π : S → ℝ} {P : Matrix S S ℝ} (hP_sum : ∀ s, ∑ s', P s s' = 1)
    (R : S → S → ℝ) (γ : ℝ) (ψ : S → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ p : S × S, (π p.1 * P p.1 p.2) •
        ((⟪ψ p.1, θ⟫_ℝ - R p.1 p.2 - γ * ⟪ψ p.2, θ⟫_ℝ) • ψ p.1) =
      rlOperator π P R γ ψ θ := by
  rw [Fintype.sum_prod_type, rlOperator_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hterm : ∀ s', (π s * P s s') • ((⟪ψ s, θ⟫_ℝ - R s s' - γ * ⟪ψ s', θ⟫_ℝ) • ψ s) =
      π s • ((P s s' * ⟪ψ s, θ⟫_ℝ - R s s' * P s s' - γ * (P s s' * ⟪ψ s', θ⟫_ℝ)) • ψ s) :=
    fun s' ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.sum_smul]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_sum s, one_mul,
    ← Finset.mul_sum, rlExpectedReward_apply]

/-- Evaluation of `rlStochOperator` on a constructed sample `mkRLSample`. -/
@[simp]
theorem rlStochOperator_mkRLSample {d : ℕ} {D_ψ Rbar : ℝ} (γ : ℝ)
    (θ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (h₁ : ‖ψ₁‖ ≤ D_ψ) (h₂ : ‖ψ₂‖ ≤ D_ψ) (hr : |r| ≤ Rbar) :
    rlStochOperator γ θ (mkRLSample ψ₁ ψ₂ r h₁ h₂ hr) =
      (⟪ψ₁, θ⟫_ℝ - r - γ * ⟪ψ₂, θ⟫_ℝ) • ψ₁ := by rfl

/-- Under the stationary transition law `rlStationarySampleMeasure`, the expectation of
`rlStochOperator γ θ` coincides with the deterministic projected Bellman operator
`rlOperator π P R γ ψ θ`. -/
theorem integral_rlStochOperator_stationary {S : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {d : ℕ} {D_ψ Rbar : ℝ}
    {π : S → ℝ} {P : Matrix S S ℝ} (hπ_nn : ∀ s, 0 ≤ π s) (hP_nn : ∀ s s', 0 ≤ P s s')
    (hP_sum : ∀ s, ∑ s', P s s' = 1) (R : S → S → ℝ) (γ : ℝ)
    (ψ : S → EuclideanSpace ℝ (Fin d)) (hψ : ∀ s, ‖ψ s‖ ≤ D_ψ) (hR : ∀ s s', |R s s'| ≤ Rbar)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ z, rlStochOperator γ θ z ∂(rlStationarySampleMeasure π P R ψ hψ hR) =
      rlOperator π P R γ ψ θ := by
  have hsm : StronglyMeasurable (rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ θ) :=
    ((continuous_uncurry_rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ).comp
      (continuous_const.prodMk continuous_id)).stronglyMeasurable
  have hphi : Measurable (fun p : S × S ↦
      mkRLSample (ψ p.1) (ψ p.2) (R p.1 p.2) (hψ p.1) (hψ p.2) (hR p.1 p.2)) :=
    Measurable.of_discrete
  have hmap := integral_map_of_stronglyMeasurable (μ := rlStationaryPairMeasure π P) hphi hsm
  have hpair := rlStationaryPairMeasure_integral π P hπ_nn hP_nn
    (fun q : S × S ↦ rlStochOperator γ θ
      (mkRLSample (ψ q.1) (ψ q.2) (R q.1 q.2) (hψ q.1) (hψ q.2) (hR q.1 q.2)))
  exact hmap.trans (hpair.trans (rlStochOperator_stationary_sum_eq hP_sum R γ ψ θ))

/-- Uniform Lipschitz bound `IsStochasticLipschitz1` for `rlStochOperator γ` on
`RLSample d D_ψ Rbar` with constant `(1 + γ) * D_ψ ^ 2`. -/
theorem rlStochOperator_lipschitz1 {d : ℕ} {D_ψ Rbar γ : ℝ} (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) :
    IsStochasticLipschitz1 (rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ)
      ((1 + γ) * D_ψ ^ 2) := by
  rw [isStochasticLipschitz1_iff]; intro θ₁ θ₂ z
  rw [rlStochOperator_def, rlStochOperator_def]
  have hsub : (⟪z.1.fst, θ₁⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ₁⟫_ℝ) • z.1.fst -
      (⟪z.1.fst, θ₂⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ₂⟫_ℝ) • z.1.fst =
      ⟪z.1.fst - γ • z.1.snd.fst, θ₁ - θ₂⟫_ℝ • z.1.fst := by
    rw [← sub_smul]; congr 1
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right]; ring
  rw [hsub, norm_smul, Real.norm_eq_abs]
  have h1 : |⟪z.1.fst - γ • z.1.snd.fst, θ₁ - θ₂⟫_ℝ| ≤ ‖z.1.fst - γ • z.1.snd.fst‖ * ‖θ₁ - θ₂‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖z.1.fst - γ • z.1.snd.fst‖ ≤ (1 + γ) * D_ψ := by
    calc ‖z.1.fst - γ • z.1.snd.fst‖ ≤ ‖z.1.fst‖ + ‖γ • z.1.snd.fst‖ := norm_sub_le _ _
      _ = ‖z.1.fst‖ + γ * ‖z.1.snd.fst‖ := by rw [norm_smul, Real.norm_of_nonneg hγ0]
      _ ≤ D_ψ + γ * D_ψ := add_le_add z.2.1 (mul_le_mul_of_nonneg_left z.2.2.1 hγ0)
      _ = (1 + γ) * D_ψ := by ring
  calc |⟪z.1.fst - γ • z.1.snd.fst, θ₁ - θ₂⟫_ℝ| * ‖z.1.fst‖
      ≤ ((1 + γ) * D_ψ * ‖θ₁ - θ₂‖) * D_ψ :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) z.2.1
          (norm_nonneg _) (by positivity)
    _ = (1 + γ) * D_ψ ^ 2 * ‖θ₁ - θ₂‖ := by ring

/-- Pointwise norm bound `‖rlStochOperator γ θ z‖ ≤ (1 + γ) * D_ψ ^ 2 * ‖θ‖ + D_ψ * Rbar`. -/
theorem norm_rlStochOperator_le {d : ℕ} {D_ψ Rbar γ : ℝ} (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ)
    (hRbar : 0 ≤ Rbar) (θ : EuclideanSpace ℝ (Fin d)) (z : RLSample d D_ψ Rbar) :
    ‖rlStochOperator γ θ z‖ ≤ (1 + γ) * D_ψ ^ 2 * ‖θ‖ + D_ψ * Rbar := by
  rw [rlStochOperator_def, norm_smul, Real.norm_eq_abs]
  have hcoeff : |⟪z.1.fst, θ⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ⟫_ℝ| ≤
      (1 + γ) * D_ψ * ‖θ‖ + Rbar := by
    rw [show ⟪z.1.fst, θ⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ⟫_ℝ =
        ⟪z.1.fst - γ • z.1.snd.fst, θ⟫_ℝ - z.1.snd.snd by
      rw [inner_sub_left, real_inner_smul_left]; ring]
    have hpsi : ‖z.1.fst - γ • z.1.snd.fst‖ ≤ (1 + γ) * D_ψ := by
      calc ‖z.1.fst - γ • z.1.snd.fst‖ ≤ ‖z.1.fst‖ + ‖γ • z.1.snd.fst‖ := norm_sub_le _ _
        _ = ‖z.1.fst‖ + γ * ‖z.1.snd.fst‖ := by rw [norm_smul, Real.norm_of_nonneg hγ0]
        _ ≤ D_ψ + γ * D_ψ := add_le_add z.2.1 (mul_le_mul_of_nonneg_left z.2.2.1 hγ0)
        _ = (1 + γ) * D_ψ := by ring
    exact (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hpsi (norm_nonneg θ))) z.2.2.2)
  calc |⟪z.1.fst, θ⟫_ℝ - z.1.snd.snd - γ * ⟪z.1.snd.fst, θ⟫_ℝ| * ‖z.1.fst‖
      ≤ ((1 + γ) * D_ψ * ‖θ‖ + Rbar) * D_ψ :=
        mul_le_mul hcoeff z.2.1 (norm_nonneg _) (by positivity)
    _ = (1 + γ) * D_ψ ^ 2 * ‖θ‖ + D_ψ * Rbar := by ring

/-- Pointwise squared norm bound
`‖rlStochOperator γ θ z‖ ^ 2 ≤ 2 * (1 + γ) ^ 2 * D_ψ ^ 4 * ‖θ‖ ^ 2 + 2 * D_ψ ^ 2 * Rbar ^ 2`. -/
theorem norm_sq_rlStochOperator_le {d : ℕ} {D_ψ Rbar γ : ℝ} (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ)
    (hRbar : 0 ≤ Rbar) (θ : EuclideanSpace ℝ (Fin d)) (z : RLSample d D_ψ Rbar) :
    ‖rlStochOperator γ θ z‖ ^ 2 ≤
      2 * (1 + γ) ^ 2 * D_ψ ^ 4 * ‖θ‖ ^ 2 + 2 * D_ψ ^ 2 * Rbar ^ 2 := by
  have hsq : ‖rlStochOperator γ θ z‖ ^ 2 ≤ ((1 + γ) * D_ψ ^ 2 * ‖θ‖ + D_ψ * Rbar) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_rlStochOperator_le hγ0 hDψ hRbar θ z)
  nlinarith [sq_nonneg ((1 + γ) * D_ψ ^ 2 * ‖θ‖ - D_ψ * Rbar)]

/-- Additive noise scale `σ = √(48 * (1 + γ) ^ 2 * D_ψ ^ 4 * D ^ 2 + 48 * D_ψ ^ 2 * Rbar ^ 2)`
for RL policy evaluation. -/
def rlNoiseSigma (γ D_ψ Rbar D : ℝ) : ℝ :=
  Real.sqrt (48 * (1 + γ) ^ 2 * D_ψ ^ 4 * D ^ 2 + 48 * D_ψ ^ 2 * Rbar ^ 2)

/-- Multiplicative noise scale `ζ = √(12 * (1 + γ) ^ 2 * D_ψ ^ 4)` for RL policy evaluation. -/
def rlNoiseZeta (γ D_ψ : ℝ) : ℝ :=
  Real.sqrt (12 * (1 + γ) ^ 2 * D_ψ ^ 4)

/-- Squared value of `rlNoiseSigma`. -/
@[simp]
theorem rlNoiseSigma_sq (γ D_ψ Rbar D : ℝ) :
    rlNoiseSigma γ D_ψ Rbar D ^ 2 =
      48 * (1 + γ) ^ 2 * D_ψ ^ 4 * D ^ 2 + 48 * D_ψ ^ 2 * Rbar ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Squared value of `rlNoiseZeta`. -/
@[simp]
theorem rlNoiseZeta_sq (γ D_ψ : ℝ) :
    rlNoiseZeta γ D_ψ ^ 2 = 12 * (1 + γ) ^ 2 * D_ψ ^ 4 :=
  Real.sq_sqrt (by positivity)

/-- Verification of `HasStateDependentNoise` for RL policy evaluation with
`σ ^ 2 = 48 * (1 + γ) ^ 2 * D_ψ ^ 4 * D ^ 2 + 48 * D_ψ ^ 2 * Rbar ^ 2` and
`ζ ^ 2 = 12 * (1 + γ) ^ 2 * D_ψ ^ 4` whenever `‖θBar‖ ≤ D`. -/
theorem rl_hasStateDependentNoise {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (P_meas : Measure Ω) [IsProbabilityMeasure P_meas] (ℱ : Filtration ℕ m₀)
    {d : ℕ} {D_ψ Rbar γ D : ℝ} (hγ0 : 0 ≤ γ) (hDψ : 0 ≤ D_ψ) (hRbar : 0 ≤ Rbar)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (ξ : ℕ → Ω → RLSample d D_ψ Rbar) (hξ_meas : ∀ n, Measurable (ξ n))
    {θBar : EuclideanSpace ℝ (Fin d)} (hθBar : ‖θBar‖ ≤ D) :
    HasStateDependentNoise P_meas ℱ X (rlStochOperator γ) ξ θBar
      (rlNoiseSigma γ D_ψ Rbar D) (rlNoiseZeta γ D_ψ) := by
  rw [hasStateDependentNoise_iff]; intro θ _ t t' _ _
  set m := ℱ (t - 1); have hm : m ≤ m₀ := ℱ.le (t - 1)
  set Ftilde := rlStochOperator (d := d) (D_ψ := D_ψ) (Rbar := Rbar) γ
  have hLip := rlStochOperator_lipschitz1 (d := d) (D_ψ := D_ψ) (Rbar := Rbar) hγ0 hDψ
  set L1 : ℝ := (1 + γ) * D_ψ ^ 2
  have hF_int : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω ↦ Ftilde x (ξ t' ω)) P_meas := fun x ↦
    Integrable.of_bound
      ((measurable_uncurry_rlStochOperator γ).comp
        (measurable_const.prodMk (hξ_meas t'))).aestronglyMeasurable
      ((1 + γ) * D_ψ ^ 2 * ‖x‖ + D_ψ * Rbar)
      (.of_forall fun ω ↦ norm_rlStochOperator_le hγ0 hDψ hRbar x (ξ t' ω))
  let μθ : Ω → EuclideanSpace ℝ (Fin d) := P_meas[fun ω' ↦ Ftilde θ (ξ t' ω') | m]
  let μStar : Ω → EuclideanSpace ℝ (Fin d) := P_meas[fun ω' ↦ Ftilde θBar (ξ t' ω') | m]
  set Bstar : ℝ := 2 * (1 + γ) ^ 2 * D_ψ ^ 4 * D ^ 2 + 2 * D_ψ ^ 2 * Rbar ^ 2
  have hBstar_nn : 0 ≤ Bstar := by dsimp [Bstar]; positivity
  have hCstar : ∀ ω, ‖Ftilde θBar (ξ t' ω)‖ ^ 2 ≤ Bstar := fun ω ↦ by
    have h1 := norm_sq_rlStochOperator_le hγ0 hDψ hRbar θBar (ξ t' ω)
    have hD2 : ‖θBar‖ ^ 2 ≤ D ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg θBar).trans hθBar)).mpr hθBar
    have hc : 0 ≤ 2 * (1 + γ) ^ 2 * D_ψ ^ 4 := by positivity
    dsimp [Bstar]; nlinarith
  have hμ_diff : ∀ᵐ ω ∂P_meas, ‖μStar ω - μθ ω‖ ≤ L1 * ‖θ - θBar‖ := by
    have hpt_lip : ∀ ω, ‖Ftilde θBar (ξ t' ω) - Ftilde θ (ξ t' ω)‖ ≤ L1 * ‖θ - θBar‖ := fun ω ↦ by
      rw [norm_sub_rev]
      exact hLip θ θBar (ξ t' ω)
    have hmono := condExp_mono (m := m) ((hF_int θBar).sub (hF_int θ)).norm
      (integrable_const (L1 * ‖θ - θBar‖)) (.of_forall hpt_lip)
    have hconst := condExp_const hm (L1 * ‖θ - θBar‖) (μ := P_meas)
    filter_upwards [(condExp_sub (hF_int θBar) (hF_int θ) m).symm,
      norm_condExp_le (m := m) (μ := P_meas)
        (fun ω ↦ Ftilde θBar (ξ t' ω) - Ftilde θ (ξ t' ω)), hmono] with ω h1 h2 h3
    rw [Pi.sub_apply] at h1; rw [h1]; exact h2.trans (h3.trans_eq (congrFun hconst ω))
  have hμStar_norm : ∀ᵐ ω ∂P_meas, ‖μStar ω‖ ≤ Real.sqrt Bstar := by
    have hmono := condExp_mono (m := m) (hF_int θBar).norm (integrable_const (Real.sqrt Bstar))
      (.of_forall fun ω ↦ (Real.le_sqrt (norm_nonneg _) hBstar_nn).mpr (hCstar ω))
    have hconst := condExp_const hm (Real.sqrt Bstar) (μ := P_meas)
    filter_upwards [norm_condExp_le (m := m) (μ := P_meas)
      (fun ω ↦ Ftilde θBar (ξ t' ω)), hmono] with ω h1 h2
    exact h1.trans (h2.trans_eq (congrFun hconst ω))
  have hpt : ∀ᵐ ω ∂P_meas, ‖Ftilde θ (ξ t' ω) - μθ ω‖ ^ 2 ≤
      6 * L1 ^ 2 * ‖θ - θBar‖ ^ 2 + 12 * Bstar := by
    filter_upwards [hμ_diff, hμStar_norm] with ω hd hs
    have hsplit : Ftilde θ (ξ t' ω) - μθ ω =
        (Ftilde θ (ξ t' ω) - Ftilde θBar (ξ t' ω)) +
        (Ftilde θBar (ξ t' ω) - μStar ω) + (μStar ω - μθ ω) := by abel
    have ha : ‖Ftilde θ (ξ t' ω) - Ftilde θBar (ξ t' ω)‖ ≤ L1 * ‖θ - θBar‖ :=
      hLip θ θBar (ξ t' ω)
    have ha2 : ‖Ftilde θ (ξ t' ω) - Ftilde θBar (ξ t' ω)‖ ^ 2 ≤ L1 ^ 2 * ‖θ - θBar‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ha
    have hc2 : ‖μStar ω - μθ ω‖ ^ 2 ≤ L1 ^ 2 * ‖θ - θBar‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd
    have hs2 : ‖μStar ω‖ ^ 2 ≤ Bstar := by
      have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hs
      rwa [Real.sq_sqrt hBstar_nn] at h
    have hb2 : ‖Ftilde θBar (ξ t' ω) - μStar ω‖ ^ 2 ≤ 4 * Bstar := by
      have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        (norm_sub_le (Ftilde θBar (ξ t' ω)) (μStar ω))
      have h2 := hCstar ω
      nlinarith [sq_nonneg (‖Ftilde θBar (ξ t' ω)‖ - ‖μStar ω‖)]
    set u := Ftilde θ (ξ t' ω) - Ftilde θBar (ξ t' ω)
    set v := Ftilde θBar (ξ t' ω) - μStar ω; set w := μStar ω - μθ ω
    have htri : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
      (norm_add_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    have h3 : ‖Ftilde θ (ξ t' ω) - μθ ω‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]
    linarith
  have hLHS_int : Integrable (fun ω ↦ ‖Ftilde θ (ξ t' ω) - μθ ω‖ ^ 2) P_meas :=
    (integrable_const (6 * L1 ^ 2 * ‖θ - θBar‖ ^ 2 + 12 * Bstar)).mono'
      (((hF_int θ).aestronglyMeasurable.sub
        (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).norm.pow 2)
      (hpt.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hmono_final := condExp_mono (m := m) hLHS_int
    (integrable_const (6 * L1 ^ 2 * ‖θ - θBar‖ ^ 2 + 12 * Bstar)) hpt
  have hconst_final := condExp_const hm (6 * L1 ^ 2 * ‖θ - θBar‖ ^ 2 + 12 * Bstar) (μ := P_meas)
  filter_upwards [hmono_final] with ω hω
  have hval := hω.trans_eq (congrFun hconst_final ω)
  rw [rlNoiseSigma_sq, rlNoiseZeta_sq]; dsimp only [L1, Bstar] at hval; linarith

end StochasticTDAndCorollary1

end Papers.arxiv_2601_01502
