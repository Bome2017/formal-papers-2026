module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias",
arXiv:2605.29152 (v1), https://arxiv.org/abs/2605.29152v1. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29152.DeepLinearImbalance

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Preconditioned Imbalance Dynamics and Scalar Toy Landscape (`arXiv:2605.29152`)

Formalization of preconditioned adjacent-layer imbalance dynamics, first-order breaking of
conservation, the adaptive transport clock, and the scalar two-factor toy landscape in Appendix G
of Mohua Das, Pierfrancesco Beneventano, Shibshankar Dey, Gareth H. McKinley, and Tomaso Poggio,
*"Do Deep Networks Forget Initialization? A Forgetting-Time View of Practical Inductive Bias"*
(`arXiv:2605.29152v1`, `arxiv.tex`).

## Main declarations

* **Preconditioned imbalance & adaptive clock**: `twoFactorImbalance_preconditioned_sub_eq`,
  `twoFactorImbalance_preconditioned_euclidean`, `precondFirstOrderBracket*`,
  `precondSecondOrderTerm*`, `adjacentImbalance_preconditioned_sub_eq`,
  `adjacentImbalance_preconditioned_map_sub_eq`,
  `precondFirstOrderBracket_inducedLayerGrad_eq_zero`,
  `adjacentImbalance_discrete_sub_eq_of_preconditioned`,
  `hasDerivAt_adjacentImbalance_preconditioned_zero`, `adjacentImbalance_preconditioned_rollout`,
  `norm_sum_precondFirstOrder_le_adaptClock`, `norm_adjacentImbalance_preconditioned_rollout_le`,
  `norm_adjacentImbalance_preconditioned_const_le`.
* **Scalar first-order breaking & depth-2 bridge**: `scalarImbalance*`,
  `twoFactorImbalance_fin_one_apply`, `scalarImbalance_preconditioned_sub_eq`,
  `hasDerivAt_scalarImbalance_preconditioned_zero`, `scalarPrecondFirstOrder_ne_zero_iff`,
  `scalarImbalance_euclidean_sub_eq`, `scalarDeepLinearWeights`, `scalarDeepLinearPrecond`,
  `adjacentImbalance_preconditioned_scalar_eq`.
* **Scalar toy landscape & 3-layer witness**: `scalarToyLoss*`, `two_le_norm_sq_of_mul_eq_one`,
  `scalarToyLoss_minNorm_globalMin_iff`, `scalarToyLoss_gradientFlow_from_one_six`,
  `adamPrecondScale*`, `scalarToyLoss_fullBatch_adam_stall`, `scalarSampleLoss*`,
  `scalarSampleLoss_cyclic_active_at_globalMin`, `threeLayerRankTwoWeights`,
  `threeLayerRankTwoPrecond`, `precondFirstOrderBracket_threeLayerRankTwo_ne_zero`.

## Source correspondence

From `arxiv.tex` (`\label{app:toy_model}`, Appendix G):
* Proposition 8 & adaptive clock (lines 2384–2493, 2568–2579, 2600–2606):
  `twoFactorImbalance_preconditioned_sub_eq`, `twoFactorImbalance_preconditioned_euclidean`,
  `precondFirstOrderBracket`, `precondSecondOrderTerm`, `adjacentImbalance_preconditioned_sub_eq`,
  `adjacentImbalance_preconditioned_map_sub_eq`,
  `precondFirstOrderBracket_inducedLayerGrad_eq_zero`,
  `adjacentImbalance_discrete_sub_eq_of_preconditioned`,
  `hasDerivAt_adjacentImbalance_preconditioned_zero`, `adjacentImbalance_preconditioned_rollout`,
  `norm_sum_precondFirstOrder_le_adaptClock`, `norm_adjacentImbalance_preconditioned_rollout_le`,
  `norm_adjacentImbalance_preconditioned_const_le`.
* Scalar first-order breaking (lines 2531–2579): `scalarImbalance`,
  `twoFactorImbalance_fin_one_apply`, `scalarImbalance_preconditioned_sub_eq`,
  `hasDerivAt_scalarImbalance_preconditioned_zero`, `scalarPrecondFirstOrder_ne_zero_iff`,
  `scalarImbalance_euclidean_sub_eq`, `scalarDeepLinearWeights`, `scalarDeepLinearPrecond`,
  `deepLinearProd_scalarDeepLinearWeights`, `adjacentImbalance_scalarDeepLinearWeights`,
  `adjacentImbalance_preconditioned_scalar_eq`.
* Figure 9 scalar `(ab - 1)^2` landscape (lines 2495–2528):
  `scalarToyLoss`, `hasDerivAt_scalarToyLoss*`, `scalarToyLoss_mul_eq_zero_iff`,
  `two_le_norm_sq_of_mul_eq_one`, `scalarToyLoss_minNorm_globalMin_iff`,
  `scalarImbalance_eq_zero_of_minNorm_globalMin`, `scalarImbalance_one_six`,
  `scalarToyLoss_gradientFlow_from_one_six`, `adamPrecondScale`,
  `scalarToyLoss_fullBatch_adam_stall`, `scalarSampleLoss`, `scalarSampleLoss_cyclic_mean_eq`,
  `scalarSampleLoss_cyclic_active_at_globalMin`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_29152
@[expose] public section
noncomputable section
open Matrix TauCeti.Neuromanifold
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma hasDerivAt_quadratic_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B₁ B₂ : E) : HasDerivAt (fun η : ℝ ↦ A + ((-η) • B₁ + η ^ 2 • B₂)) (-B₁) 0 := by
  have h1 := (hasDerivAt_id (0 : ℝ)).neg.smul_const B₁
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).smul_const B₂
  exact ((hasDerivAt_const (0 : ℝ) A).add (h1.add h2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)

/-! ### Two-factor preconditioned update expansion -/

/-- Exact expansion of two-factor imbalance under `(U - η • Q_U, V - η • Q_V)`. -/
theorem twoFactorImbalance_preconditioned_sub_eq {dOut r dIn : ℕ}
    (U Q_U : Matrix (Fin dOut) (Fin r) ℝ) (V Q_V : Matrix (Fin r) (Fin dIn) ℝ) (η : ℝ) :
    twoFactorImbalance (U - η • Q_U) (V - η • Q_V) - twoFactorImbalance U V =
      (-η) • (Q_Uᵀ * U + Uᵀ * Q_U - Q_V * Vᵀ - V * Q_Vᵀ) + η ^ 2 • (Q_Uᵀ * Q_U - Q_V * Q_Vᵀ) := by
  rw [twoFactorImbalance_def, twoFactorImbalance_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Under Euclidean factor gradients `Q_U = G * Vᵀ` and `Q_V = Uᵀ * G`, the first-order two-factor
imbalance bracket vanishes identically and the update reduces to pure `η ^ 2` leakage. -/
theorem twoFactorImbalance_preconditioned_euclidean {dOut r dIn : ℕ}
    (U : Matrix (Fin dOut) (Fin r) ℝ) (V : Matrix (Fin r) (Fin dIn) ℝ)
    (G : Matrix (Fin dOut) (Fin dIn) ℝ) (η : ℝ) :
    (G * Vᵀ)ᵀ * U + Uᵀ * (G * Vᵀ) - (Uᵀ * G) * Vᵀ - V * (Uᵀ * G)ᵀ = 0 ∧
      twoFactorImbalance (U - η • (G * Vᵀ)) (V - η • (Uᵀ * G)) - twoFactorImbalance U V =
        η ^ 2 • (V * Gᵀ * G * Vᵀ - Uᵀ * G * Gᵀ * U) := by
  have h0 : (G * Vᵀ)ᵀ * U + Uᵀ * (G * Vᵀ) - (Uᵀ * G) * Vᵀ - V * (Uᵀ * G)ᵀ = 0 := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]; abel
  refine ⟨h0, ?_⟩
  rw [twoFactorImbalance_preconditioned_sub_eq, h0, smul_zero, zero_add]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-! ### Deep linear preconditioned imbalance dynamics and adaptive clock bounds -/

section DeepPreconditioned
variable {L : ℕ} (d : Fin (L + 1) → ℕ)

/-- First-order adjacent-layer imbalance bracket for preconditioned step `Q`. -/
def precondFirstOrderBracket (W Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ :=
  castMatrix (Q ⟨j, by omega⟩ * (W ⟨j, by omega⟩)ᵀ + W ⟨j, by omega⟩ * (Q ⟨j, by omega⟩)ᵀ) -
    castMatrix ((Q ⟨j + 1, hj⟩)ᵀ * W ⟨j + 1, hj⟩ + (W ⟨j + 1, hj⟩)ᵀ * Q ⟨j + 1, hj⟩)
theorem precondFirstOrderBracket_def (W Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) : precondFirstOrderBracket d W Q j hj =
      castMatrix (Q ⟨j, by omega⟩ * (W ⟨j, by omega⟩)ᵀ + W ⟨j, by omega⟩ * (Q ⟨j, by omega⟩)ᵀ) -
        castMatrix ((Q ⟨j + 1, hj⟩)ᵀ * W ⟨j + 1, hj⟩ + (W ⟨j + 1, hj⟩)ᵀ * Q ⟨j + 1, hj⟩) := rfl

@[simp, grind =] theorem precondFirstOrderBracket_transpose
    (W Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    (precondFirstOrderBracket d W Q j hj)ᵀ = precondFirstOrderBracket d W Q j hj := by
  let j0 : Fin L := ⟨j, Nat.lt_of_succ_lt hj⟩; let j1 : Fin L := ⟨j + 1, hj⟩
  have h1 : (Q j0 * (W j0)ᵀ + W j0 * (Q j0)ᵀ)ᵀ = Q j0 * (W j0)ᵀ + W j0 * (Q j0)ᵀ := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
  have h2 : ((Q j1)ᵀ * W j1 + (W j1)ᵀ * Q j1)ᵀ = (Q j1)ᵀ * W j1 + (W j1)ᵀ * Q j1 := by
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]; abel
  ext r s; simp only [precondFirstOrderBracket_def, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Matrix.transpose_apply (Q j0 * _ + _), h1, ← Matrix.transpose_apply ((Q j1)ᵀ * _ + _), h2]

/-- Second-order adjacent-layer preconditioned term `Q_j * Q_jᵀ - Q_{j+1}ᵀ * Q_{j+1}`. -/
def precondSecondOrderTerm (Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) :
    Matrix (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩))
      (Fin ((MLPSpec.linear d : MLPSpec ℝ L).width ⟨j + 1, Nat.lt_succ_of_lt hj⟩)) ℝ :=
  castMatrix (Q ⟨j, by omega⟩ * (Q ⟨j, by omega⟩)ᵀ) -
    castMatrix ((Q ⟨j + 1, hj⟩)ᵀ * Q ⟨j + 1, hj⟩)
theorem precondSecondOrderTerm_def (Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) : precondSecondOrderTerm d Q j hj =
      castMatrix (Q ⟨j, by omega⟩ * (Q ⟨j, by omega⟩)ᵀ) -
        castMatrix ((Q ⟨j + 1, hj⟩)ᵀ * Q ⟨j + 1, hj⟩) := rfl
theorem precondSecondOrderTerm_eq_adjacentImbalance (Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (j : ℕ) (hj : j + 1 < L) : precondSecondOrderTerm d Q j hj = adjacentImbalance d Q j hj := by
  rw [precondSecondOrderTerm_def, adjacentImbalance_def]
@[simp, grind =] theorem precondSecondOrderTerm_transpose
    (Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    (precondSecondOrderTerm d Q j hj)ᵀ = precondSecondOrderTerm d Q j hj := by
  rw [precondSecondOrderTerm_eq_adjacentImbalance, adjacentImbalance_transpose]

/-- Single preconditioned update in a deep linear network under `W' m = W m - η • Q m`. -/
theorem adjacentImbalance_preconditioned_sub_eq
    (W W' Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (η : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hW' : ∀ m : Fin L, W' m = W m - η • Q m) :
    adjacentImbalance d W' j hj - adjacentImbalance d W j hj =
      (-η) • precondFirstOrderBracket d W Q j hj + η ^ 2 • precondSecondOrderTerm d Q j hj := by
  rw [adjacentImbalance_eq_twoFactorImbalance d W' j hj,
    adjacentImbalance_eq_twoFactorImbalance d W j hj, hW' ⟨j, by omega⟩, hW' ⟨j + 1, hj⟩,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul]
  refine (twoFactorImbalance_preconditioned_sub_eq
    (W ⟨j, by omega⟩)ᵀ (Q ⟨j, by omega⟩)ᵀ (W ⟨j + 1, hj⟩)ᵀ (Q ⟨j + 1, hj⟩)ᵀ η).trans ?_
  ext r s; simp only [precondFirstOrderBracket_def, precondSecondOrderTerm_def,
    Matrix.transpose_transpose, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self]
  ring

/-- Preconditioned update via layerwise operators `P m` on `inducedLayerGrad d W G m`. -/
theorem adjacentImbalance_preconditioned_map_sub_eq
    (W W' : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (P : (m : Fin L) → Matrix (Fin ((MLPSpec.linear d).width m.succ))
      (Fin ((MLPSpec.linear d).width m.castSucc)) ℝ →
      Matrix (Fin ((MLPSpec.linear d).width m.succ)) (Fin ((MLPSpec.linear d).width m.castSucc)) ℝ)
    (η : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hW' : ∀ m : Fin L, W' m = W m - η • P m (inducedLayerGrad d W G m)) :
    adjacentImbalance d W' j hj - adjacentImbalance d W j hj =
      (-η) • precondFirstOrderBracket d W (fun m ↦ P m (inducedLayerGrad d W G m)) j hj +
        η ^ 2 • precondSecondOrderTerm d (fun m ↦ P m (inducedLayerGrad d W G m)) j hj :=
  adjacentImbalance_preconditioned_sub_eq d W W' (fun m ↦ P m (inducedLayerGrad d W G m)) η j hj hW'

/-- Under Euclidean gradient descent (`Q = inducedLayerGrad d W G`), the bracket vanishes. -/
@[simp, grind =] theorem precondFirstOrderBracket_inducedLayerGrad_eq_zero
    (W : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (j : ℕ) (hj : j + 1 < L) : precondFirstOrderBracket d W (inducedLayerGrad d W G) j hj = 0 := by
  rw [precondFirstOrderBracket_def, inducedLayerGrad_mul_transpose d W G j hj,
    weight_mul_inducedLayerGrad_transpose d W G j hj]
  ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self]; ring

/-- Specializing `adjacentImbalance_preconditioned_sub_eq` to `Q = inducedLayerGrad d W G`. -/
theorem adjacentImbalance_discrete_sub_eq_of_preconditioned
    (W W' : (MLPSpec.linear d : MLPSpec ℝ L).Weights)
    (G : Matrix (Fin ((MLPSpec.linear d).width (Fin.last L))) (Fin ((MLPSpec.linear d).width 0)) ℝ)
    (η : ℝ) (j : ℕ) (hj : j + 1 < L)
    (hW' : ∀ m : Fin L, W' m = W m - η • inducedLayerGrad d W G m) :
    adjacentImbalance d W' j hj - adjacentImbalance d W j hj =
      η ^ 2 • precondSecondOrderTerm d (inducedLayerGrad d W G) j hj := by
  rw [adjacentImbalance_preconditioned_sub_eq d W W' (inducedLayerGrad d W G) η j hj hW',
    precondFirstOrderBracket_inducedLayerGrad_eq_zero, smul_zero, zero_add]

/-- Step-size derivative of `adjacentImbalance` at `η = 0` along `m ↦ W m - η • Q m`. -/
theorem hasDerivAt_adjacentImbalance_preconditioned_zero
    (W Q : (MLPSpec.linear d : MLPSpec ℝ L).Weights) (j : ℕ) (hj : j + 1 < L) :
    HasDerivAt (fun η : ℝ ↦ adjacentImbalance d (fun m ↦ W m - η • Q m) j hj)
      (-precondFirstOrderBracket d W Q j hj) 0 := by
  refine (hasDerivAt_quadratic_zero (adjacentImbalance d W j hj)
    (precondFirstOrderBracket d W Q j hj) (precondSecondOrderTerm d Q j hj)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun η ↦ eq_add_of_sub_eq'
      (adjacentImbalance_preconditioned_sub_eq d W (fun m ↦ W m - η • Q m) Q η j hj fun _ ↦ rfl))

/-- Multi-step rollout of `adjacentImbalance` across `K` preconditioned updates. -/
theorem adjacentImbalance_preconditioned_rollout
    (W Q : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights) (η : ℕ → ℝ) (K j : ℕ) (hj : j + 1 < L)
    (hW : ∀ k < K, ∀ m : Fin L, W (k + 1) m = W k m - η k • Q k m) :
    adjacentImbalance d (W K) j hj - adjacentImbalance d (W 0) j hj =
      ∑ k ∈ Finset.range K, (-η k) • precondFirstOrderBracket d (W k) (Q k) j hj +
        ∑ k ∈ Finset.range K, η k ^ 2 • precondSecondOrderTerm d (Q k) j hj := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := adjacentImbalance_preconditioned_sub_eq d (W K) (W (K + 1)) (Q K) (η K) j hj
      (hW K (Nat.lt_succ_self K))
    calc adjacentImbalance d (W (K + 1)) j hj - adjacentImbalance d (W 0) j hj
        = (adjacentImbalance d (W K) j hj - adjacentImbalance d (W 0) j hj) +
            (adjacentImbalance d (W (K + 1)) j hj - adjacentImbalance d (W K) j hj) := by abel
      _ = _ := by
        rw [ih fun k hk ↦ hW k (Nat.lt_succ_of_lt hk), hstep, Finset.sum_range_succ,
          Finset.sum_range_succ]; abel

/-- Adaptive-clock bound on cumulative first-order preconditioned drift. -/
theorem norm_sum_precondFirstOrder_le_adaptClock
    (W Q : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights) (η : ℕ → ℝ) (B₁ : ℝ) (K j : ℕ)
    (hj : j + 1 < L) (hη : ∀ k < K, 0 ≤ η k)
    (hB₁ : ∀ k < K, ‖precondFirstOrderBracket d (W k) (Q k) j hj‖ ≤ B₁) :
    ‖∑ k ∈ Finset.range K, (-η k) • precondFirstOrderBracket d (W k) (Q k) j hj‖ ≤
      B₁ * adaptClock η K := by
  refine (norm_sum_le _ _).trans ?_
  rw [adaptClock_def, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (hη k hk'), mul_comm B₁]
  exact mul_le_mul_of_nonneg_left (hB₁ k hk') (hη k hk')

/-- Frobenius norm bound on total `K`-step preconditioned imbalance movement separating the
first-order adaptive clock `B₁ * adaptClock η K` from the second-order sum `B₂ * ∑ η_k ^ 2`. -/
theorem norm_adjacentImbalance_preconditioned_rollout_le
    (W Q : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights) (η : ℕ → ℝ) (B₁ B₂ : ℝ) (K j : ℕ)
    (hj : j + 1 < L) (hW : ∀ k < K, ∀ m : Fin L, W (k + 1) m = W k m - η k • Q k m)
    (hη : ∀ k < K, 0 ≤ η k)
    (hB₁ : ∀ k < K, ‖precondFirstOrderBracket d (W k) (Q k) j hj‖ ≤ B₁)
    (hB₂ : ∀ k < K, ‖precondSecondOrderTerm d (Q k) j hj‖ ≤ B₂) :
    ‖adjacentImbalance d (W K) j hj - adjacentImbalance d (W 0) j hj‖ ≤
      B₁ * adaptClock η K + B₂ * ∑ k ∈ Finset.range K, η k ^ 2 := by
  rw [adjacentImbalance_preconditioned_rollout d W Q η K j hj hW]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_sum_precondFirstOrder_le_adaptClock d W Q η B₁ K j hj hη hB₁)
    ((norm_sum_le _ _).trans ?_))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (η k)), mul_comm B₂]
  exact mul_le_mul_of_nonneg_left (hB₂ k (Finset.mem_range.mp hk)) (sq_nonneg (η k))

/-- Constant learning-rate (`η₀ ≥ 0`) specialization via `adaptClock_const`. -/
theorem norm_adjacentImbalance_preconditioned_const_le
    (W Q : ℕ → (MLPSpec.linear d : MLPSpec ℝ L).Weights) (η₀ B₁ B₂ : ℝ) (K j : ℕ)
    (hj : j + 1 < L) (hW : ∀ k < K, ∀ m : Fin L, W (k + 1) m = W k m - η₀ • Q k m) (hη₀ : 0 ≤ η₀)
    (hB₁ : ∀ k < K, ‖precondFirstOrderBracket d (W k) (Q k) j hj‖ ≤ B₁)
    (hB₂ : ∀ k < K, ‖precondSecondOrderTerm d (Q k) j hj‖ ≤ B₂) :
    ‖adjacentImbalance d (W K) j hj - adjacentImbalance d (W 0) j hj‖ ≤
      B₁ * ((K : ℝ) * η₀) + B₂ * ((K : ℝ) * η₀ ^ 2) := by
  have h := norm_adjacentImbalance_preconditioned_rollout_le d W Q (fun _ ↦ η₀) B₁ B₂ K j hj
    hW (fun _ _ ↦ hη₀) hB₁ hB₂
  rwa [adaptClock_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h

end DeepPreconditioned

/-! ### Scalar example of first-order conservation breaking -/

/-- Scalar two-factor imbalance `D(a, b) = a ^ 2 - b ^ 2`. -/
def scalarImbalance (a b : ℝ) : ℝ := a ^ 2 - b ^ 2

theorem scalarImbalance_def (a b : ℝ) : scalarImbalance a b = a ^ 2 - b ^ 2 := rfl
@[simp, grind =] theorem scalarImbalance_self (a : ℝ) : scalarImbalance a a = 0 := sub_self _
@[simp, grind =] theorem scalarImbalance_neg_left (a b : ℝ) :
    scalarImbalance (-a) b = scalarImbalance a b := by simp [scalarImbalance_def]
@[simp, grind =] theorem scalarImbalance_neg_right (a b : ℝ) :
    scalarImbalance a (-b) = scalarImbalance a b := by simp [scalarImbalance_def]
@[simp, grind =] theorem twoFactorImbalance_fin_one_apply (U V : Matrix (Fin 1) (Fin 1) ℝ)
    (i j : Fin 1) : twoFactorImbalance U V i j = scalarImbalance (U 0 0) (V 0 0) := by
  rw [Fin.eq_zero i, Fin.eq_zero j, twoFactorImbalance_fin_one, scalarImbalance_def]

/-- Exact scalar preconditioned imbalance increment for `a' = a - η * α * g * b` and
`b' = b - η * β * g * a`. -/
theorem scalarImbalance_preconditioned_sub_eq (a b η α β g : ℝ) :
    scalarImbalance (a - η * α * g * b) (b - η * β * g * a) - scalarImbalance a b =
      -2 * η * g * a * b * (α - β) + η ^ 2 * g ^ 2 * (α ^ 2 * b ^ 2 - β ^ 2 * a ^ 2) := by
  rw [scalarImbalance_def, scalarImbalance_def]; ring

/-- Step-size derivative at `η = 0` of `scalarImbalance` along the preconditioned scalar step. -/
theorem hasDerivAt_scalarImbalance_preconditioned_zero (a b α β g : ℝ) :
    HasDerivAt (fun η : ℝ ↦ scalarImbalance (a - η * α * g * b) (b - η * β * g * a))
      (-2 * g * a * b * (α - β)) 0 := by
  have hq := hasDerivAt_quadratic_zero (scalarImbalance a b)
    (2 * g * a * b * (α - β)) (g ^ 2 * (α ^ 2 * b ^ 2 - β ^ 2 * a ^ 2))
  refine (hq.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun η ↦ ?_)
  have hs := eq_add_of_sub_eq' (scalarImbalance_preconditioned_sub_eq a b η α β g)
  dsimp only; rw [hs]; simp only [smul_eq_mul]; ring

/-- Non-vanishing characterization of the first-order scalar imbalance drift coefficient. -/
theorem scalarPrecondFirstOrder_ne_zero_iff (g a b α β : ℝ) :
    -2 * g * a * b * (α - β) ≠ 0 ↔ g ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ α ≠ β := by
  simp only [mul_ne_zero_iff, sub_ne_zero, ne_eq]
  have h2 : (-2 : ℝ) ≠ 0 := by norm_num
  tauto

/-- Euclidean scalar step (`α = 1`, `β = 1`) has zero linear drift and pure `η ^ 2` leakage. -/
theorem scalarImbalance_euclidean_sub_eq (a b η g : ℝ) :
    -2 * g * a * b * ((1 : ℝ) - 1) = 0 ∧
      scalarImbalance (a - η * g * b) (b - η * g * a) - scalarImbalance a b =
        η ^ 2 * g ^ 2 * (b ^ 2 - a ^ 2) := by
  refine ⟨by ring, ?_⟩
  rw [show a - η * g * b = a - η * 1 * g * b by ring,
    show b - η * g * a = b - η * 1 * g * a by ring, scalarImbalance_preconditioned_sub_eq]; ring

private lemma width_d1 (m : Fin 3) : (MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).width m = 1 := by
  rw [MLPSpec.linear_width]; fin_cases m <;> rfl
private lemma sum_fin_one_of_eq {w : ℕ} (hw : w = 1) (f : Fin w → ℝ) :
    ∑ k : Fin w, f k = f ⟨0, by omega⟩ := by subst hw; exact Fin.sum_univ_one f

/-- Depth-`2`, width-`1` (`d = ![1, 1, 1]`) linear weights with `W 0 = b` and `W 1 = a`. -/
def scalarDeepLinearWeights (a b : ℝ) : (MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).Weights :=
  fun m ↦ Matrix.of fun _ _ ↦ if m.val = 0 then b else a

/-- Depth-`2`, width-`1` preconditioned step matrices `Q 0 = β * g * a` and `Q 1 = α * g * b`. -/
def scalarDeepLinearPrecond (a b α β g : ℝ) : (MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).Weights :=
  fun m ↦ Matrix.of fun _ _ ↦ if m.val = 0 then β * g * a else α * g * b

/-- End-to-end product `deepLinearProd` of `scalarDeepLinearWeights a b` has entry `a * b`. -/
theorem deepLinearProd_scalarDeepLinearWeights (a b : ℝ)
    (r : Fin ((MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).width (Fin.last 2)))
    (s : Fin ((MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).width 0)) :
    deepLinearProd ![1, 1, 1] (scalarDeepLinearWeights a b) r s = a * b := by
  have hs0 : s.val = 0 := by have h := s.isLt.trans_eq (width_d1 0); omega
  rw [deepLinearProd_def, prefixProd_succ, prefixProd_succ, prefixProd_zero]
  simp only [scalarDeepLinearWeights, Matrix.mul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Matrix.of_apply,
    sum_fin_one_of_eq (width_d1 _), Matrix.one_apply, Fin.ext_iff]
  rw [hs0]; norm_num

/-- On `L = 2`, `d = ![1, 1, 1]`, `adjacentImbalance` of `scalarDeepLinearWeights a b` has entry
`b ^ 2 - a ^ 2 = -scalarImbalance a b`. -/
theorem adjacentImbalance_scalarDeepLinearWeights (a b : ℝ)
    (r s : Fin ((MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).width ⟨1, by decide⟩)) :
    adjacentImbalance ![1, 1, 1] (scalarDeepLinearWeights a b) 0 (by decide) r s =
      -scalarImbalance a b := by
  rw [adjacentImbalance_def, scalarImbalance_def]
  simp only [scalarDeepLinearWeights, Matrix.sub_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_symm, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, sum_fin_one_of_eq (width_d1 _)]
  norm_num; ring

/-- Specializing `adjacentImbalance_preconditioned_sub_eq` to `L = 2`, `d = ![1, 1, 1]` recovers
the scalar preconditioned imbalance identity up to overall sign (`D_0 = -scalarImbalance a b`). -/
theorem adjacentImbalance_preconditioned_scalar_eq (a b η α β g : ℝ)
    (r : Fin ((MLPSpec.linear ![1, 1, 1] : MLPSpec ℝ 2).width ⟨1, by decide⟩)) :
    (adjacentImbalance ![1, 1, 1]
        (scalarDeepLinearWeights (a - η * α * g * b) (b - η * β * g * a)) 0 (by decide) -
      adjacentImbalance ![1, 1, 1] (scalarDeepLinearWeights a b) 0 (by decide)) r r =
        -(scalarImbalance (a - η * α * g * b) (b - η * β * g * a) - scalarImbalance a b) ∧
      ((-η) • precondFirstOrderBracket ![1, 1, 1] (scalarDeepLinearWeights a b)
          (scalarDeepLinearPrecond a b α β g) 0 (by decide) +
        η ^ 2 • precondSecondOrderTerm ![1, 1, 1]
          (scalarDeepLinearPrecond a b α β g) 0 (by decide)) r r =
        -(-2 * η * g * a * b * (α - β) + η ^ 2 * g ^ 2 * (α ^ 2 * b ^ 2 - β ^ 2 * a ^ 2)) := by
  have hstep := congr_fun (congr_fun (adjacentImbalance_preconditioned_sub_eq ![1, 1, 1]
    (scalarDeepLinearWeights a b)
    (scalarDeepLinearWeights (a - η * α * g * b) (b - η * β * g * a))
    (scalarDeepLinearPrecond a b α β g) η 0 (by decide) fun m ↦ by
      ext i j; fin_cases m <;> simp [scalarDeepLinearWeights, scalarDeepLinearPrecond] <;> ring)
    r) r
  have hlhs : (adjacentImbalance ![1, 1, 1]
      (scalarDeepLinearWeights (a - η * α * g * b) (b - η * β * g * a)) 0 (by decide) -
      adjacentImbalance ![1, 1, 1] (scalarDeepLinearWeights a b) 0 (by decide)) r r =
      -(scalarImbalance (a - η * α * g * b) (b - η * β * g * a) - scalarImbalance a b) := by
    simp only [Matrix.sub_apply, adjacentImbalance_scalarDeepLinearWeights]; ring
  exact ⟨hlhs, by rw [← hstep, hlhs, scalarImbalance_preconditioned_sub_eq]⟩

/-! ### Scalar toy landscape `(a * b - 1) ^ 2`, stalling, and minibatch activity -/

/-- Scalar quadratic product objective `ϕ(p) = (p - 1) ^ 2`. -/
def scalarToyLoss (p : ℝ) : ℝ := (p - 1) ^ 2
theorem scalarToyLoss_def (p : ℝ) : scalarToyLoss p = (p - 1) ^ 2 := rfl

/-- Product-space derivative of `scalarToyLoss`: `ϕ'(p) = 2 * (p - 1)`. -/
theorem hasDerivAt_scalarToyLoss (p : ℝ) : HasDerivAt scalarToyLoss (2 * (p - 1)) p :=
  (((hasDerivAt_id' p).sub_const 1).pow 2).congr_deriv (by ring)

/-- Left-factor partial derivative of `(a, b) ↦ scalarToyLoss (a * b)`. -/
theorem hasDerivAt_scalarToyLoss_left (a b : ℝ) :
    HasDerivAt (fun a' ↦ scalarToyLoss (a' * b)) (2 * (a * b - 1) * b) a :=
  hasDerivAt_comp_mul_left (hasDerivAt_scalarToyLoss (a * b))

/-- Right-factor partial derivative of `(a, b) ↦ scalarToyLoss (a * b)`. -/
theorem hasDerivAt_scalarToyLoss_right (a b : ℝ) :
    HasDerivAt (fun b' ↦ scalarToyLoss (a * b')) (2 * (a * b - 1) * a) b :=
  hasDerivAt_comp_mul_right (hasDerivAt_scalarToyLoss (a * b))

/-- `scalarToyLoss (a * b)` is nonnegative for all factor pairs `(a, b)`. -/
theorem scalarToyLoss_mul_nonneg (a b : ℝ) : 0 ≤ scalarToyLoss (a * b) := sq_nonneg (a * b - 1)
@[simp, grind =] theorem scalarToyLoss_eq_zero_iff {p : ℝ} : scalarToyLoss p = 0 ↔ p = 1 := by
  rw [scalarToyLoss_def, sq_eq_zero_iff, sub_eq_zero]

/-- The global-minimum manifold of `(a, b) ↦ scalarToyLoss (a * b)` is `a * b = 1`. -/
theorem scalarToyLoss_mul_eq_zero_iff {a b : ℝ} : scalarToyLoss (a * b) = 0 ↔ a * b = 1 :=
  scalarToyLoss_eq_zero_iff

/-- Every global minimum `(a, b)` on `a * b = 1` has squared Euclidean norm at least `2`. -/
theorem two_le_norm_sq_of_mul_eq_one {a b : ℝ} (hab : a * b = 1) : 2 ≤ a ^ 2 + b ^ 2 := by
  have h := two_mul_abs_le_scalar_norm_sq a b; rwa [hab, abs_one, mul_one] at h

/-- Among points on `a * b = 1`, the minimum squared norm `2` is attained strictly at `(±1, ±1)`. -/
theorem scalarToyLoss_minNorm_globalMin_iff {a b : ℝ} :
    (a ^ 2 + b ^ 2 = 2 ∧ a * b = 1) ↔ (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  refine ⟨fun ⟨hn, hp⟩ ↦ ?_, fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num⟩
  have hab : a = b := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hn - 2 * hp))
  subst hab; rcases sq_eq_one_iff.mp (show a ^ 2 = 1 by linear_combination hp) with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Both minimum-norm global minima `(±1, ±1)` have zero `scalarImbalance`. -/
theorem scalarImbalance_eq_zero_of_minNorm_globalMin {a b : ℝ}
    (h : a ^ 2 + b ^ 2 = 2 ∧ a * b = 1) : scalarImbalance a b = 0 := by
  rcases scalarToyLoss_minNorm_globalMin_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Initial imbalance at the benchmark initialization `(a₀, b₀) = (1, 6)` equals `-35`. -/
theorem scalarImbalance_one_six : scalarImbalance 1 6 = -35 := by norm_num [scalarImbalance_def]

/-- Gradient-flow memory from `(a₀, b₀) = (1, 6)`: any gradient-flow trajectory converging to a
global minimum `scalarToyLoss (aInf * bInf) = 0` preserves `scalarImbalance aInf bInf = -35` and
lands at squared norm `Real.sqrt 1229 > 2`. -/
theorem scalarToyLoss_gradientFlow_from_one_six {a b g : ℝ → ℝ} {aInf bInf : ℝ}
    (ha0 : a 0 = 1) (hb0 : b 0 = 6)
    (hflow : ∀ t ≥ 0, HasDerivAt a (-g t * b t) t ∧ HasDerivAt b (-g t * a t) t)
    (haInf : Filter.Tendsto a Filter.atTop (nhds aInf))
    (hbInf : Filter.Tendsto b Filter.atTop (nhds bInf)) (hmin : scalarToyLoss (aInf * bInf) = 0) :
    scalarImbalance aInf bInf = -35 ∧ aInf ^ 2 + bInf ^ 2 = Real.sqrt 1229 ∧
      2 < Real.sqrt 1229 := by
  obtain ⟨hD, hnorm⟩ := scalar_gradientFlow_norm_sq hflow haInf hbInf
    (scalarToyLoss_mul_eq_zero_iff.mp hmin)
  rw [ha0, hb0] at hD hnorm
  exact ⟨by rw [scalarImbalance_def, hD]; norm_num, by rw [hnorm]; congr 1; norm_num,
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩

/-- Coordinatewise Adam-type inverse-RMS step scale `1 / (Real.sqrt v + ε)`. -/
def adamPrecondScale (v ε : ℝ) : ℝ := 1 / (Real.sqrt v + ε)
theorem adamPrecondScale_def (v ε : ℝ) : adamPrecondScale v ε = 1 / (Real.sqrt v + ε) := rfl

/-- For any `v` and `0 < ε`, `Real.sqrt v + ε ≥ ε > 0` and `adamPrecondScale v ε ∈ (0, 1 / ε]`. -/
theorem adamPrecondScale_pos (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ε ≤ Real.sqrt v + ε ∧ 0 < Real.sqrt v + ε ∧
      0 < adamPrecondScale v ε ∧ adamPrecondScale v ε ≤ 1 / ε := by
  have hle : ε ≤ Real.sqrt v + ε := le_add_of_nonneg_left (Real.sqrt_nonneg v)
  have hden : 0 < Real.sqrt v + ε := hε.trans_le hle
  exact ⟨hle, hden, one_div_pos.mpr hden, one_div_le_one_div_of_le hε hle⟩

/-- Full-batch Adam/preconditioned stalling on `scalarToyLoss (a * b) = 0`: `g = 0` while
`Real.sqrt v + ε ≥ ε > 0`, freezing `(a, b)` and `scalarImbalance`. -/
theorem scalarToyLoss_fullBatch_adam_stall {a b ε : ℝ} (v_a v_b η : ℝ)
    (hmin : scalarToyLoss (a * b) = 0) (hε : 0 < ε) :
    let g := 2 * (a * b - 1)
    let a' := a - η * adamPrecondScale v_a ε * g * b
    let b' := b - η * adamPrecondScale v_b ε * g * a
    g = 0 ∧ ε ≤ Real.sqrt v_a + ε ∧ ε ≤ Real.sqrt v_b + ε ∧
      a' = a ∧ b' = b ∧ scalarImbalance a' b' = scalarImbalance a b := by
  have hg : 2 * (a * b - 1) = 0 := by rw [scalarToyLoss_mul_eq_zero_iff.mp hmin, sub_self, mul_zero]
  exact ⟨hg, (adamPrecondScale_pos v_a hε).1, (adamPrecondScale_pos v_b hε).1,
    by simp [hg], by simp [hg], by simp [hg]⟩

/-- Single-target scalar squared loss `(p - y) ^ 2` for minibatch target `y`. -/
def scalarSampleLoss (y p : ℝ) : ℝ := (p - y) ^ 2
theorem scalarSampleLoss_def (y p : ℝ) : scalarSampleLoss y p = (p - y) ^ 2 := rfl

/-- Product derivative of `scalarSampleLoss y` at `p` equals `2 * (p - y)`. -/
theorem hasDerivAt_scalarSampleLoss (y p : ℝ) : HasDerivAt (scalarSampleLoss y) (2 * (p - y)) p :=
  (((hasDerivAt_id' p).sub_const y).pow 2).congr_deriv (by ring)

/-- Mean of `scalarSampleLoss y p` over `{0, 1, 2}` equals `scalarToyLoss p + 2 / 3`. -/
theorem scalarSampleLoss_cyclic_mean_eq (p : ℝ) :
    (scalarSampleLoss 0 p + scalarSampleLoss 1 p + scalarSampleLoss 2 p) / 3 =
      scalarToyLoss p + 2 / 3 := by
  rw [scalarSampleLoss_def, scalarSampleLoss_def, scalarSampleLoss_def, scalarToyLoss_def]; ring

/-- Minibatch activity on `a * b = 1` for cyclic targets `{0, 1, 2}`: mean derivative is `0`, while
targets `0` and `2` have derivatives `2` and `-2`, keeping first-order drift nonzero if `α ≠ β`. -/
theorem scalarSampleLoss_cyclic_active_at_globalMin {a b α β : ℝ} (hab : a * b = 1) :
    let g0 := 2 * (a * b - 0); let g1 := 2 * (a * b - 1); let g2 := 2 * (a * b - 2)
    g0 = 2 ∧ g2 = -2 ∧ (g0 + g1 + g2) / 3 = 0 ∧
      (α ≠ β → -2 * g0 * a * b * (α - β) ≠ 0 ∧ -2 * g2 * a * b * (α - β) ≠ 0) := by
  have hc0 : -2 * (2 * (a * b - 0)) * a * b * (α - β) = -4 * (α - β) := by
    linear_combination (-4 * (a * b) - 4) * (α - β) * hab
  have hc2 : -2 * (2 * (a * b - 2)) * a * b * (α - β) = 4 * (α - β) := by
    linear_combination (-4 * (a * b) + 4) * (α - β) * hab
  refine ⟨by rw [hab]; norm_num, by rw [hab]; norm_num, by rw [hab]; norm_num, fun hαβ ↦ ?_⟩
  have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  exact ⟨hc0 ▸ mul_ne_zero (by norm_num) hsub, hc2 ▸ mul_ne_zero (by norm_num) hsub⟩

/-! ### Non-degenerate multi-layer intended-domain witness (`L = 3`, width `2`) -/

private lemma width_d3 (m : Fin 4) : (MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width m = 2 := by
  rw [MLPSpec.linear_width]; fin_cases m <;> rfl
private lemma sum_fin_two_of_eq {w : ℕ} (hw : w = 2) (f : Fin w → ℝ) :
    ∑ k : Fin w, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by subst hw; exact Fin.sum_univ_two f

/-- Explicit 3-layer width-`2` (`d = ![2, 2, 2, 2]`) non-diagonal full-rank weights. -/
def threeLayerRankTwoWeights : (MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).Weights :=
  fun m ↦ Matrix.of fun r s ↦
    if m.val = 1 then if r.val = 0 ∧ s.val = 1 then 0 else 1
    else if r.val = 1 ∧ s.val = 0 then 0 else 1

/-- Full-rank `2 × 2` identity product gradient on `MLPSpec.linear ![2, 2, 2, 2]`. -/
def threeLayerRankTwoGrad :
    Matrix (Fin ((MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width (Fin.last 3)))
      (Fin ((MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).width 0)) ℝ :=
  Matrix.of fun r s ↦ if r.val = s.val then 1 else 0

/-- Positive row-preconditioned layer directions `Q m = diag(2, 1) * H_m` on true `H_m`. -/
def threeLayerRankTwoPrecond : (MLPSpec.linear ![2, 2, 2, 2] : MLPSpec ℝ 3).Weights :=
  fun m ↦ Matrix.of fun r s ↦ (if r.val = 0 then (2 : ℝ) else 1) *
    inducedLayerGrad ![2, 2, 2, 2] threeLayerRankTwoWeights threeLayerRankTwoGrad m r s

/-- Every layer of `threeLayerRankTwoWeights` has a strictly nonzero off-diagonal entry. -/
theorem threeLayerRankTwoWeights_nonDiag :
    threeLayerRankTwoWeights 0 ⟨0, by rw [width_d3]; decide⟩ ⟨1, by rw [width_d3]; decide⟩ = 1 ∧
      threeLayerRankTwoWeights 1 ⟨1, by rw [width_d3]; decide⟩ ⟨0, by rw [width_d3]; decide⟩ = 1 ∧
      threeLayerRankTwoWeights 2 ⟨0, by rw [width_d3]; decide⟩ ⟨1, by rw [width_d3]; decide⟩ = 1 :=
  by simp [threeLayerRankTwoWeights]

/-- Non-vacuity of `precondFirstOrderBracket` on 3-layer rank-2 non-diagonal matrices. -/
theorem precondFirstOrderBracket_threeLayerRankTwo_ne_zero :
    precondFirstOrderBracket ![2, 2, 2, 2] threeLayerRankTwoWeights
        threeLayerRankTwoPrecond 0 (by decide) ≠ 0 ∧
      precondFirstOrderBracket ![2, 2, 2, 2] threeLayerRankTwoWeights
        threeLayerRankTwoPrecond 1 (by decide) ≠ 0 := by
  have hs1 := suffixProd_eq_mul ![2, 2, 2, 2] threeLayerRankTwoWeights 1 (by decide) (by decide)
  have hs2 := suffixProd_eq_mul ![2, 2, 2, 2] threeLayerRankTwoWeights 2 (by decide) (by decide)
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have hv := congr_fun (congr_fun h0 ⟨0, by rw [width_d3]; decide⟩) ⟨0, by rw [width_d3]; decide⟩
    revert hv; rw [precondFirstOrderBracket_def]
    simp only [threeLayerRankTwoPrecond, inducedLayerGrad_def, hs1, hs2, suffixProd_self,
      prefixProd_succ, prefixProd_zero, threeLayerRankTwoWeights, threeLayerRankTwoGrad,
      Matrix.sub_apply, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Matrix.one_apply, sum_fin_two_of_eq (width_d3 _), Fin.ext_iff]; norm_num
  · have hv := congr_fun (congr_fun h1 ⟨1, by rw [width_d3]; decide⟩) ⟨1, by rw [width_d3]; decide⟩
    revert hv; rw [precondFirstOrderBracket_def]
    simp only [threeLayerRankTwoPrecond, inducedLayerGrad_def, hs2, suffixProd_self,
      prefixProd_succ, prefixProd_zero, threeLayerRankTwoWeights, threeLayerRankTwoGrad,
      Matrix.sub_apply, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Matrix.one_apply, sum_fin_two_of_eq (width_d3 _), Fin.ext_iff]; norm_num

end
end
end Papers.arxiv_2605_29152
