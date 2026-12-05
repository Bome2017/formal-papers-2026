module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "A Unified Matrix-Spectral
   Framework for Stability and Interpretability in Deep Learning", arXiv:2602.01136 (v1),
   https://arxiv.org/abs/2602.01136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01136.AttributionAnisotropy
public import Papers.arxiv_2602_01136.SpectralSensitivity
public import Papers.arxiv_2602_01136.UnifiedStability

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Extensions to the Unified Matrix-Spectral Stability Framework

This module formalizes exact paper-terminology aliases for the matrix stability profile
`\mathrm{MSP}(f_\theta, \mathcal{D})`, one-sided Rayleigh curvature gradient-descent lemmas
for `exampleLossParam` without positive-semidefiniteness assumptions on the loss Hessian,
tight self-sample NTK conditioning and sample-based converse bounds, linear Jacobian-transpose
attribution stability `A_c(x) = J_f(x)ᵀ v_c`, and weight-only SERR with a strict positive
non-degeneracy lower bound and `2 × 2` `tanh` witness, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_01136.MatrixStabilityProfile` and
  `Papers.arxiv_2602_01136.matrixStabilityProfile` — exact paper-terminology aliases for
  Definition 3.2 (`\mathrm{MSP}(f_\theta, \mathcal{D})`).
* `Papers.arxiv_2602_01136.gdStep_descent_of_hessian_inner_le`,
  `Papers.arxiv_2602_01136.gdStep_nonincreasing_of_hessian_inner_le`,
  `Papers.arxiv_2602_01136.gdStep_descent_exampleLossParam`,
  `Papers.arxiv_2602_01136.gdStep_nonincreasing_exampleLossParam`, and
  `Papers.arxiv_2602_01136.gdStep_contraction_of_strongly_convex_ball_le` — one-sided
  Rayleigh curvature descent and contraction without `PosSemidef` assumptions.
* `Papers.arxiv_2602_01136.ntkGram_condNumber_self_le_of_lower_bound` and
  `Papers.arxiv_2602_01136.globalStabilityIndex_le_of_sample_secondOrder_bounds` — tight
  self-sample NTK condition-number bound and sample-supported quantitative converse.
* `Papers.arxiv_2602_01136.lipschitzWith_transpose_mulVec` and
  `Papers.arxiv_2602_01136.attribution_transpose_mulVec_lipschitz_of_contDiff` — Lipschitz
  stability of linear gradient-attribution maps `M ↦ Mᵀ v`.
* `Papers.arxiv_2602_01136.serrWeights`,
  `Papers.arxiv_2602_01136.serr_ge_mul_log_of_singularValue_ratio`, and
  `Papers.arxiv_2602_01136.serr_pos_fin2_witness` — weight-only SERR, positive lower bound
  under singular-value ratio control, and concrete `2 → 2 → 2` `Real.tanh` witness.

## Source correspondence

Corresponds to Definition 3.2 (`\mathrm{MSP}(f_\theta, \mathcal{D})`), Theorem 4.1, Section 5.2
(`\eqref{eq:serr}`), and Section 5.4
(`A_c(x) = J_f(x)ᵀ v_c`) of `preprint.tex` (`arXiv:2602.01136v1`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2602_01136

open TauCeti.Neuromanifold

/-! ### 1. Matrix Stability Profile aliases (Definition 3.2) -/

/-- Exact paper-terminology alias for `MatrixStabilitySummary`
(`\mathrm{MSP}(f_\theta, \mathcal{D})`). -/
abbrev MatrixStabilityProfile := MatrixStabilitySummary

/-- Exact paper-terminology alias for `matrixStabilitySummary`. -/
noncomputable abbrev matrixStabilityProfile {L N : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (A.width 0))) (ys : Fin N → Y) :
    MatrixStabilityProfile N :=
  matrixStabilitySummary A θ ℓ xs ys

/-! ### 2. One-sided Rayleigh curvature GD descent without `PosSemidef` -/

private theorem sub_sub_deriv_le_of_second_deriv_le_unit {g g' g'' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t)
    (hg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g' (g'' t) (Icc 0 1) t)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, g'' t ≤ C) : g 1 ≤ g 0 + g' 0 + C / 2 := by
  let φ : ℝ → ℝ := fun t ↦ g 0 + g' 0 * t + C / 2 * t ^ 2 - g t
  let φ' : ℝ → ℝ := fun t ↦ g' 0 + C * t - g' t
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht ↦
    ((by simpa using ((hasDerivAt_id t).const_mul (g' 0)).const_add (g 0) :
      HasDerivAt (fun r : ℝ ↦ g 0 + g' 0 * r) (g' 0) t).add
      (by convert (hasDerivAt_pow 2 t).const_mul (C / 2) using 1; push_cast; ring :
        HasDerivAt (fun r : ℝ ↦ C / 2 * r ^ 2) (C * t) t)).hasDerivWithinAt.sub (hg t ht)
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (C - g'' t) (Icc 0 1) t := fun t ht ↦
    (by simpa using ((hasDerivAt_id t).const_mul C).const_add (g' 0) :
      HasDerivAt (fun r : ℝ ↦ g' 0 + C * r) C t).hasDerivWithinAt.sub (hg' t ht)
  have hφ'_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ' t ht).continuousWithinAt)
    (fun t ht ↦ (hφ' t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ sub_nonneg.2 (hC t (interior_subset ht))
  have h01 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht ↦ (hφ t ht).continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).mono interior_subset) (fun t ht ↦ by
      simpa [φ'] using hφ'_mono (left_mem_Icc.2 zero_le_one) (interior_subset ht)
        (interior_subset ht).1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [φ] at h01
  linarith

private theorem quad_upper_bound_on_ball_of_hessian_inner_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hcurv : ∀ z ∈ ball η₀ r, ∀ v : P, ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {η η' : P} (hη : η ∈ ball η₀ r) (hη' : η' ∈ ball η₀ r) :
    F η' ≤ F η + ⟪gradient F η, η' - η⟫_ℝ + M / 2 * ‖η' - η‖ ^ 2 := by
  have hmaps : MapsTo (AffineMap.lineMap η η' : ℝ → P) (Icc (0 : ℝ) 1) (ball η₀ r) :=
    (convex_ball η₀ r).mapsTo_lineMap hη hη'
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ F (AffineMap.lineMap η η' s))
        ⟪gradient F (AffineMap.lineMap η η' t), η' - η⟫_ℝ (Icc 0 1) t := fun t ht ↦ by
    have hF := ((hdiff _ (hmaps ht)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (x := t))
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hF.hasDerivWithinAt
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ ⟪gradient F (AffineMap.lineMap η η' s), η' - η⟫_ℝ)
        ⟪fderiv ℝ (gradient F) (AffineMap.lineMap η η' t) (η' - η), η' - η⟫_ℝ
        (Icc 0 1) t := fun t ht ↦ by
    have hG := (innerSL ℝ (η' - η)).hasFDerivAt.comp_hasDerivAt t
      ((hgrad _ (hmaps ht)).hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (x := t)))
    simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      hG.hasDerivWithinAt
  have hle := sub_sub_deriv_le_of_second_deriv_le_unit h1 h2 fun t ht ↦
    hcurv (AffineMap.lineMap η η' t) (hmaps ht) (η' - η)
  simp only [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero] at hle
  linarith

/-- **One-sided Rayleigh curvature descent lemma**: if `⟪fderiv ℝ (gradient F) z v, v⟫ ≤ M * ‖v‖^2`
on `ball η₀ r` containing both `η` and `gdStep F α η`, then
`F (gdStep F α η) ≤ F η - α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2`. -/
theorem gdStep_descent_of_hessian_inner_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M α : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hcurv : ∀ z ∈ ball η₀ r, ∀ v : P, ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    {η : P} (hη : η ∈ ball η₀ r) (hstep : gdStep F α η ∈ ball η₀ r) :
    F (gdStep F α η) ≤ F η - α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2 := by
  have hquad := quad_upper_bound_on_ball_of_hessian_inner_le hdiff hgrad hcurv hη hstep
  have hsub : gdStep F α η - η = -(α • gradient F η) := by rw [gdStep_def]; abel
  rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  linarith

/-- Nonincreasing gradient-descent step `F (gdStep F α η) ≤ F η` for `0 < α < 2 / M` (`0 < M`)
under the one-sided Rayleigh curvature bound `⟪fderiv ℝ (gradient F) z v, v⟫ ≤ M * ‖v‖ ^ 2`. -/
theorem gdStep_nonincreasing_of_hessian_inner_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η₀ : P} {r M α : ℝ}
    (hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient F) z)
    (hcurv : ∀ z ∈ ball η₀ r, ∀ v : P, ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hM_pos : 0 < M) (hα0 : 0 < α) (hα : α < 2 / M)
    {η : P} (hη : η ∈ ball η₀ r) (hstep : gdStep F α η ∈ ball η₀ r) :
    F (gdStep F α η) ≤ F η := by
  have hdesc := gdStep_descent_of_hessian_inner_le hdiff hgrad hcurv hη hstep
  have hMα : M * α < 2 := (lt_div_iff₀' hM_pos).1 hα
  have hpos : 0 ≤ α * (1 - M * α / 2) * ‖gradient F η‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα0.le (by linarith)) (sq_nonneg _)
  linarith

/-- **Theorem 4.1(iv) (Single-example loss GD descent without `PosSemidef`)**: under `C^2`
activations and `C^2` loss on `ball η₀ r` with global stability index bounded by `S_bound`,
`gdStep` satisfies the `S_bound ^ 2` descent inequality without assuming `PosSemidef`. -/
theorem gdStep_descent_exampleLossParam {L n : ℕ} (A : MLPSpec ℝ L)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support)
    {η₀ : EuclideanSpace ℝ A.ParameterIndex} {r S_bound α : ℝ}
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hℓ_c2 : ∀ z ∈ ball η₀ r,
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A (toParameters A z) x))
    (hfin : ∀ z ∈ ball η₀ r, globalStabilityIndexENN A (toParameters A z) ℓ xs μ ν < ⊤)
    (hS : ∀ z ∈ ball η₀ r, globalStabilityIndex A (toParameters A z) ℓ xs μ ν ≤ S_bound)
    {η : EuclideanSpace ℝ A.ParameterIndex}
    (hη : η ∈ ball η₀ r) (hstep : gdStep (exampleLossParam A ℓ x y) α η ∈ ball η₀ r) :
    exampleLossParam A ℓ x y (gdStep (exampleLossParam A ℓ x y) α η) ≤
      exampleLossParam A ℓ x y η -
        α * (1 - S_bound ^ 2 * α / 2) * ‖gradient (exampleLossParam A ℓ x y) η‖ ^ 2 := by
  have hmlp : ContDiff ℝ 2 (fun z ↦ mlpEuclidean A (toParameters A z) x) :=
    contDiff_mlpEuclidean_param A hact x
  have hFc2 : ∀ z ∈ ball η₀ r, ContDiffAt ℝ 2 (exampleLossParam A ℓ x y) z := fun z hz ↦ by
    rw [show exampleLossParam A ℓ x y =
        (fun yhat ↦ ℓ yhat y) ∘ (fun z' ↦ mlpEuclidean A (toParameters A z') x) from
      funext fun z' ↦ exampleLossParam_def A ℓ x y z']
    exact (hℓ_c2 z hz).comp z hmlp.contDiffAt
  have hdiff : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (exampleLossParam A ℓ x y) z := fun z hz ↦
    (hFc2 z hz).differentiableAt (by norm_num)
  have hgrad : ∀ z ∈ ball η₀ r, DifferentiableAt ℝ (gradient (exampleLossParam A ℓ x y)) z :=
    fun z hz ↦ ((hFc2 z hz).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine gdStep_descent_of_hessian_inner_le hdiff hgrad (fun z hz v ↦ ?_) hη hstep
  have hdiff_nhds :
      ∀ᶠ η' in 𝓝 (ofParameters A (toParameters A z)),
        DifferentiableAt ℝ (exampleLossParam A ℓ x y) η' := by
    rw [ofParameters_toParameters]
    exact eventually_of_mem (isOpen_ball.mem_nhds hz) hdiff
  have hgrad_at :
      DifferentiableAt ℝ (gradient (exampleLossParam A ℓ x y))
        (ofParameters A (toParameters A z)) := by
    rw [ofParameters_toParameters]; exact hgrad z hz
  have hsymm : (lossHessian A (toParameters A z) ℓ x y).IsSymm :=
    lossHessian_isSymm A (toParameters A z) ℓ x y hdiff_nhds hgrad_at
  have hlin : fderiv ℝ (gradient (exampleLossParam A ℓ x y)) z v =
      (lossHessian A (toParameters A z) ℓ x y).toEuclideanLin v := by
    have heq := LinearMap.congr_fun (toEuclideanLin_lossHessian A (toParameters A z) ℓ x y) v
    rw [ofParameters_toParameters] at heq
    exact heq.symm
  rw [hlin, real_inner_comm]
  have hray := inner_toEuclideanLin_le_symmMaxEigenvalue hsymm v
  have hmax := lossHessian_symmMaxEigenvalue_le_sq A (toParameters A z) ℓ xs (hfin z hz) hxy
  have hSsq : globalStabilityIndex A (toParameters A z) ℓ xs μ ν ^ 2 ≤ S_bound ^ 2 :=
    pow_le_pow_left₀ (globalStabilityIndex_nonneg _ _ _ _ _ _) (hS z hz) 2
  exact hray.trans (mul_le_mul_of_nonneg_right (hmax.trans hSsq) (sq_nonneg _))

/-- Nonincreasing single-example loss step `exampleLossParam A ℓ x y (gdStep ...) ≤ ...`
for `0 < α < 2 / S_bound ^ 2` (`0 < S_bound`), without any `PosSemidef` assumption. -/
theorem gdStep_nonincreasing_exampleLossParam {L n : ℕ} (A : MLPSpec ℝ L)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    {x : EuclideanSpace ℝ (Fin (A.width 0))} {y : Y} (hxy : (x, y) ∈ (μ.prod ν).support)
    {η₀ : EuclideanSpace ℝ A.ParameterIndex} {r S_bound α : ℝ}
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hℓ_c2 : ∀ z ∈ ball η₀ r,
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A (toParameters A z) x))
    (hfin : ∀ z ∈ ball η₀ r, globalStabilityIndexENN A (toParameters A z) ℓ xs μ ν < ⊤)
    (hS : ∀ z ∈ ball η₀ r, globalStabilityIndex A (toParameters A z) ℓ xs μ ν ≤ S_bound)
    (hS_pos : 0 < S_bound) (hα0 : 0 < α) (hα : α < 2 / S_bound ^ 2)
    {η : EuclideanSpace ℝ A.ParameterIndex}
    (hη : η ∈ ball η₀ r) (hstep : gdStep (exampleLossParam A ℓ x y) α η ∈ ball η₀ r) :
    exampleLossParam A ℓ x y (gdStep (exampleLossParam A ℓ x y) α η) ≤
      exampleLossParam A ℓ x y η := by
  have hdesc := gdStep_descent_exampleLossParam A ℓ xs hxy hact hℓ_c2 hfin hS hη hstep
  have hSα : S_bound ^ 2 * α < 2 := (lt_div_iff₀' (sq_pos_of_pos hS_pos)).1 hα
  have hpos : 0 ≤ α * (1 - S_bound ^ 2 * α / 2) * ‖gradient (exampleLossParam A ℓ x y) η‖ ^ 2 :=
    mul_nonneg (mul_nonneg hα0.le (by linarith)) (sq_nonneg _)
  linarith

/-- Local gradient-descent contraction on a strongly convex ball when the upper curvature
constant `M` satisfies `M ≤ S_bound ^ 2` and `0 < α < 2 / S_bound ^ 2`. -/
theorem gdStep_contraction_of_strongly_convex_ball_le {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] {F : P → ℝ} {η_star : P} {r γ M S_bound α : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hγM : γ ≤ M) (hMS : M ≤ S_bound ^ 2)
    (hstat : gradient F η_star = 0)
    (hdiff : ∀ z ∈ ball η_star r, DifferentiableAt ℝ F z)
    (hgrad : ∀ z ∈ ball η_star r, DifferentiableAt ℝ (gradient F) z)
    (hbracket : ∀ z ∈ ball η_star r, ∀ v : P,
      γ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ∧
        ⟪fderiv ℝ (gradient F) z v, v⟫_ℝ ≤ M * ‖v‖ ^ 2)
    (hα0 : 0 < α) (hα : α < 2 / S_bound ^ 2) :
    let q : ℝ := max |1 - α * γ| |1 - α * M|
    q < 1 ∧
      (∀ η ∈ ball η_star r,
        ‖gdStep F α η - η_star‖ ≤ q * ‖η - η_star‖ ∧
          (η ≠ η_star → ‖gdStep F α η - η_star‖ < ‖η - η_star‖)) ∧
      (∀ η ∈ ball η_star r, ∀ k : ℕ,
        (gdStep F α)^[k] η ∈ ball η_star r ∧
          ‖(gdStep F α)^[k] η - η_star‖ ≤ q ^ k * ‖η - η_star‖) ∧
      (∀ η ∈ ball η_star r,
        Tendsto (fun k : ℕ ↦ (gdStep F α)^[k] η) atTop (𝓝 η_star)) := by
  have hM_pos : 0 < M := lt_of_lt_of_le hγ hγM
  have hS_pos : 0 < S_bound ^ 2 := lt_of_lt_of_le hM_pos hMS
  have hαS : α * S_bound ^ 2 < 2 := (lt_div_iff₀ hS_pos).1 hα
  have hαM : α < 2 / M := (lt_div_iff₀ hM_pos).2 (by nlinarith)
  exact gdStep_contraction_of_strongly_convex_ball hr hγ hγM hstat hdiff hgrad hbracket hα0 hαM

/-! ### 3. Self-sample NTK conditioning and sample-based converse -/

/-- **Theorem 4.1(iii) (Tight self-sample NTK condition-number bound)**: on the sample `xs`
defining `globalStabilityIndex`, `ntkCondNumber A θ xs ≤ (1 / γ) * 𝔖 ^ 2`. -/
theorem ntkGram_condNumber_self_le_of_lower_bound {L n : ℕ} (A : MLPSpec ℝ L) (θ : A.Parameters)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0))) (hn : 0 < n)
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y}
    (hsupp_ne : (μ.prod ν).support.Nonempty)
    (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤) {γ : ℝ} (hγ : 0 < γ)
    (hγ_lb : ∀ v : EuclideanSpace ℝ (Fin n),
      γ * ‖v‖ ^ 2 ≤ ⟪v, (ntkGram A θ xs).toEuclideanLin v⟫_ℝ) :
    ntkCondNumber A θ xs ≤ (1 / γ) * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hsupp_ne
  have h1 := ntkCondNumber_le_l2_opNorm_div_of_lower_bound A θ xs hn hγ hγ_lb
  have h2 := l2_opNorm_ntkGram_le_globalStabilityIndex_sq A θ ℓ xs hfin hxy₀
  calc ntkCondNumber A θ xs
      ≤ ‖ntkGram A θ xs‖ / γ := h1
    _ ≤ globalStabilityIndex A θ ℓ xs μ ν ^ 2 / γ := div_le_div_of_nonneg_right h2 hγ.le
    _ = (1 / γ) * globalStabilityIndex A θ ℓ xs μ ν ^ 2 := by ring

/-- **Sample-supported quantitative converse**: when every training input `xs i` lies in
`μ.support`, `symmMaxEigenvalue (ntkGram A θ xs)` is bounded by `n * min(C, p) * B_g ^ 2`. -/
theorem globalStabilityIndex_le_of_sample_secondOrder_bounds {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    (μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))) (ν : Measure Y)
    (hxs : ∀ i : Fin n, xs i ∈ μ.support)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    (hℓ_c2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ContDiffAt ℝ 2 (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x))
    {L_f B_g L_ℓ L_ℓ2 B_f2 : ℝ} (hLf0 : 0 ≤ L_f) (hLℓ : 0 ≤ L_ℓ) (hLℓ2 : 0 ≤ L_ℓ2)
    (hLf : ∀ x ∈ μ.support, DifferentiableAt ℝ (mlpEuclidean A θ) x →
      ∃ s ∈ 𝓝 x, LipschitzOnWith L_f.toNNReal (mlpEuclidean A θ) s)
    (hBg : open scoped Matrix.Norms.L2Operator in ∀ x ∈ μ.support, ‖paramJacobian A θ x‖ ≤ B_g)
    (hℓ1 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fun yhat ↦ ℓ yhat y) (mlpEuclidean A θ x)‖ ≤ L_ℓ)
    (hℓ2 : ∀ x y, (x, y) ∈ (μ.prod ν).support →
      ‖fderiv ℝ (fderiv ℝ (fun yhat ↦ ℓ yhat y)) (mlpEuclidean A θ x)‖ ≤ L_ℓ2)
    (hf2 : ∀ x ∈ μ.support,
      ‖fderiv ℝ (fun η ↦ fderiv ℝ (fun η' ↦ mlpEuclidean A (toParameters A η') x) η)
        (ofParameters A θ)‖ ≤ B_f2) :
    globalStabilityIndexENN A θ ℓ xs μ ν < ⊤ ∧
      globalStabilityIndex A θ ℓ xs μ ν ≤
        max (max L_f B_g)
          (max (Real.sqrt ((n : ℝ) *
              (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ)) * B_g)
            (Real.sqrt (L_ℓ2 * B_g ^ 2 + L_ℓ * B_f2))) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨hfin, hle⟩ := globalStabilityIndex_le_of_secondOrder_bounds A θ ℓ xs μ ν
    hact hℓ_c2 hLf0 hLℓ hLℓ2 hLf hBg hℓ1 hℓ2 hf2
  refine ⟨hfin, hle.trans ?_⟩
  have hntk : Real.sqrt (symmMaxEigenvalue (ntkGram A θ xs)) ≤
      Real.sqrt ((n : ℝ) *
        (min (A.width (Fin.last L)) (Fintype.card A.ParameterIndex) : ℝ)) * B_g := by
    by_cases hn : n = 0
    · subst hn
      rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef A θ xs)]
      have h0 : ntkGram A θ xs = 0 := Subsingleton.elim _ _
      simp [h0]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hBg0 : 0 ≤ B_g := (norm_nonneg _).trans (hBg (xs ⟨0, hnpos⟩) (hxs ⟨0, hnpos⟩))
      rw [symmMaxEigenvalue_posSemidef_eq_l2_opNorm (ntkGram_posSemidef A θ xs)]
      have hgram := l2_opNorm_ntkGram_le_card_mul_min_mul_sq A θ xs fun i ↦ hBg (xs i) (hxs i)
      refine (Real.sqrt_le_sqrt hgram).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hBg0]
  gcongr

/-! ### 4. Linear Jacobian-transpose attribution stability -/

open scoped Matrix.Norms.L2Operator in
/-- The linear attribution map `M ↦ WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)` is `‖v‖₊`-Lipschitz with
respect to the `ℓ²` operator norm on matrices. -/
theorem lipschitzWith_transpose_mulVec {C d : ℕ} (v : EuclideanSpace ℝ (Fin C)) :
    LipschitzWith ‖v‖₊ (fun M : Matrix (Fin C) (Fin d) ℝ ↦ WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)) := by
  refine LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : WithLp.toLp 2 (M₁ᵀ *ᵥ v.ofLp) - WithLp.toLp 2 (M₂ᵀ *ᵥ v.ofLp) =
      (M₁ - M₂)ᵀ.toEuclideanLin v := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub]
  rw [hdiff]
  calc ‖(M₁ - M₂)ᵀ.toEuclideanLin v‖
      ≤ ‖(M₁ - M₂)ᵀ.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm ((M₁ - M₂)ᵀ.toEuclideanLin.toContinuousLinearMap) v
    _ = ‖(M₁ - M₂)ᵀ‖ * ‖v‖ := rfl
    _ = ‖M₁ - M₂‖ * ‖v‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          congrArg (· * ‖v‖) (Matrix.l2_opNorm_conjTranspose (M₁ - M₂))
    _ = (‖v‖₊ : ℝ) * ‖M₁ - M₂‖ := by rw [coe_nnNorm, mul_comm]

/-- Attribution stability for linear gradient attributions `A_c(x) = J_f(x)ᵀ v_c` on bounded
convex subdomains `S ⊆ \mathrm{supp}(\mu)` under `C^2` hidden activations. -/
theorem attribution_transpose_mulVec_lipschitz_of_contDiff {L n : ℕ} (A : MLPSpec ℝ L)
    (θ : A.Parameters) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ℓ : EuclideanSpace ℝ (Fin (A.width (Fin.last L))) → Y → ℝ)
    (xs : Fin n → EuclideanSpace ℝ (Fin (A.width 0)))
    {μ : Measure (EuclideanSpace ℝ (Fin (A.width 0)))} {ν : Measure Y} [SFinite ν]
    (hν : ν.support.Nonempty) (hfin : globalStabilityIndexENN A θ ℓ xs μ ν < ⊤)
    (hact : ∀ j : Fin (L - 1), ContDiff ℝ 2 (A.activation j))
    {S : Set (EuclideanSpace ℝ (Fin (A.width 0)))} (hS_sub : S ⊆ μ.support)
    (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (v : EuclideanSpace ℝ (Fin (A.width (Fin.last L)))) :
    ∃ C_attr : ℝ, 0 ≤ C_attr ∧ ∀ x ∈ S, ∀ x' ∈ S,
      ‖WithLp.toLp 2 ((inputJacobian A θ x)ᵀ *ᵥ v.ofLp) -
          WithLp.toLp 2 ((inputJacobian A θ x')ᵀ *ᵥ v.ofLp)‖ ≤
        C_attr * globalStabilityIndex A θ ℓ xs μ ν * ‖x - x'‖ :=
  attribution_lipschitz_mul_globalStabilityIndex_of_contDiff A θ ℓ xs hν hfin hact hS_sub hS_bdd
    hS_conv (fun M ↦ WithLp.toLp 2 (Mᵀ *ᵥ v.ofLp)) (lipschitzWith_transpose_mulVec v)

/-! ### 5. Weight-only SERR, positive lower bound, and `2 × 2` witness -/

/-- Weight-only Spectral Entropy of the Random Regime (`SERR` over bias-free weights):
`\mathbb{E}_{w \sim \mathbb{P}}[H_{\mathrm{nuc}}(J_f(x; (w, 0)))]`. -/
@[expose] noncomputable def serrWeights {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.WeightIndex)) (x : EuclideanSpace ℝ (Fin (A.width 0))) : ℝ :=
  ∫ w, (inputJacobian A (A.zeroBias (A.weightEquiv w.ofLp)) x).nuclearSpectralEntropy ∂ℙ

/-- Definitional equation for `serrWeights`. -/
theorem serrWeights_def {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.WeightIndex)) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    serrWeights A ℙ x =
      ∫ w, (inputJacobian A (A.zeroBias (A.weightEquiv w.ofLp)) x).nuclearSpectralEntropy ∂ℙ := rfl

/-- `serrWeights A ℙ x` is always nonnegative. -/
theorem serrWeights_nonneg {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.WeightIndex)) (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    0 ≤ serrWeights A ℙ x :=
  integral_nonneg fun _ ↦ Matrix.nuclearSpectralEntropy_nonneg _

private lemma measurable_inputJacobian_param_ext {L : ℕ} (A : MLPSpec ℝ L)
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0))) :
    Measurable (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      inputJacobian A (toParameters A η) x) := by
  let F : EuclideanSpace ℝ A.ParameterIndex → EuclideanSpace ℝ (Fin (A.width 0)) →
      EuclideanSpace ℝ (Fin (A.width (Fin.last L))) := fun η z ↦ mlpEuclidean A (toParameters A η) z
  have hF_cont : Continuous F.uncurry := by
    rw [show F.uncurry = fun p : EuclideanSpace ℝ A.ParameterIndex ×
        EuclideanSpace ℝ (Fin (A.width 0)) ↦
        evalPrefixEuclidean A (toParameters A p.1) (Fin.last L) p.2 from
      funext fun p ↦ mlpEuclidean_def A (toParameters A p.1) p.2]
    exact (contDiff_evalPrefixEuclidean_param_prod A (n := 0)
      (fun j ↦ contDiff_zero.mpr (hact j)) (Fin.last L)).continuous
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  rw [show (fun η : EuclideanSpace ℝ A.ParameterIndex ↦
      inputJacobian A (toParameters A η) x i j) =
      fun η ↦ fderiv ℝ (F η) x (EuclideanSpace.single j 1) i from
    funext fun η ↦ inputJacobian_apply A (toParameters A η) x i j]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable.comp
    ((measurable_fderiv_apply_const_with_param ℝ hF_cont (EuclideanSpace.single j 1)).comp
      (measurable_id.prodMk measurable_const))

/-- **SERR strictly positive non-degeneracy lower bound**: if on a measurable event `E` with
`ℙ(E) ≥ δ > 0` the input Jacobian `J_f(x)` is nonzero and all its singular values satisfy
`c * σ₀(J_f(x)) ≤ σ_k(J_f(x))` (`c > 0`), then `δ * Real.log (min(C, d) * c) ≤ serr A ℙ x`. -/
theorem serr_ge_mul_log_of_singularValue_ratio {L : ℕ} (A : MLPSpec ℝ L)
    (ℙ : Measure (EuclideanSpace ℝ A.ParameterIndex)) [IsProbabilityMeasure ℙ]
    (hact : ∀ j : Fin (L - 1), Continuous (A.activation j))
    (x : EuclideanSpace ℝ (Fin (A.width 0)))
    (E : Set (EuclideanSpace ℝ A.ParameterIndex)) (hE : MeasurableSet E)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hℙ : ENNReal.ofReal δ ≤ ℙ E)
    (h0 : ∀ η ∈ E, inputJacobian A (toParameters A η) x ≠ 0)
    (hratio : ∀ η ∈ E, ∀ k : Fin (min (A.width (Fin.last L)) (A.width 0)),
      c * (inputJacobian A (toParameters A η) x).singularValuesFin ⟨0, by simpa using k.pos⟩ ≤
        (inputJacobian A (toParameters A η) x).singularValuesFin ⟨k.val, by simpa using k.isLt⟩) :
    δ * Real.log (((min (A.width (Fin.last L)) (A.width 0) : ℕ) : ℝ) * c) ≤ serr A ℙ x := by
  let r := min (A.width (Fin.last L)) (A.width 0)
  by_cases hr0 : r = 0
  · have hlog : Real.log (((r : ℕ) : ℝ) * c) = 0 := by simp [hr0]
    rw [hlog, mul_zero]
    exact serr_nonneg A ℙ x
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    let C := Real.log ((r : ℝ) * c)
    rcases le_total C 0 with hC_le | hC_ge
    · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le hC_le).trans (serr_nonneg A ℙ x)
    · have hmn : 0 < min (Fintype.card (Fin (A.width (Fin.last L))))
          (Fintype.card (Fin (A.width 0))) := by simpa [r] using hr
      have hpt : ∀ η ∈ E, C ≤ (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy := by
        intro η hη
        let J := inputJacobian A (toParameters A η) x
        have hJ0 : J ≠ 0 := h0 η hη
        let e : Fin r ≃ Fin (min (Fintype.card (Fin (A.width (Fin.last L))))
            (Fintype.card (Fin (A.width 0)))) := finCongr (by simp [r])
        have hsum_le : ((r : ℝ) * c) * J.singularValuesFin ⟨0, hmn⟩ ≤
            ∑ j, J.singularValuesFin j := by
          calc ((r : ℝ) * c) * J.singularValuesFin ⟨0, hmn⟩
              = ∑ _k : Fin r, c * J.singularValuesFin ⟨0, hmn⟩ := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ ≤ ∑ k : Fin r, J.singularValuesFin (e k) :=
                Finset.sum_le_sum fun k _ ↦ hratio η hη k
            _ = ∑ j, J.singularValuesFin j := Fintype.sum_equiv e _ _ fun _ ↦ rfl
        have hsum_pos : 0 < ∑ j, J.singularValuesFin j := by
          have hne : J.singularValuesFin ≠ 0 := mt (Matrix.singularValuesFin_eq_zero_iff J).mp hJ0
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
          exact lt_of_lt_of_le ((J.singularValuesFin_nonneg i).lt_of_ne' hi)
            (Finset.single_le_sum (fun j _ ↦ J.singularValuesFin_nonneg j) (Finset.mem_univ i))
        have hw0_pos : 0 < J.nuclearSpectralWeights ⟨0, hmn⟩ := by
          rw [Matrix.nuclearSpectralWeights_apply]
          refine div_pos ?_ hsum_pos
          have hne : J.singularValuesFin ≠ 0 := mt (Matrix.singularValuesFin_eq_zero_iff J).mp hJ0
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
          exact lt_of_lt_of_le ((J.singularValuesFin_nonneg i).lt_of_ne' hi)
            (J.singularValuesFin_antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        have hrc_pos : 0 < (r : ℝ) * c := mul_pos (Nat.cast_pos.mpr hr) hc
        have hw0_le : J.nuclearSpectralWeights ⟨0, hmn⟩ ≤ ((r : ℝ) * c)⁻¹ := by
          rw [le_inv_comm₀ hw0_pos hrc_pos, Matrix.nuclearSpectralWeights_apply,
            inv_div, le_div_iff₀ (by
              have : 0 < J.singularValuesFin ⟨0, hmn⟩ :=
                (div_pos_iff_of_pos_right hsum_pos).mp hw0_pos
              exact this)]
          exact hsum_le
        have hlog_le : -Real.log (J.nuclearSpectralWeights ⟨0, hmn⟩) ≥ C := by
          have hl := Real.log_le_log hw0_pos hw0_le
          rw [Real.log_inv] at hl
          linarith
        exact hlog_le.trans (Matrix.neg_log_nuclearSpectralWeights_zero_le_nuclearSpectralEntropy
          hJ0 hmn)
      let B := max 1 ((min (Fintype.card (Fin (A.width (Fin.last L))))
        (Fintype.card (Fin (A.width 0))) : ℕ) : ℝ)
      have hint : Integrable
          (fun η ↦ (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy) ℙ :=
        Integrable.of_bound (measurable_nuclearSpectralEntropy.comp
          (measurable_inputJacobian_param_ext A hact x)).aestronglyMeasurable B
          (ae_of_all ℙ fun η ↦ by
            rw [Real.norm_of_nonneg (Matrix.nuclearSpectralEntropy_nonneg _)]
            exact (Matrix.nuclearSpectralEntropy_le_log_min_card _).trans
              ((Real.log_le_self (Nat.cast_nonneg _)).trans (le_max_right _ _)))
      have hset : C * ℙ.real E ≤
          ∫ η in E, (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ := by
        simpa [integral_const, smul_eq_mul, mul_comm] using
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ℙ E))
            hint.integrableOn hE hpt
      have hfull : ∫ η in E, (inputJacobian A (toParameters A η) x).nuclearSpectralEntropy ∂ℙ ≤
          serr A ℙ x :=
        setIntegral_le_integral hint (ae_of_all ℙ fun _ ↦ Matrix.nuclearSpectralEntropy_nonneg _)
      have hδ_le : δ ≤ ℙ.real E := by
        have hreal := ENNReal.toReal_mono (measure_ne_top ℙ E) hℙ
        rwa [ENNReal.toReal_ofReal hδ.le] at hreal
      calc δ * C ≤ ℙ.real E * C := mul_le_mul_of_nonneg_right hδ_le hC_ge
        _ = C * ℙ.real E := mul_comm _ _
        _ ≤ serr A ℙ x := hset.trans hfull

/-- Concrete depth-2 `2 → 2 → 2` `MLPSpec` with `Real.tanh` hidden activations. -/
noncomputable abbrev id2TanhSpec : MLPSpec ℝ 2 where
  width _ := 2
  activation _ := Real.tanh

/-- Identity weight matrices at both layers of `id2TanhSpec`. -/
@[expose] noncomputable def id2TanhWeights : id2TanhSpec.Weights := fun _ ↦ 1

/-- Identity weights with zero biases for `id2TanhSpec`. -/
@[expose] noncomputable def id2TanhParams : id2TanhSpec.Parameters :=
  id2TanhSpec.zeroBias id2TanhWeights

/-- **Concrete `2 × 2` `Real.tanh` witness**: at `x = 0` with identity weights and zero biases,
`inputJacobian id2TanhSpec id2TanhParams 0 = 1`, `0 < serr ...`, and `0 < serrWeights ...`. -/
theorem serr_pos_fin2_witness :
    inputJacobian id2TanhSpec id2TanhParams 0 = 1 ∧
      0 < serr id2TanhSpec (Measure.dirac (ofParameters id2TanhSpec id2TanhParams)) 0 ∧
      0 < serrWeights id2TanhSpec
        (Measure.dirac (WithLp.toLp 2 (id2TanhSpec.weightEquiv.symm id2TanhWeights))) 0 := by
  have hjac : inputJacobian id2TanhSpec id2TanhParams 0 = 1 := by
    rw [inputJacobian_eq_productJacobian_of_differentiableAt id2TanhSpec id2TanhParams 0
      fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt, productJacobian_def]
    have hpre0 : ∀ j : Fin 2, preActivation id2TanhSpec id2TanhParams 0 0 j = 0 := fun j ↦ by
      simp [id2TanhParams, id2TanhWeights]
    have hdiag0 : layerDerivDiag id2TanhSpec id2TanhParams 0 0 = 1 := by
      ext a b; rw [layerDerivDiag_apply]; by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, id2TanhSpec.layerActivation_of_lt (0 : Fin 2) (by decide),
          Matrix.one_apply_eq]
        rw [hpre0 a, Real.deriv_tanh, Real.cosh_zero]; norm_num
      · simp [hab]
    have hdiag1 : layerDerivDiag id2TanhSpec id2TanhParams 0 1 = 1 :=
      layerDerivDiag_of_val_add_one_eq id2TanhSpec id2TanhParams 0 1 rfl
    have hzero : prefixProductJacobian id2TanhSpec id2TanhParams 0 (Fin.castSucc 0) = 1 :=
      prefixProductJacobian_zero id2TanhSpec id2TanhParams 0
    change prefixProductJacobian id2TanhSpec id2TanhParams 0 (Fin.succ 1) = 1
    rw [prefixProductJacobian_succ, hdiag1]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) * (id2TanhParams 1).1 *
      prefixProductJacobian id2TanhSpec id2TanhParams 0 (Fin.succ 0) = 1
    rw [prefixProductJacobian_succ, hdiag0, hzero]; simp [id2TanhParams, id2TanhWeights]
  have hent : (1 : Matrix (Fin 2) (Fin 2) ℝ).nuclearSpectralEntropy = Real.log 2 := by
    have hsv := Matrix.singularValuesFin_diagonal_of_antitone (𝕜 := ℝ) ![(1 : ℝ), (1 : ℝ)]
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    have hdiag1 : Matrix.diagonal (fun i ↦ RCLike.ofReal (![(1 : ℝ), (1 : ℝ)] i)) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag1] at hsv
    simpa using (Matrix.nuclearSpectralEntropy_eq_log_min_card_iff
      (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0)).mpr
      ⟨1, zero_lt_one, fun ⟨i, hi_lt⟩ ↦ by
        have hi2 : i < 2 := by simpa using hi_lt
        have hi := congrFun hsv ⟨i, hi_lt⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simpa using hi⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hserr : serr id2TanhSpec (Measure.dirac (ofParameters id2TanhSpec id2TanhParams)) 0 =
      Real.log 2 := by rw [serr_def, integral_dirac, toParameters_ofParameters, hjac, hent]
  have hserrW : serrWeights id2TanhSpec
      (Measure.dirac (WithLp.toLp 2 (id2TanhSpec.weightEquiv.symm id2TanhWeights))) 0 =
      Real.log 2 := by
    simp only [serrWeights_def, integral_dirac, Equiv.apply_symm_apply]
    exact (congrArg Matrix.nuclearSpectralEntropy hjac).trans hent
  exact ⟨hjac, hserr ▸ hlog2, hserrW ▸ hlog2⟩

end Papers.arxiv_2602_01136
