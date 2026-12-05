module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vaidya, "Discovering the
   Kalman-Bucy-Koopman Filter", arXiv:2606.30487v1, https://arxiv.org/abs/2606.30487. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_30487.MatrixBridge

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Euclidean Jacobians, Mortensen Minimum-Energy Action, and Koopman Pullback Metric

Formalization of the variational minimum-energy formulation and Koopman pullback metric in
Section III (lines 532–740) of Umesh Vaidya, *"Discovering the Kalman-Bucy-Koopman Filter"*
(`arXiv:2606.30487v1`):

* Euclidean Jacobian matrix `jacobianMatrix`, operator identification `matCLM_jacobianMatrix`,
  chain-rule `hasGradientAt_comp_fderiv`, and symmetric quadratic-form gradients;
* State-space Mortensen minimum-energy action, Koopman pullback noise metric
  $R_1(x) = J_\Phi(x)^\top R^{-1} J_\Phi(x)$, Koopman action, and
  exact pullback equivalence `koopmanAction_eq_mortensenAction` (together with the concrete
  counterexample `erratum_eq31_inv_ne_R1` for the printed $R_1^{-1}$ exponent in Eq. (31)).

## Main declarations

* `jacobianMatrix`, `matCLM_jacobianMatrix`, `jacobianMatrix_matCLM_comp`,
  `hasGradientAt_comp_fderiv`, `hasGradientAt_half_quadratic`,
  `hasGradientAt_half_sub_quadratic`: Jacobian operator bridge and gradient calculus.
* `koopmanMetricR1`, `isSymm_koopmanMetricR1`, `posDef_koopmanMetricR1`, `koopmanMetricR1_inv`,
  `inner_koopmanMetricR1`: Koopman coordinate noise metric $R_1(x)$ and its inverse.
* `mortensenAction`, `mortensenInitialCost`, `koopmanAction`,
  `koopmanAction_eq_mortensenAction`, `erratum_eq31_inv_ne_R1`: Mortensen and Koopman actions
  plus the Eq. (31) erratum counterexample.

## Source correspondence

Corresponds to `NonlinearEstimation.tex`, Section III
(lines 532–708): Eqs. (19)–(21) and Eq. (31).

## Formalization Notes

* Line 697 (Eq. (31)): prints $u^\top R_1^{-1}(x) u$ instead of
  $u^\top R_1(x) u$ (disproved in `erratum_eq31_inv_ne_R1`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2606_30487

section JacobianAndGradient

/-- Fréchet Jacobian matrix `[J_g(x)]_{i,j} = (Dg(x)(e_j))_i` for a map
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def jacobianMatrix {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ g x (EuclideanSpace.single j 1)).ofLp i

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix g x =
      Matrix.of fun i j ↦ (fderiv ℝ g x (EuclideanSpace.single j 1)).ofLp i := rfl

@[simp, grind =]
theorem jacobianMatrix_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    jacobianMatrix g x i j = (fderiv ℝ g x (EuclideanSpace.single j 1)).ofLp i := rfl

/-- The continuous linear map `matCLM (jacobianMatrix g x)` equals `fderiv ℝ g x`. -/
@[simp]
theorem matCLM_jacobianMatrix {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    matCLM (jacobianMatrix g x) = fderiv ℝ g x := by
  ext v i
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [matCLM_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, jacobianMatrix_apply,
    map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Jacobian matrix of a linear post-composition `x ↦ matCLM C (Φ x)`. -/
theorem jacobianMatrix_matCLM_comp {n m k : ℕ} (C : Matrix (Fin k) (Fin m) ℝ)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    jacobianMatrix (fun y ↦ matCLM C (Φ y)) x = C * jacobianMatrix Φ x := by
  apply matCLM_injective
  have hcomp : HasFDerivAt (fun y ↦ matCLM C (Φ y)) ((matCLM C).comp (fderiv ℝ Φ x)) x :=
    (matCLM C).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [matCLM_jacobianMatrix, hcomp.fderiv, matCLM_mul, matCLM_jacobianMatrix]

/-- Jacobian matrix of a constant continuous linear map `matCLM C`. -/
@[simp]
theorem jacobianMatrix_matCLM {n m : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (fun y ↦ matCLM C y) x = C := by
  apply matCLM_injective
  rw [matCLM_jacobianMatrix, ContinuousLinearMap.fderiv]

/-- Gradient chain rule for scalar compositions `f ∘ g`. -/
theorem hasGradientAt_comp_fderiv {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} {gf : EuclideanSpace ℝ (Fin m)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Dg : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f gf (g x)) (hg : HasFDerivAt g Dg x) :
    HasGradientAt (fun y ↦ f (g y)) (Dg.adjoint gf) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf.hasFDerivAt.comp x hg).congr_fderiv ?_
  ext v
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Gradient of a symmetric quadratic form `x ↦ (1 / 2) * ⟪x, matCLM P x⟫`. -/
theorem hasGradientAt_half_quadratic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ⟪y, matCLM P y⟫_ℝ) (matCLM P x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinn : HasFDerivAt (fun y ↦ ⟪y, matCLM P y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (2 • matCLM P x)) x := by
    have h0 := (hasFDerivAt_id x).inner ℝ (matCLM P).hasFDerivAt
    refine h0.congr_fderiv ?_
    ext v
    change ⟪x, matCLM P v⟫_ℝ + ⟪v, matCLM P x⟫_ℝ = ⟪2 • matCLM P x, v⟫_ℝ
    have hadj : ⟪x, matCLM P v⟫_ℝ = ⟪v, matCLM P x⟫_ℝ := by
      conv_lhs => rw [← hP.eq, ← matCLM_adjoint]
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [hadj, two_smul, inner_add_left, real_inner_comm v (matCLM P x)]
  refine (hinn.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, two_smul,
    inner_add_left]
  ring

/-- Gradient of a shifted symmetric quadratic form `y ↦ (1 / 2) * ⟪b - y, matCLM P (b - y)⟫`. -/
theorem hasGradientAt_half_sub_quadratic {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ⟪b - y, matCLM P (b - y)⟫_ℝ)
      (-(matCLM P (b - x))) x := by
  have hsub : HasFDerivAt (fun y ↦ b - y) (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
      x :=
    ((hasFDerivAt_const b x).fun_sub (hasFDerivAt_id x)).congr_fderiv (by simp)
  have hc := hasGradientAt_comp_fderiv (hasGradientAt_half_quadratic hP (b - x)) hsub
  simpa only [map_neg, ContinuousLinearMap.adjoint_id, neg_apply,
    ContinuousLinearMap.id_apply] using hc

end JacobianAndGradient

section KoopmanPullbackMetric

/-- State-dependent Koopman coordinate noise metric `R₁(x) = J_Φ(x)ᵀ * R⁻¹ * J_Φ(x)` (line 702
of `NonlinearEstimation.tex`). -/
noncomputable def koopmanMetricR1 {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (jacobianMatrix Φ x)ᵀ * R⁻¹ * jacobianMatrix Φ x

theorem koopmanMetricR1_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    koopmanMetricR1 R Φ x = (jacobianMatrix Φ x)ᵀ * R⁻¹ * jacobianMatrix Φ x := rfl

/-- Symmetry of `koopmanMetricR1 R Φ x` whenever `R` is symmetric and invertible. -/
theorem isSymm_koopmanMetricR1 {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_symm : R.IsSymm) (hR_unit : IsUnit R)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (koopmanMetricR1 R Φ x).IsSymm := by
  have _ : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  rw [Matrix.IsSymm, koopmanMetricR1_def, Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hR_symm.eq,
    ← Matrix.mul_assoc]

/-- Strict positive-definiteness of `koopmanMetricR1 R Φ x` when `R.PosDef` and `J_Φ(x)` is
invertible. -/
theorem posDef_koopmanMetricR1 {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (jacobianMatrix Φ x)) :
    (koopmanMetricR1 R Φ x).PosDef := by
  refine posDef_iff_posSemidef_and_isUnit.mpr
    ⟨posSemidef_transpose_mul_self hR.inv.posSemidef (jacobianMatrix Φ x), ?_⟩
  have hJT : IsUnit (jacobianMatrix Φ x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  exact (hJT.mul hR.inv.isUnit).mul hJ

/-- Explicit inverse formula `R₁(x)⁻¹ = J_Φ(x)⁻¹ * R * (J_Φ(x)ᵀ)⁻¹`. -/
theorem koopmanMetricR1_inv {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hJ : IsUnit (jacobianMatrix Φ x)) :
    (koopmanMetricR1 R Φ x)⁻¹ =
      (jacobianMatrix Φ x)⁻¹ * R * ((jacobianMatrix Φ x)ᵀ)⁻¹ := by
  have hdR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hdJ : IsUnit (jacobianMatrix Φ x).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hdJT : IsUnit (jacobianMatrix Φ x)ᵀ.det := by simpa [Matrix.det_transpose] using hdJ
  apply Matrix.inv_eq_right_inv
  calc ((jacobianMatrix Φ x)ᵀ * R⁻¹ * jacobianMatrix Φ x) *
        ((jacobianMatrix Φ x)⁻¹ * R * ((jacobianMatrix Φ x)ᵀ)⁻¹)
      = (jacobianMatrix Φ x)ᵀ *
          (R⁻¹ * (jacobianMatrix Φ x * (jacobianMatrix Φ x)⁻¹) * R) *
          ((jacobianMatrix Φ x)ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (jacobianMatrix Φ x)ᵀ * (R⁻¹ * 1 * R) * ((jacobianMatrix Φ x)ᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdJ]
    _ = (jacobianMatrix Φ x)ᵀ * ((jacobianMatrix Φ x)ᵀ)⁻¹ := by
          simp only [Matrix.mul_one, Matrix.nonsing_inv_mul _ hdR]
    _ = 1 := Matrix.mul_nonsing_inv _ hdJT

/-- Quadratic-form pullback identity for `R₁(x)`:
`⟪u, matCLM (koopmanMetricR1 R Φ x) u⟫ = ⟪matCLM (J_Φ x) u, matCLM R⁻¹ (matCLM (J_Φ x) u)⟫`. -/
theorem inner_koopmanMetricR1 {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matCLM (koopmanMetricR1 R Φ x) u⟫_ℝ =
      ⟪matCLM (jacobianMatrix Φ x) u, matCLM R⁻¹ (matCLM (jacobianMatrix Φ x) u)⟫_ℝ := by
  simp only [koopmanMetricR1_def, matCLM_mul, ContinuousLinearMap.comp_apply,
    ← matCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Mortensen minimum-energy action functional (`eq:action`, lines 542–557):
`J_t[x, dx] = V₀(x(0)) + (1/2) ∫₀ᵗ (‖dx - f(x)‖²_{R⁻¹} + ‖y - h(x)‖²_{Q⁻¹}) dτ`. -/
noncomputable def mortensenAction {n m : ℕ}
    (V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x dx : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  V₀ (x 0) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
    (⟪dx τ - f (x τ), matCLM R⁻¹ (dx τ - f (x τ))⟫_ℝ +
      ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ)

/-- Definitional unfolding of `mortensenAction`. -/
theorem mortensenAction_def {n m : ℕ}
    (V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x dx : ℝ → EuclideanSpace ℝ (Fin n)) :
    mortensenAction V₀ f h R Q y t x dx =
      V₀ (x 0) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        (⟪dx τ - f (x τ), matCLM R⁻¹ (dx τ - f (x τ))⟫_ℝ +
          ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ) := rfl

/-- Evaluation lemma for `mortensenAction`. -/
@[simp, grind =]
theorem mortensenAction_apply {n m : ℕ}
    (V₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x dx : ℝ → EuclideanSpace ℝ (Fin n)) :
    mortensenAction V₀ f h R Q y t x dx =
      V₀ (x 0) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        (⟪dx τ - f (x τ), matCLM R⁻¹ (dx τ - f (x τ))⟫_ℝ +
          ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ) := rfl

/-- Gaussian initial penalty `V₀(x) = (1 / 2) * ⟪x - μ, matCLM S₀⁻¹ (x - μ)⟫`. -/
noncomputable def mortensenInitialCost {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - μ, matCLM S₀⁻¹ (x - μ)⟫_ℝ

/-- Definitional unfolding of `mortensenInitialCost`. -/
theorem mortensenInitialCost_def {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mortensenInitialCost μ S₀ x = (1 / 2 : ℝ) * ⟪x - μ, matCLM S₀⁻¹ (x - μ)⟫_ℝ := rfl

/-- Evaluation lemma for `mortensenInitialCost`. -/
@[simp, grind =]
theorem mortensenInitialCost_apply {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mortensenInitialCost μ S₀ x = (1 / 2 : ℝ) * ⟪x - μ, matCLM S₀⁻¹ (x - μ)⟫_ℝ := rfl

/-- Corrected Koopman-coordinate Mortensen action (Eq. (31), line 697
with primal weight `R₁(x)` matching the dual `R₁⁻¹(x)` in Eqs. (33)–(34) under `x' = f(x) + u`):
`𝓙_t[u] = (1/2) ⟪Φ(x(0)) - Φ(μ), S₀⁻¹(Φ(x(0)) - Φ(μ))⟫ +`
`(1/2) ∫₀ᵗ (⟪u, R₁(x) u⟫ + ‖y - h(x)‖²_{Q⁻¹})`. -/
noncomputable def koopmanAction {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  mortensenInitialCost (Φ μ) S₀ (Φ (x 0)) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
    (⟪u τ, matCLM (koopmanMetricR1 R Φ (x τ)) (u τ)⟫_ℝ +
      ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ)

/-- Definitional unfolding of `koopmanAction`. -/
theorem koopmanAction_def {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) :
    koopmanAction Φ μ S₀ h R Q y t x u =
      mortensenInitialCost (Φ μ) S₀ (Φ (x 0)) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        (⟪u τ, matCLM (koopmanMetricR1 R Φ (x τ)) (u τ)⟫_ℝ +
          ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ) := rfl

/-- Evaluation lemma for `koopmanAction`. -/
@[simp, grind =]
theorem koopmanAction_apply {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) :
    koopmanAction Φ μ S₀ h R Q y t x u =
      mortensenInitialCost (Φ μ) S₀ (Φ (x 0)) + (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t,
        (⟪u τ, matCLM (koopmanMetricR1 R Φ (x τ)) (u τ)⟫_ℝ +
          ⟪y τ - h (x τ), matCLM Q⁻¹ (y τ - h (x τ))⟫_ℝ) := rfl

/-- Pullback quadratic identity between `koopmanAction` and `mortensenAction` under the
Jacobian-pushed disturbance `ũ(τ) = J_Φ(x(τ)) u(τ)` (corresponding to constant noise covariance
`R` in `Φ`-coordinates `z' = Λ z + ũ`, whereas under `x' = f(x) + u` the primal weight `R₁(x)`
corresponds to state-dependent state-space covariance `R₁(x)⁻¹` in Eqs. (33)–(34)). -/
theorem koopmanAction_eq_mortensenAction {n m : ℕ}
    (Φ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (μ : EuclideanSpace ℝ (Fin n)) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (R : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (t : ℝ)
    (x u : ℝ → EuclideanSpace ℝ (Fin n)) :
    koopmanAction Φ μ S₀ h R Q y t x u =
      mortensenAction (fun z ↦ mortensenInitialCost (Φ μ) S₀ (Φ z)) f h R Q y t x
        (fun τ ↦ f (x τ) + matCLM (jacobianMatrix Φ (x τ)) (u τ)) := by
  simp only [koopmanAction_apply, mortensenAction_apply]
  congr 2
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [add_sub_cancel_left, inner_koopmanMetricR1]

/-- **Erratum 1 disproof (Eq. (31), line 697)**: Eq. (31) prints
`uᵀ R₁(x)⁻¹ u` with `R₁(x) = J_Φ(x)ᵀ R⁻¹ J_Φ(x)`, whereas the Legendre dual of the Koopman HJ
Hamiltonian term `(1/2) pᵀ R₁(x)⁻¹ p` in Eqs. (33)–(34) under `x' = f(x) + u` has primal weight
`uᵀ R₁(x) u`. For `n = 1`, `Φ(x) = 2 • x`, `R = 1`, and `u = 1`, `uᵀ R₁(0)⁻¹ u = 1 / 4` whereas
`uᵀ R₁(0) u = 4`. -/
theorem erratum_eq31_inv_ne_R1 :
    let Φ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (2 : ℝ) • x
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    ⟪u, matCLM (koopmanMetricR1 R Φ x₀)⁻¹ u⟫_ℝ = (1 / 4 : ℝ) ∧
      ⟪u, matCLM (koopmanMetricR1 R Φ x₀) u⟫_ℝ = 4 ∧
      ⟪u, matCLM (koopmanMetricR1 R Φ x₀)⁻¹ u⟫_ℝ ≠ ⟪u, matCLM (koopmanMetricR1 R Φ x₀) u⟫_ℝ := by
  intro Φ R u x₀
  have hJ : jacobianMatrix Φ x₀ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hfd : fderiv ℝ Φ x₀ = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).fderiv
    apply matCLM_injective
    rw [matCLM_jacobianMatrix, hfd, matCLM_smul, matCLM_one]
  have hR1 : koopmanMetricR1 R Φ x₀ = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [koopmanMetricR1_def, hJ]
    ext i j
    fin_cases i; fin_cases j
    simp [R, Matrix.mul_apply]
    norm_num
  have hR1_inv : (koopmanMetricR1 R Φ x₀)⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hR1]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hnorm_u : ⟪u, u⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [u, dotProduct]
  have h1 : ⟪u, matCLM (koopmanMetricR1 R Φ x₀)⁻¹ u⟫_ℝ = 1 / 4 := by
    rw [hR1_inv, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, hnorm_u, mul_one]
  have h2 : ⟪u, matCLM (koopmanMetricR1 R Φ x₀) u⟫_ℝ = 4 := by
    rw [hR1, matCLM_smul, matCLM_one, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_right, hnorm_u, mul_one]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end KoopmanPullbackMetric

end Papers.arxiv_2606_30487
