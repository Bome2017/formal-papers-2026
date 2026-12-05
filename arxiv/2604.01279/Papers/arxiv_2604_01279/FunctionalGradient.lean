module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler, "Sven: Singular Value
Descent as a Computationally Efficient Natural Gradient Method", arXiv:2604.01279 (v2),
https://arxiv.org/abs/2604.01279. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Natural Gradients, Functional Gradient Descent, and Pullback Metrics

Formalization of the functional-analytic and differential-geometric foundations of natural gradient
descent and Sven from Appendix A (`\label{app:NatGrad}`) and Appendix B (`\label{app:mgd}`,
`\label{app:metric_grad}`) of `iclr2027_conference.tex`
(`arXiv:2604.01279v2`).

## Main declarations

- **Weighted `L²` inner product and pullback metric**: `weightedInner`, `weightedDistSq`,
  `weightedMeasure`, `weightedInner_weightedMeasure`, `paramPartial`,
  `pullbackMetric`, `pullbackMetric_isSymm`, `pullbackMetric_posSemidef`,
  `pullbackMetric_eq_one_of_orthonormal`, `l2Loss`, `l2Loss_fderiv_eq_weightedInner`,
  `l2Loss_count_fderiv_eq`.
- **Finite orthonormal mode projection**: `modeCoeff`, `modeApprox`,
  `norm_sub_modeApprox_sq`, `existsUnique_min_norm_sub_modeApprox`, `modeJacobian`,
  `transpose_modeJacobian_mul_self`, `hilbertPullbackMetric_eq_transpose_mul`.
- **Coordinate-change metric and pseudoinverse optimality**: `inducedInvMetric`,
  `inducedInvMetric_isSymm`, `inducedInvMetric_posSemidef`,
  `mulVec_preconditioned_step`, `pinv_mul_self_of_injective`,
  `pinv_eq_inv_transpose_mul_of_injective`, `isUnit_transpose_mul_self_of_injective`,
  `posDef_transpose_mul_self_of_injective`, `pinv_mul_pinv_transpose_of_injective`,
  `inv_metric_eq_of_inducedInvMetric_eq_one`,
  `metric_eq_transpose_mul_of_inducedInvMetric_eq_one`,
  `inducedInvMetric_inv_eq_mul_pinv`, `frobenius_norm_sq_inducedInvMetric_sub_one`,
  `frobenius_norm_inducedInvMetric_inv_sub_one_le`,
  `existsUnique_min_frobenius_norm_inducedInvMetric_sub_one`.
- **Exponential natural gradient flows**: `natGradFlow_sol`, `natGradFlow_loss_decay`,
  `hilbertFlow_sol`, `hilbertFlow_loss_decay`, `hasDerivAt_natGradFlow`,
  `hasDerivAt_hilbertFlow`, `hilbertModeFlow_of_inducedInvMetric_eq_one`.
- **Importance-weighted empirical metric, generalized loss, and concrete witnesses**:
  `empiricalJac`, `empiricalRes`, `importanceMat`,
  `transpose_mul_importanceMat_mulVec_apply`, `transpose_mul_importanceMat_mul_apply`,
  `importanceMat_eq_one_of_eq`, `transpose_mul_importanceMat_mul_self_of_eq`,
  `transpose_mul_importanceMat_mulVec_of_eq`, `isLeastSquaresSol_neg_pinv`,
  `genLoss`, `genJacobian`, `genRes`, `genLoss_fderiv_eq`,
  `exists_pullbackMetric_eq_one_Icc`, `exists_pullbackMetric_posDef_ne_one_Icc`,
  `exists_hilbertProjection_and_inducedMetric_euclidean_fin_two`.

## Source correspondence

- `\label{app:NatGrad}`: `weightedDistSq`, `paramPartial`, `pullbackMetric`,
  `pullbackMetric_eq_one_of_orthonormal`, `natGradFlow_sol`,
  `natGradFlow_loss_decay`.
- `\label{app:mgd}` / `\label{app:metric_grad}`:
  - `\label{gd0}`–`\label{gdg}`, `\label{ftexp}`–`\label{fexp}`: `weightedInner`,
    `weightedMeasure`, `modeCoeff`, `modeApprox`, `norm_sub_modeApprox_sq`,
    `existsUnique_min_norm_sub_modeApprox`.
  - `\label{gdtheta}`–`\label{g}`: `modeJacobian`,
    `hilbertPullbackMetric_eq_transpose_mul`, `inducedInvMetric`,
    `mulVec_preconditioned_step`, `inv_metric_eq_of_inducedInvMetric_eq_one`,
    `frobenius_norm_sq_inducedInvMetric_sub_one`, `hilbertFlow_sol`,
    `hilbertFlow_loss_decay`.
  - `\label{MD}`–`\label{gdnum2}`: `empiricalJac`, `empiricalRes`, `importanceMat`,
    `transpose_mul_importanceMat_mulVec_apply`, `transpose_mul_importanceMat_mul_apply`,
    `importanceMat_eq_one_of_eq`, `isLeastSquaresSol_neg_pinv`.
  - `\label{gdgen}`–`\label{MDgen}`: `genLoss`, `genJacobian`, `genRes`,
    `genLoss_fderiv_eq`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2604_01279

/-! ### Weighted `L²` Inner Product and Pullback Natural Gradient Metric -/

section WeightedL2

variable {α : Type*} [MeasurableSpace α]

/-- The `L²(μ)` inner product `∫ x, f x * h x ∂μ` of two real-valued functions. -/
noncomputable def weightedInner (μ : Measure α) (f h : α → ℝ) : ℝ := ∫ x, f x * h x ∂μ
/-- Definitional expansion of `weightedInner`. -/
theorem weightedInner_def (μ : Measure α) (f h : α → ℝ) :
    weightedInner μ f h = ∫ x, f x * h x ∂μ := rfl

/-- The squared `L²(μ)` distance `∫ x, (f x - h x) ^ 2 ∂μ` between two real-valued functions. -/
noncomputable def weightedDistSq (μ : Measure α) (f h : α → ℝ) : ℝ := ∫ x, (f x - h x) ^ 2 ∂μ
/-- Definitional expansion of `weightedDistSq`. -/
theorem weightedDistSq_def (μ : Measure α) (f h : α → ℝ) :
    weightedDistSq μ f h = ∫ x, (f x - h x) ^ 2 ∂μ := rfl

/-- The weighted measure `w(x) dμ(x)` constructed via `MeasureTheory.Measure.withDensity`. -/
noncomputable def weightedMeasure (μ : Measure α) (w : α → ℝ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
/-- Definitional expansion of `weightedMeasure`. -/
theorem weightedMeasure_def (μ : Measure α) (w : α → ℝ) :
    weightedMeasure μ w = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := rfl

/-- Symmetry of the `L²(μ)` inner product: `weightedInner μ f h = weightedInner μ h f`. -/
theorem weightedInner_comm (μ : Measure α) (f h : α → ℝ) :
    weightedInner μ f h = weightedInner μ h f :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Nonnegativity of the `L²(μ)` self-inner product: `0 ≤ weightedInner μ f f`. -/
theorem weightedInner_self_nonneg (μ : Measure α) (f : α → ℝ) :
    0 ≤ weightedInner μ f f := integral_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Nonnegativity of the squared `L²(μ)` distance: `0 ≤ weightedDistSq μ f h`. -/
theorem weightedDistSq_nonneg (μ : Measure α) (f h : α → ℝ) :
    0 ≤ weightedDistSq μ f h := integral_nonneg fun x ↦ sq_nonneg (f x - h x)

/-- Symmetry of the squared `L²(μ)` distance: `weightedDistSq μ f h = weightedDistSq μ h f`. -/
theorem weightedDistSq_comm (μ : Measure α) (f h : α → ℝ) :
    weightedDistSq μ f h = weightedDistSq μ h f :=
  integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

/-- The squared `L²(μ)` distance from a function to itself is zero. -/
@[simp] theorem weightedDistSq_self (μ : Measure α) (f : α → ℝ) :
    weightedDistSq μ f f = 0 := by simp [weightedDistSq_def]

/-- Expresses `weightedDistSq μ f h` as the self-inner product `weightedInner μ (f - h) (f - h)`. -/
theorem weightedDistSq_eq_weightedInner (μ : Measure α) (f h : α → ℝ) :
    weightedDistSq μ f h = weightedInner μ (f - h) (f - h) := by
  simp only [weightedDistSq_def, weightedInner_def, Pi.sub_apply, sq]

/-- Left scalar homogeneity of `weightedInner`. -/
theorem weightedInner_smul_left (μ : Measure α) (c : ℝ) (f h : α → ℝ) :
    weightedInner μ (c • f) h = c * weightedInner μ f h := by
  simp only [weightedInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul c _

/-- Right scalar homogeneity of `weightedInner`. -/
theorem weightedInner_smul_right (μ : Measure α) (c : ℝ) (f h : α → ℝ) :
    weightedInner μ f (c • h) = c * weightedInner μ f h := by
  rw [weightedInner_comm, weightedInner_smul_left, weightedInner_comm]

/-- Left additivity of `weightedInner` under integrability. -/
theorem weightedInner_add_left {μ : Measure α} {f₁ f₂ h : α → ℝ}
    (hf₁ : Integrable (fun x ↦ f₁ x * h x) μ) (hf₂ : Integrable (fun x ↦ f₂ x * h x) μ) :
    weightedInner μ (f₁ + f₂) h = weightedInner μ f₁ h + weightedInner μ f₂ h := by
  simp only [weightedInner_def, Pi.add_apply, add_mul]; exact integral_add hf₁ hf₂

/-- Right additivity of `weightedInner` under integrability. -/
theorem weightedInner_add_right {μ : Measure α} {f h₁ h₂ : α → ℝ}
    (hh₁ : Integrable (fun x ↦ f x * h₁ x) μ) (hh₂ : Integrable (fun x ↦ f x * h₂ x) μ) :
    weightedInner μ f (h₁ + h₂) = weightedInner μ f h₁ + weightedInner μ f h₂ := by
  rw [weightedInner_comm, weightedInner_add_left (by simpa only [mul_comm] using hh₁)
    (by simpa only [mul_comm] using hh₂), weightedInner_comm μ f h₁, weightedInner_comm μ f h₂]

/-- Left subtraction compatibility of `weightedInner` under integrability. -/
theorem weightedInner_sub_left {μ : Measure α} {f₁ f₂ h : α → ℝ}
    (hf₁ : Integrable (fun x ↦ f₁ x * h x) μ) (hf₂ : Integrable (fun x ↦ f₂ x * h x) μ) :
    weightedInner μ (f₁ - f₂) h = weightedInner μ f₁ h - weightedInner μ f₂ h := by
  simp only [weightedInner_def, Pi.sub_apply, sub_mul]; exact integral_sub hf₁ hf₂

/-- Right subtraction compatibility of `weightedInner` under integrability. -/
theorem weightedInner_sub_right {μ : Measure α} {f h₁ h₂ : α → ℝ}
    (hh₁ : Integrable (fun x ↦ f x * h₁ x) μ) (hh₂ : Integrable (fun x ↦ f x * h₂ x) μ) :
    weightedInner μ f (h₁ - h₂) = weightedInner μ f h₁ - weightedInner μ f h₂ := by
  rw [weightedInner_comm, weightedInner_sub_left (by simpa only [mul_comm] using hh₁)
    (by simpa only [mul_comm] using hh₂), weightedInner_comm μ f h₁, weightedInner_comm μ f h₂]

/-- For a nonnegative measurable weight `w`, the inner product with respect to `weightedMeasure μ w`
equals `∫ x, w x * f x * h x ∂μ`. -/
theorem weightedInner_weightedMeasure {μ : Measure α} {w : α → ℝ} (hw : Measurable w)
    (hnn : ∀ x, 0 ≤ w x) (f h : α → ℝ) :
    weightedInner (weightedMeasure μ w) f h = ∫ x, w x * f x * h x ∂μ := by
  rw [weightedInner_def, weightedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [ENNReal.toReal_ofReal (hnn x), smul_eq_mul, mul_assoc])

end WeightedL2

section PullbackMetric

/-- The `i`-th partial derivative `∂f_θ(x)/∂θ^i` of a parametrized model `f : (Fin N → ℝ) → α → ℝ`
evaluated at parameter vector `θ` and input `x`. -/
noncomputable def paramPartial {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) (x : α) : ℝ := fderiv ℝ (fun θ' ↦ f θ' x) θ (Pi.single i 1)
/-- Definitional expansion of `paramPartial`. -/
theorem paramPartial_def {α : Type*} {N : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) (x : α) :
    paramPartial f θ i x = fderiv ℝ (fun θ' ↦ f θ' x) θ (Pi.single i 1) := rfl

/-- The pullback natural gradient metric matrix `g_{ij}(θ) = ∫ (∂f_θ/∂θ^i)(x) (∂f_θ/∂θ^j)(x) dμ(x)`
induced on `Fin N → ℝ` from the `L²(μ)` metric on functions. -/
noncomputable def pullbackMetric {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    (f : (Fin N → ℝ) → α → ℝ) (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∫ x, paramPartial f θ i x * paramPartial f θ j x ∂μ
/-- Definitional expansion of `pullbackMetric`. -/
theorem pullbackMetric_def {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    (f : (Fin N → ℝ) → α → ℝ) (θ : Fin N → ℝ) : pullbackMetric μ f θ =
      Matrix.of fun i j ↦ ∫ x, paramPartial f θ i x * paramPartial f θ j x ∂μ := rfl

/-- The pullback natural gradient metric `pullbackMetric μ f θ` is symmetric. -/
theorem pullbackMetric_isSymm {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    (f : (Fin N → ℝ) → α → ℝ) (θ : Fin N → ℝ) : (pullbackMetric μ f θ).IsSymm := by
  ext i j; simp [pullbackMetric_def, mul_comm]

/-- Quadratic form identity for the pullback natural gradient metric:
`star v ⬝ᵥ ((pullbackMetric μ f θ) *ᵥ v) = ∫ x, (∑ i, v i * paramPartial f θ i x) ^ 2 ∂μ`. -/
theorem dotProduct_mulVec_pullbackMetric {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : Measure α} {f : (Fin N → ℝ) → α → ℝ} {θ : Fin N → ℝ}
    (hint : ∀ i j, Integrable (fun x ↦ paramPartial f θ i x * paramPartial f θ j x) μ)
    (v : Fin N → ℝ) : star v ⬝ᵥ ((pullbackMetric μ f θ) *ᵥ v) =
      ∫ x, (∑ i : Fin N, v i * paramPartial f θ i x) ^ 2 ∂μ := by
  have hij (i j : Fin N) := ((hint i j).const_mul (v i)).mul_const (v j)
  simp only [star_trivial, dotProduct, Matrix.mulVec, pullbackMetric_def, Matrix.of_apply]
  have hterm (i j : Fin N) :
      v i * ((∫ x, paramPartial f θ i x * paramPartial f θ j x ∂μ) * v j) =
        ∫ x, v i * (paramPartial f θ i x * paramPartial f θ j x) * v j ∂μ := by
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  simp_rw [Finset.mul_sum, hterm, ← integral_finsetSum Finset.univ fun j _ ↦ hij _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hij i j]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Under pairwise integrability of partial derivative products, `pullbackMetric μ f θ` is
positive semidefinite. -/
theorem pullbackMetric_posSemidef {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : Measure α} {f : (Fin N → ℝ) → α → ℝ} {θ : Fin N → ℝ}
    (hint : ∀ i j, Integrable (fun x ↦ paramPartial f θ i x * paramPartial f θ j x) μ) :
    (pullbackMetric μ f θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pullbackMetric_isSymm μ f θ) fun v ↦ ?_
  rw [dotProduct_mulVec_pullbackMetric hint v]; exact integral_nonneg fun x ↦ sq_nonneg _

/-- When the partial derivative functions `paramPartial f θ i` are orthonormal in `L²(μ)`, the
pullback natural gradient metric reduces to the identity matrix `1`. -/
theorem pullbackMetric_eq_one_of_orthonormal {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : Measure α} {f : (Fin N → ℝ) → α → ℝ} {θ : Fin N → ℝ}
    (horth : ∀ i j, ∫ x, paramPartial f θ i x * paramPartial f θ j x ∂μ =
      if i = j then 1 else 0) : pullbackMetric μ f θ = 1 := by
  ext i j; simp only [pullbackMetric_def, Matrix.of_apply, Matrix.one_apply, horth i j]

/-- The half-squared `L²(μ)` regression loss `L(θ) = (1 / 2) ∫ (f_θ(x) - f*(x))^2 dμ(x)`. -/
noncomputable def l2Loss {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    (f : (Fin N → ℝ) → α → ℝ) (fStar : α → ℝ) (θ : Fin N → ℝ) : ℝ :=
  1 / 2 * weightedDistSq μ (f θ) fStar
/-- Definitional expansion of `l2Loss`. -/
theorem l2Loss_def {α : Type*} [MeasurableSpace α] {N : ℕ} (μ : Measure α)
    (f : (Fin N → ℝ) → α → ℝ) (fStar : α → ℝ) (θ : Fin N → ℝ) :
    l2Loss μ f fStar θ = 1 / 2 * weightedDistSq μ (f θ) fStar := rfl

private lemma hasFDerivAt_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {θ : E} (hg : HasFDerivAt g g' θ) :
    HasFDerivAt (fun θ' ↦ (g θ') ^ 2) ((2 * g θ) • g') θ := by
  convert hg.fun_mul hg using 1
  · ext; ring
  · ext; simp [smul_eq_mul]; ring

/-- Gradient-pullback identity under dominated integral interchange: for
`L(θ) = (1 / 2) ∫ (f_θ(x) - f*(x))^2 dμ(x)`, the `i`-th partial derivative of `L` at `θ` equals
`∫ x, paramPartial f θ i x * (f θ x - fStar x) ∂μ`. -/
theorem l2Loss_fderiv_eq_weightedInner {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : Measure α} {f : (Fin N → ℝ) → α → ℝ} {fStar : α → ℝ} {θ : Fin N → ℝ}
    {s : Set (Fin N → ℝ)} (hs : s ∈ 𝓝 θ) {bound : α → ℝ}
    (hmeas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (fun x ↦ (f θ' x - fStar x) ^ 2) μ)
    (hint : Integrable (fun x ↦ (f θ x - fStar x) ^ 2) μ)
    (hfderiv_meas :
      AEStronglyMeasurable (fun x ↦ (f θ x - fStar x) • fderiv ℝ (fun θ' ↦ f θ' x) θ) μ)
    (hbound :
      ∀ᵐ x ∂μ, ∀ θ' ∈ s, ‖(f θ' x - fStar x) • fderiv ℝ (fun θ'' ↦ f θ'' x) θ'‖ ≤ bound x)
    (hbound_int : Integrable bound μ)
    (hdiff : ∀ᵐ x ∂μ, ∀ θ' ∈ s, DifferentiableAt ℝ (fun θ'' ↦ f θ'' x) θ') (i : Fin N) :
    fderiv ℝ (l2Loss μ f fStar) θ (Pi.single i 1) =
      ∫ x, paramPartial f θ i x * (f θ x - fStar x) ∂μ := by
  let F' : (Fin N → ℝ) → α → (Fin N → ℝ) →L[ℝ] ℝ :=
    fun θ' x ↦ (f θ' x - fStar x) • fderiv ℝ (fun θ'' ↦ f θ'' x) θ'
  have hfderiv : HasFDerivAt (l2Loss μ f fStar) (∫ x, F' θ x ∂μ) θ := by
    rw [show l2Loss μ f fStar = fun θ' ↦ ∫ x, 1 / 2 * (f θ' x - fStar x) ^ 2 ∂μ by
      ext θ'; simp only [l2Loss_def, weightedDistSq_def, ← integral_const_mul]]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs
      (hmeas.mono fun θ' hθ' ↦ hθ'.const_mul (1 / 2)) (hint.const_mul (1 / 2))
      hfderiv_meas hbound hbound_int (hdiff.mono fun x hx θ' hθ' ↦ ?_)
    convert (hasFDerivAt_sq ((hx θ' hθ').hasFDerivAt.sub_const (fStar x))).const_mul
      (1 / 2 : ℝ) using 1
    ext v; simp only [F', smul_apply, smul_eq_mul]; ring
  rw [hfderiv.fderiv, ContinuousLinearMap.integral_apply
    (hbound_int.mono' hfderiv_meas (hbound.mono fun x hx ↦ hx θ (mem_of_mem_nhds hs)))]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp only [smul_apply, smul_eq_mul, paramPartial_def, mul_comm])

/-- Gradient-pullback identity on a finite space equipped with counting measure `Measure.count`:
under pointwise differentiability, the `i`-th partial derivative of `l2Loss Measure.count f fStar`
equals `∫ x, paramPartial f θ i x * (f θ x - fStar x) ∂Measure.count`. -/
theorem l2Loss_count_fderiv_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} {f : (Fin N → ℝ) → α → ℝ} {fStar : α → ℝ}
    {θ : Fin N → ℝ} (hdiff : ∀ x : α, DifferentiableAt ℝ (fun θ' ↦ f θ' x) θ) (i : Fin N) :
    fderiv ℝ (l2Loss Measure.count f fStar) θ (Pi.single i 1) =
      ∫ x, paramPartial f θ i x * (f θ x - fStar x) ∂Measure.count := by
  let _ := Fintype.ofFinite α
  have hfderiv : HasFDerivAt (l2Loss Measure.count f fStar)
      ((1 / 2 : ℝ) • ∑ x : α, (2 * (f θ x - fStar x)) • fderiv ℝ (fun θ' ↦ f θ' x) θ) θ := by
    rw [show l2Loss Measure.count f fStar = fun θ' ↦ 1 / 2 * ∑ x : α, (f θ' x - fStar x) ^ 2 by
      ext θ'; simp only [l2Loss_def, weightedDistSq_def, integral_count]]
    exact (HasFDerivAt.fun_sum fun x _ ↦
      hasFDerivAt_sq ((hdiff x).hasFDerivAt.sub_const (fStar x))).const_mul (1 / 2 : ℝ)
  rw [hfderiv.fderiv, integral_count]
  simp only [smul_apply, sum_apply, smul_eq_mul, paramPartial_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

end PullbackMetric

/-! ### Finite Orthonormal Mode Projection and Unique Global `L²` Optimality -/

section HilbertModes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal expansion coefficient `⟨h_I, u⟩` of `u : H` with respect to mode `h I`. -/
noncomputable def modeCoeff {M : ℕ} (h : Fin M → H) (u : H) (I : Fin M) : ℝ := ⟪h I, u⟫_ℝ
/-- Definitional expansion of `modeCoeff`. -/
theorem modeCoeff_def {M : ℕ} (h : Fin M → H) (u : H) (I : Fin M) :
    modeCoeff h u I = ⟪h I, u⟫_ℝ := rfl

/-- Finite mode expansion `∑ I, c I • h I` in `H` with coefficient vector `c : Fin M → ℝ`. -/
def modeApprox {M : ℕ} (h : Fin M → H) (c : Fin M → ℝ) : H := ∑ I : Fin M, c I • h I
/-- Definitional expansion of `modeApprox`. -/
theorem modeApprox_def {M : ℕ} (h : Fin M → H) (c : Fin M → ℝ) :
    modeApprox h c = ∑ I : Fin M, c I • h I := rfl

/-- Inner product of any vector `v : H` with a finite mode expansion `modeApprox h c`. -/
theorem inner_modeApprox_right {M : ℕ} (h : Fin M → H) (v : H) (c : Fin M → ℝ) :
    ⟪v, modeApprox h c⟫_ℝ = ∑ I : Fin M, c I * ⟪v, h I⟫_ℝ := by
  simp only [modeApprox_def, inner_sum, inner_smul_right]

/-- Parseval identity for finite orthonormal expansions: `‖modeApprox h c‖ ^ 2 = ∑ I, c I ^ 2`. -/
theorem norm_modeApprox_sq {M : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h) (c : Fin M → ℝ) :
    ‖modeApprox h c‖ ^ 2 = ∑ I : Fin M, c I ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, modeApprox_def, hh.inner_sum c c Finset.univ]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [conj_trivial, sq]

/-- Orthogonality of the projection residual `u - modeApprox h (modeCoeff h u)` to every finite
mode expansion `modeApprox h c`. -/
theorem inner_sub_modeApprox_eq_zero {M : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h)
    (u : H) (c : Fin M → ℝ) : ⟪u - modeApprox h (modeCoeff h u), modeApprox h c⟫_ℝ = 0 := by
  rw [inner_modeApprox_right]; refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [inner_sub_left, modeApprox_def]
  have h1 : ⟪u, h I⟫_ℝ = modeCoeff h u I := real_inner_comm (h I) u
  have h2 : ⟪∑ x : Fin M, modeCoeff h u x • h x, h I⟫_ℝ = modeCoeff h u I := by
    simpa only [conj_trivial] using hh.inner_left_fintype (modeCoeff h u) I
  rw [h1, h2, sub_self, mul_zero]

/-- Exact Hilbert Pythagorean identity for finite orthonormal mode approximation:
`‖u - modeApprox h c‖ ^ 2 =`
`‖u - modeApprox h (modeCoeff h u)‖ ^ 2 + ∑ I, (modeCoeff h u I - c I) ^ 2`. -/
theorem norm_sub_modeApprox_sq {M : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h)
    (u : H) (c : Fin M → ℝ) :
    ‖u - modeApprox h c‖ ^ 2 =
      ‖u - modeApprox h (modeCoeff h u)‖ ^ 2 + ∑ I : Fin M, (modeCoeff h u I - c I) ^ 2 := by
  have hsplit : u - modeApprox h c =
      (u - modeApprox h (modeCoeff h u)) + modeApprox h (modeCoeff h u - c) := by
    simp only [modeApprox_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; abel
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
    (inner_sub_modeApprox_eq_zero hh u (modeCoeff h u - c)), ← sq, ← sq, norm_modeApprox_sq hh]
  rfl

/-- Unique global optimality of the orthonormal expansion: `c = modeCoeff h u` is the unique
minimizer of `‖u - modeApprox h c‖` over all `c : Fin M → ℝ`. -/
theorem existsUnique_min_norm_sub_modeApprox {M : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h)
    (u : H) :
    ∃! c : Fin M → ℝ, ∀ c' : Fin M → ℝ, ‖u - modeApprox h c‖ ≤ ‖u - modeApprox h c'‖ := by
  refine ⟨modeCoeff h u, fun c' ↦ ?_, fun c hc ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_modeApprox_sq hh u c']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (hc (modeCoeff h u)) 2
    rw [norm_sub_modeApprox_sq hh u c] at hle
    have hsum : ∑ I : Fin M, (modeCoeff h u I - c I) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum; ext I
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum I (Finset.mem_univ I)))).symm

/-- The mode Jacobian matrix `J_{I i} = ⟨h_I, df_i⟩` representing parameter sensitivities in a
finite orthonormal mode basis `h : Fin M → H`. -/
noncomputable def modeJacobian {M N : ℕ} (h : Fin M → H) (df : Fin N → H) :
    Matrix (Fin M) (Fin N) ℝ := Matrix.of fun I i ↦ ⟪h I, df i⟫_ℝ
/-- Definitional expansion of `modeJacobian`. -/
theorem modeJacobian_def {M N : ℕ} (h : Fin M → H) (df : Fin N → H) :
    modeJacobian h df = Matrix.of fun I i ↦ ⟪h I, df i⟫_ℝ := rfl

/-- Entrywise expansion of `(Jᵀ * J) i j` for `J = modeJacobian h df`:
`(Jᵀ * J) i j = ∑ I, ⟨h_I, df_i⟩ * ⟨h_I, df_j⟩`. -/
theorem transpose_modeJacobian_mul_self {M N : ℕ} (h : Fin M → H) (df : Fin N → H) (i j : Fin N) :
    ((modeJacobian h df)ᵀ * modeJacobian h df) i j =
      ∑ I : Fin M, ⟪h I, df i⟫_ℝ * ⟪h I, df j⟫_ℝ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, modeJacobian_def, Matrix.of_apply]

/-- Every vector `v` in `Submodule.span ℝ (Set.range h)` is exactly reconstructed by its finite
orthonormal expansion `modeApprox h (modeCoeff h v)`. -/
theorem modeApprox_modeCoeff_eq_self {M : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h)
    {v : H} (hv : v ∈ Submodule.span ℝ (Set.range h)) : modeApprox h (modeCoeff h v) = v := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨K, rfl⟩ := hy; simp [modeApprox_def, modeCoeff_def, orthonormal_iff_ite.mp hh]
  | zero => simp [modeApprox_def, modeCoeff_def]
  | add x y _ _ hx hy =>
    simp only [modeApprox_def, modeCoeff_def, inner_add_right, add_smul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy
  | smul a x _ hx =>
    simp only [modeApprox_def, modeCoeff_def, inner_smul_right, mul_smul, ← Finset.smul_sum]
    exact congrArg (a • ·) hx

/-- Finite-mode pullback metric identity: when each sensitivity `df i` lies in
`Submodule.span ℝ (Set.range h)`, the Gram matrix `Jᵀ * J` of `J = modeJacobian h df` satisfies
`(Jᵀ * J) i j = ⟨df_i, df_j⟩`. -/
theorem hilbertPullbackMetric_eq_transpose_mul {M N : ℕ} {h : Fin M → H} (hh : Orthonormal ℝ h)
    {df : Fin N → H} (hdf : ∀ i : Fin N, df i ∈ Submodule.span ℝ (Set.range h)) (i j : Fin N) :
    ((modeJacobian h df)ᵀ * modeJacobian h df) i j = ⟪df i, df j⟫_ℝ := by
  rw [transpose_modeJacobian_mul_self]
  conv_rhs =>
    rw [← modeApprox_modeCoeff_eq_self hh (hdf i), ← modeApprox_modeCoeff_eq_self hh (hdf j)]
  simp only [modeApprox_def, modeCoeff_def, hh.inner_sum, conj_trivial]

end HilbertModes

/-! ### Coordinate-Change Metric `G⁻¹ = J g⁻¹ Jᵀ` and Pseudoinverse Pullback -/

section CoordinateMetric

/-- The induced inverse metric `G⁻¹ = J * g⁻¹ * Jᵀ` pushed forward from parameter space `Fin N → ℝ`
to mode space `Fin M → ℝ` by the Jacobian `J : Matrix (Fin M) (Fin N) ℝ`. -/
def inducedInvMetric {M N : ℕ} (J : Matrix (Fin M) (Fin N) ℝ)
    (gInv : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin M) (Fin M) ℝ := J * gInv * Jᵀ
/-- Definitional expansion of `inducedInvMetric`. -/
theorem inducedInvMetric_def {M N : ℕ} (J : Matrix (Fin M) (Fin N) ℝ)
    (gInv : Matrix (Fin N) (Fin N) ℝ) : inducedInvMetric J gInv = J * gInv * Jᵀ := rfl

/-- If `gInv` is symmetric, then `inducedInvMetric J gInv` is symmetric. -/
theorem inducedInvMetric_isSymm {M N : ℕ} (J : Matrix (Fin M) (Fin N) ℝ)
    {gInv : Matrix (Fin N) (Fin N) ℝ} (hg : gInv.IsSymm) : (inducedInvMetric J gInv).IsSymm := by
  rw [Matrix.IsSymm, inducedInvMetric_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hg.eq, Matrix.mul_assoc]

/-- If `gInv` is positive semidefinite, then `inducedInvMetric J gInv` is positive semidefinite. -/
theorem inducedInvMetric_posSemidef {M N : ℕ} (J : Matrix (Fin M) (Fin N) ℝ)
    {gInv : Matrix (Fin N) (Fin N) ℝ} (hg : gInv.PosSemidef) :
    (inducedInvMetric J gInv).PosSemidef := by
  simpa only [inducedInvMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hg.mul_mul_conjTranspose_same J

/-- Metric-preconditioned parameter-to-mode trajectory transformation: if
`δθ = -η • (gInv *ᵥ (Jᵀ *ᵥ r))`, then `J *ᵥ δθ = -η • (inducedInvMetric J gInv *ᵥ r)`. -/
theorem mulVec_preconditioned_step {M N : ℕ} (J : Matrix (Fin M) (Fin N) ℝ)
    (gInv : Matrix (Fin N) (Fin N) ℝ) (r : Fin M → ℝ) (η : ℝ) {δθ : Fin N → ℝ}
    (hstep : δθ = -η • (gInv *ᵥ (Jᵀ *ᵥ r))) : J *ᵥ δθ = -η • (inducedInvMetric J gInv *ᵥ r) := by
  rw [hstep, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, inducedInvMetric_def]

/-- Under full column rank (`Function.Injective J.mulVec`), `J.pinv * J = 1`. -/
theorem pinv_mul_self_of_injective {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : J.pinv * J = 1 :=
  Matrix.pinv_mul_self_eq_one_of_mulVec_injective hJ

/-- Under full column rank (`Function.Injective J.mulVec`), `J.pinv = (Jᵀ * J)⁻¹ * Jᵀ`. -/
theorem pinv_eq_inv_transpose_mul_of_injective {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : J.pinv = (Jᵀ * J)⁻¹ * Jᵀ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.pinv_eq_of_mulVec_injective hJ

/-- Under full column rank (`Function.Injective J.mulVec`), `Jᵀ * J` is a unit. -/
theorem isUnit_transpose_mul_self_of_injective {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : IsUnit (Jᵀ * J) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective J).mpr hJ

/-- Under full column rank (`Function.Injective J.mulVec`), `Jᵀ * J` is positive definite. -/
theorem posDef_transpose_mul_self_of_injective {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : (Jᵀ * J).PosDef := by
  have hpsd : (Jᵀ * J).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self J
  exact hpsd.posDef_iff_isUnit.mpr (isUnit_transpose_mul_self_of_injective hJ)

/-- Under full column rank (`Function.Injective J.mulVec`), `J.pinv * J.pinvᵀ = (Jᵀ * J)⁻¹`. -/
theorem pinv_mul_pinv_transpose_of_injective {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : J.pinv * J.pinvᵀ = (Jᵀ * J)⁻¹ := by
  have hpinv : (Jᵀ * J).pinv = J.pinv * J.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_conjTranspose_mul_self J
  rw [← hpinv, Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_injective hJ)]

/-- Canonical pullback recovery: when `Function.Injective J.mulVec` and `J * gInv * Jᵀ = 1`,
multiplying on the left by `J.pinv` and on the right by `J.pinvᵀ` recovers
`gInv = J.pinv * J.pinvᵀ = (Jᵀ * J)⁻¹`. -/
theorem inv_metric_eq_of_inducedInvMetric_eq_one {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    {gInv : Matrix (Fin N) (Fin N) ℝ} (hJ : Function.Injective J.mulVec)
    (heq : inducedInvMetric J gInv = 1) : gInv = J.pinv * J.pinvᵀ ∧ gInv = (Jᵀ * J)⁻¹ := by
  have hL : J.pinv * J = 1 := pinv_mul_self_of_injective hJ
  have hR : Jᵀ * J.pinvᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hg1 : gInv = J.pinv * inducedInvMetric J gInv * J.pinvᵀ := by
    rw [inducedInvMetric_def]
    simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [heq, Matrix.mul_one] at hg1
  exact ⟨hg1, hg1.trans (pinv_mul_pinv_transpose_of_injective hJ)⟩

/-- Metric recovery from `inducedInvMetric J gInv = 1` and `g * gInv = 1`: under full column rank
of `J`, the metric `g` equals the pullback Gram matrix `Jᵀ * J`. -/
theorem metric_eq_transpose_mul_of_inducedInvMetric_eq_one {M N : ℕ}
    {J : Matrix (Fin M) (Fin N) ℝ} {g gInv : Matrix (Fin N) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) (heq : inducedInvMetric J gInv = 1)
    (hinv : g * gInv = 1) : g = Jᵀ * J := by
  have hgInv := (inv_metric_eq_of_inducedInvMetric_eq_one hJ heq).2
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hJ)
  rw [← Matrix.mul_one g, ← Matrix.nonsing_inv_mul _ hdet, ← hgInv, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

/-- Under full column rank (`Function.Injective J.mulVec`), `inducedInvMetric J (Jᵀ * J)⁻¹` equals
the orthogonal range projector `J * J.pinv`. -/
theorem inducedInvMetric_inv_eq_mul_pinv {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : inducedInvMetric J (Jᵀ * J)⁻¹ = J * J.pinv := by
  rw [← Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_injective hJ)]
  simpa only [inducedInvMetric_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose J

/-- Under full column rank (`Function.Injective J.mulVec`), `inducedInvMetric J (Jᵀ * J)⁻¹` is
symmetric. -/
theorem isSymm_inducedInvMetric_inv {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : (inducedInvMetric J (Jᵀ * J)⁻¹).IsSymm := by
  rw [inducedInvMetric_inv_eq_mul_pinv hJ]
  simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isHermitian_mul_pinv J).eq

/-- Under full column rank (`Function.Injective J.mulVec`), `inducedInvMetric J (Jᵀ * J)⁻¹` is
idempotent. -/
theorem isIdempotentElem_inducedInvMetric_inv {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) : IsIdempotentElem (inducedInvMetric J (Jᵀ * J)⁻¹) := by
  rw [inducedInvMetric_inv_eq_mul_pinv hJ]
  exact (Matrix.isMoorePenroseInverse_pinv J).isInnerInverse.isIdempotentElem_mul_left

private lemma gramCore_one_eq_inv {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) :
    Matrix.gramCore (1 : Matrix (Fin M) (Fin M) ℝ) J = (Jᵀ * J)⁻¹ := by
  rw [Matrix.gramCore_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one,
    Matrix.pinv_mul_self_mul_pinv,
    Matrix.IsUnit.pinv_eq_inv (isUnit_transpose_mul_self_of_injective hJ)]

open scoped Matrix.Norms.Frobenius in
/-- Exact Pythagorean Frobenius decomposition for `J * X * Jᵀ - 1`:
`‖inducedInvMetric J X - 1‖ ^ 2 = ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 +`
`‖inducedInvMetric J (X - (Jᵀ * J)⁻¹)‖ ^ 2`. -/
theorem frobenius_norm_sq_inducedInvMetric_sub_one {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖inducedInvMetric J X - 1‖ ^ 2 =
      ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 + ‖inducedInvMetric J (X - (Jᵀ * J)⁻¹)‖ ^ 2 := by
  rw [show ‖inducedInvMetric J X - 1‖ ^ 2 = ‖1 - Matrix.twoSidedApprox J X‖ ^ 2 by
      simp [Matrix.twoSidedApprox_def, inducedInvMetric_def, norm_sub_rev],
    show ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 = ‖1 - Matrix.gramLowRankApprox 1 J‖ ^ 2 by
      simp [Matrix.gramLowRankApprox_def, gramCore_one_eq_inv hJ, inducedInvMetric_def,
        norm_sub_rev],
    show ‖inducedInvMetric J (X - (Jᵀ * J)⁻¹)‖ ^ 2 =
      ‖Matrix.twoSidedApprox J (X - Matrix.gramCore 1 J)‖ ^ 2 by
      simp [Matrix.twoSidedApprox_def, gramCore_one_eq_inv hJ, inducedInvMetric_def]]
  exact Matrix.frobenius_norm_sq_sub_twoSidedApprox 1 J X

open scoped Matrix.Norms.Frobenius in
/-- Global Frobenius optimality of `X = (Jᵀ * J)⁻¹`: for every `X : Matrix (Fin N) (Fin N) ℝ`,
`‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 ≤ ‖inducedInvMetric J X - 1‖ ^ 2`. -/
theorem frobenius_norm_sq_inducedInvMetric_inv_sub_one_le {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 ≤ ‖inducedInvMetric J X - 1‖ ^ 2 := by
  rw [frobenius_norm_sq_inducedInvMetric_sub_one hJ X]; exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius norm optimality of `X = (Jᵀ * J)⁻¹`: for every `X : Matrix (Fin N) (Fin N) ℝ`,
`‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ≤ ‖inducedInvMetric J X - 1‖`. -/
theorem frobenius_norm_inducedInvMetric_inv_sub_one_le {M N : ℕ} {J : Matrix (Fin M) (Fin N) ℝ}
    (hJ : Function.Injective J.mulVec) (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ≤ ‖inducedInvMetric J X - 1‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (frobenius_norm_sq_inducedInvMetric_inv_sub_one_le hJ X)

open scoped Matrix.Norms.Frobenius in
/-- Unique global Frobenius minimization: under `Function.Injective J.mulVec`, `X = (Jᵀ * J)⁻¹` is
the unique matrix minimizing `‖J * X * Jᵀ - 1‖ ^ 2` over `Matrix (Fin N) (Fin N) ℝ`. -/
theorem existsUnique_min_frobenius_norm_inducedInvMetric_sub_one {M N : ℕ}
    {J : Matrix (Fin M) (Fin N) ℝ} (hJ : Function.Injective J.mulVec) :
    ∃! X : Matrix (Fin N) (Fin N) ℝ, ∀ Y : Matrix (Fin N) (Fin N) ℝ,
      ‖inducedInvMetric J X - 1‖ ^ 2 ≤ ‖inducedInvMetric J Y - 1‖ ^ 2 := by
  refine ⟨(Jᵀ * J)⁻¹, fun Y ↦ frobenius_norm_sq_inducedInvMetric_inv_sub_one_le hJ Y,
    fun X hmin ↦ ?_⟩
  have hle := hmin (Jᵀ * J)⁻¹; rw [frobenius_norm_sq_inducedInvMetric_sub_one hJ X] at hle
  have hzero : inducedInvMetric J (X - (Jᵀ * J)⁻¹) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  have hL : J.pinv * J = 1 := pinv_mul_self_of_injective hJ
  have hR : Jᵀ * J.pinvᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hdiff : X - (Jᵀ * J)⁻¹ = J.pinv * inducedInvMetric J (X - (Jᵀ * J)⁻¹) * J.pinvᵀ := by
    rw [inducedInvMetric_def]
    simp only [← Matrix.mul_assoc, hL, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one]
  rw [hzero, Matrix.mul_zero, Matrix.zero_mul, sub_eq_zero] at hdiff; exact hdiff

end CoordinateMetric

/-! ### Exact Exponential ODE Trajectories Under Natural Gradient Flow -/

section NaturalGradientFlow

private lemma ode_exp_sol {φ : ℝ → ℝ} {c : ℝ}
    (hode : ∀ t : ℝ, HasDerivAt φ (c * φ t) t) (t : ℝ) : φ t = φ 0 * Real.exp (c * t) := by
  let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-c * s)
  have hψ : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c)) s := by
      simpa only [Function.comp_def, mul_one] using
        (Real.hasDerivAt_exp (-c * s)).comp s ((hasDerivAt_id s).const_mul (-c))
    convert (hode s).mul hexp using 1; ring
  have hconst : ψ t = φ 0 := by
    simpa [ψ] using is_const_of_deriv_eq_zero
      (fun s ↦ (hψ s).differentiableAt) (fun s ↦ (hψ s).deriv) t 0
  calc φ t = ψ t * Real.exp (c * t) := by
        simp only [ψ, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ = φ 0 * Real.exp (c * t) := by rw [hconst]

/-- Exact solution of the orthonormal natural gradient ODE `dα^i/dt = -2 (α^i - β^i)`:
`α t i = (α 0 i - β i) * Real.exp (-2 * t) + β i`. -/
theorem natGradFlow_sol {N : ℕ} {α : ℝ → Fin N → ℝ} {β : Fin N → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ α s i) (-2 * (α t i - β i)) t)
    (t : ℝ) (i : Fin N) : α t i = (α 0 i - β i) * Real.exp (-2 * t) + β i :=
  sub_eq_iff_eq_add.mp (ode_exp_sol (fun s ↦ by
    simpa only [sub_zero] using (hode s i).fun_sub (hasDerivAt_const s (β i))) t)

/-- Exponential decay of the squared parameter error under the orthonormal natural gradient flow:
`∑ i, (α t i - β i) ^ 2 = Real.exp (-4 * t) * ∑ i, (α 0 i - β i) ^ 2`. -/
theorem natGradFlow_loss_decay {N : ℕ} {α : ℝ → Fin N → ℝ} {β : Fin N → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ α s i) (-2 * (α t i - β i)) t) (t : ℝ) :
    (∑ i : Fin N, (α t i - β i) ^ 2) = Real.exp (-4 * t) * (∑ i : Fin N, (α 0 i - β i) ^ 2) := by
  rw [show Real.exp (-4 * t) = Real.exp (-2 * t) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [natGradFlow_sol hode t i, add_sub_cancel_right]; ring

/-- Exact solution of the Hilbert-space mode residual ODE `dε_I/dt = -η * ε_I`:
`ε t I = ε 0 I * Real.exp (-η * t)`. -/
theorem hilbertFlow_sol {M : ℕ} {ε : ℝ → Fin M → ℝ} {η : ℝ}
    (hode : ∀ t : ℝ, ∀ I : Fin M, HasDerivAt (fun s ↦ ε s I) (-η * ε t I) t)
    (t : ℝ) (I : Fin M) : ε t I = ε 0 I * Real.exp (-η * t) := ode_exp_sol (fun s ↦ hode s I) t

/-- Exponential decay of the half-squared mode residual loss under Hilbert-space natural gradient
flow: `(1 / 2) * ∑ I, ε t I ^ 2 = Real.exp (-2 * η * t) * ((1 / 2) * ∑ I, ε 0 I ^ 2)`. -/
theorem hilbertFlow_loss_decay {M : ℕ} {ε : ℝ → Fin M → ℝ} {η : ℝ}
    (hode : ∀ t : ℝ, ∀ I : Fin M, HasDerivAt (fun s ↦ ε s I) (-η * ε t I) t) (t : ℝ) :
    (1 / 2 * ∑ I : Fin M, ε t I ^ 2) =
      Real.exp (-2 * η * t) * (1 / 2 * ∑ I : Fin M, ε 0 I ^ 2) := by
  rw [show Real.exp (-2 * η * t) = Real.exp (-η * t) ^ 2 by rw [sq, ← Real.exp_add]; ring_nf,
    Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [hilbertFlow_sol hode t I]; ring

/-- Verification that `(α₀ i - β i) * Real.exp (-2 * t) + β i` satisfies the orthonormal natural
gradient ODE `dα^i/dt = -2 (α^i - β^i)`. -/
theorem hasDerivAt_natGradFlow {N : ℕ} (α₀ β : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ (α₀ i - β i) * Real.exp (-2 * s) + β i)
      (-2 * (((α₀ i - β i) * Real.exp (-2 * t) + β i) - β i)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
  convert ((hexp.const_mul (α₀ i - β i)).fun_add (hasDerivAt_const t (β i))) using 1; ring

/-- Verification that `ε₀ I * Real.exp (-η * t)` satisfies the Hilbert-space mode residual ODE
`dε_I/dt = -η * ε_I`. -/
theorem hasDerivAt_hilbertFlow {M : ℕ} (ε₀ : Fin M → ℝ) (η t : ℝ) (I : Fin M) :
    HasDerivAt (fun s ↦ ε₀ I * Real.exp (-η * s)) (-η * (ε₀ I * Real.exp (-η * t))) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-η * s)) (Real.exp (-η * t) * (-η)) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (-η * t)).comp t ((hasDerivAt_id t).const_mul (-η))
  convert (hexp.const_mul (ε₀ I)) using 1; ring

/-- Coupled parameter-to-mode flow theorem: if mode coordinates `a t : Fin M → ℝ` evolve via the
chain rule `da_I/dt = (J t *ᵥ dθ t) I` under preconditioned parameter velocity
`dθ t = -η • (gInv t *ᵥ ((J t)ᵀ *ᵥ (a t - α)))` and `inducedInvMetric (J t) (gInv t) = 1`, then
`a t I - α I = (a 0 I - α I) * Real.exp (-η * t)`. -/
theorem hilbertModeFlow_of_inducedInvMetric_eq_one {M N : ℕ}
    {a : ℝ → Fin M → ℝ} {α : Fin M → ℝ} {J : ℝ → Matrix (Fin M) (Fin N) ℝ}
    {gInv : ℝ → Matrix (Fin N) (Fin N) ℝ} {dθ : ℝ → Fin N → ℝ} {η : ℝ}
    (hchain : ∀ t : ℝ, ∀ I : Fin M, HasDerivAt (fun s ↦ a s I) ((J t *ᵥ dθ t) I) t)
    (hstep : ∀ t : ℝ, dθ t = -η • (gInv t *ᵥ ((J t)ᵀ *ᵥ (a t - α))))
    (hmet : ∀ t : ℝ, inducedInvMetric (J t) (gInv t) = 1) (t : ℝ) (I : Fin M) :
    a t I - α I = (a 0 I - α I) * Real.exp (-η * t) := by
  refine hilbertFlow_sol (ε := fun s K ↦ a s K - α K) (fun s K ↦ ?_) t I
  have hvel : J s *ᵥ dθ s = -η • (a s - α) := by
    rw [mulVec_preconditioned_step (J s) (gInv s) (a s - α) η (hstep s), hmet s, Matrix.one_mulVec]
  simpa only [sub_zero, hvel, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using
    (hchain s K).fun_sub (hasDerivAt_const s (α K))

end NaturalGradientFlow

/-! ### Data-Driven Importance-Weighted Empirical Metric, Generalized Loss, and Witnesses -/

section EmpiricalMetric

/-- Empirical batch Jacobian `M_{β i} = ∂f_θ(x_β)/∂θ^i` evaluated on a batch `x : Fin B → α`. -/
noncomputable def empiricalJac {α : Type*} {N B : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (x : Fin B → α) (θ : Fin N → ℝ) : Matrix (Fin B) (Fin N) ℝ :=
  Matrix.of fun β i ↦ paramPartial f θ i (x β)
/-- Definitional expansion of `empiricalJac`. -/
theorem empiricalJac_def {α : Type*} {N B : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (x : Fin B → α) (θ : Fin N → ℝ) :
    empiricalJac f x θ = Matrix.of fun β i ↦ paramPartial f θ i (x β) := rfl

/-- Empirical residual vector `Δ_β = f_θ(x_β) - y_β` on a batch `(x, y)`. -/
noncomputable def empiricalRes {α : Type*} {N B : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (x : Fin B → α) (y : Fin B → ℝ) (θ : Fin N → ℝ) : Fin B → ℝ := fun β ↦ f θ (x β) - y β
/-- Definitional expansion of `empiricalRes`. -/
theorem empiricalRes_def {α : Type*} {N B : ℕ} (f : (Fin N → ℝ) → α → ℝ)
    (x : Fin B → α) (y : Fin B → ℝ) (θ : Fin N → ℝ) :
    empiricalRes f x y θ = fun β ↦ f θ (x β) - y β := rfl

/-- Importance-weight diagonal matrix `μ_{αβ} = δ_{αβ} w(x_β) / ρ(x_β)` comparing target weight `w`
and sampling density `ρ` on batch points `x : Fin B → α`. -/
noncomputable def importanceMat {α : Type*} {B : ℕ} (w ρ : α → ℝ) (x : Fin B → α) :
    Matrix (Fin B) (Fin B) ℝ := Matrix.diagonal fun β ↦ w (x β) / ρ (x β)
/-- Definitional expansion of `importanceMat`. -/
theorem importanceMat_def {α : Type*} {B : ℕ} (w ρ : α → ℝ) (x : Fin B → α) :
    importanceMat w ρ x = Matrix.diagonal fun β ↦ w (x β) / ρ (x β) := rfl

/-- Entrywise formula for the importance-weighted gradient vector `(Mᵀ * importanceMat w ρ x) *ᵥ Δ`:
its `i`-th entry equals `∑ β, (w (x β) / ρ (x β)) * M β i * Δ β`. -/
theorem transpose_mul_importanceMat_mulVec_apply {α : Type*} {B N : ℕ}
    (M : Matrix (Fin B) (Fin N) ℝ) (w ρ : α → ℝ) (x : Fin B → α) (Δ : Fin B → ℝ) (i : Fin N) :
    ((Mᵀ * importanceMat w ρ x) *ᵥ Δ) i = ∑ β : Fin B, (w (x β) / ρ (x β)) * M β i * Δ β := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    importanceMat_def, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Entrywise formula for the importance-weighted empirical metric `Mᵀ * importanceMat w ρ x * M`:
its `(i, j)` entry equals `∑ β, (w (x β) / ρ (x β)) * M β i * M β j`. -/
theorem transpose_mul_importanceMat_mul_apply {α : Type*} {B N : ℕ}
    (M : Matrix (Fin B) (Fin N) ℝ) (w ρ : α → ℝ) (x : Fin B → α) (i j : Fin N) :
    (Mᵀ * importanceMat w ρ x * M) i j =
      ∑ β : Fin B, (w (x β) / ρ (x β)) * M β i * M β j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, importanceMat_def, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]; exact Finset.sum_congr rfl fun β _ ↦ by ring

/-- Empirical gradient estimator specialization for `empiricalJac` and `empiricalRes`. -/
theorem empiricalJac_transpose_mul_importanceMat_mulVec {α : Type*} {N B : ℕ}
    (f : (Fin N → ℝ) → α → ℝ) (w ρ : α → ℝ) (x : Fin B → α) (y : Fin B → ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    (((empiricalJac f x θ)ᵀ * importanceMat w ρ x) *ᵥ empiricalRes f x y θ) i = ∑ β : Fin B,
      (w (x β) / ρ (x β)) * paramPartial f θ i (x β) * (f θ (x β) - y β) := by
  rw [transpose_mul_importanceMat_mulVec_apply]; rfl

/-- Empirical pullback metric specialization for `empiricalJac`. -/
theorem empiricalJac_transpose_mul_importanceMat_mul_self {α : Type*} {N B : ℕ}
    (f : (Fin N → ℝ) → α → ℝ) (w ρ : α → ℝ) (x : Fin B → α) (θ : Fin N → ℝ) (i j : Fin N) :
    ((empiricalJac f x θ)ᵀ * importanceMat w ρ x * empiricalJac f x θ) i j = ∑ β : Fin B,
      (w (x β) / ρ (x β)) * paramPartial f θ i (x β) * paramPartial f θ j (x β) := by
  rw [transpose_mul_importanceMat_mul_apply]; rfl

/-- When the target weight `w` matches the nonzero sampling density `ρ` at all batch points
`x β`, the importance-weight matrix `importanceMat w ρ x` reduces to the identity `1`. -/
theorem importanceMat_eq_one_of_eq {α : Type*} {B : ℕ} {w ρ : α → ℝ} {x : Fin B → α}
    (h : ∀ β : Fin B, w (x β) = ρ (x β) ∧ ρ (x β) ≠ 0) : importanceMat w ρ x = 1 := by
  ext α' β'; by_cases hne : α' = β' <;> simp [importanceMat_def, hne]; subst hne; simp [h]

/-- When `w (x β) = ρ (x β) ≠ 0` on the batch, the weighted empirical metric reduces to `Mᵀ * M`. -/
theorem transpose_mul_importanceMat_mul_self_of_eq {α : Type*} {B N : ℕ}
    (M : Matrix (Fin B) (Fin N) ℝ) {w ρ : α → ℝ} {x : Fin B → α}
    (h : ∀ β : Fin B, w (x β) = ρ (x β) ∧ ρ (x β) ≠ 0) :
    Mᵀ * importanceMat w ρ x * M = Mᵀ * M := by rw [importanceMat_eq_one_of_eq h, Matrix.mul_one]

/-- When `w (x β) = ρ (x β) ≠ 0` on the batch, the weighted empirical gradient reduces to
`Mᵀ *ᵥ Δ`. -/
theorem transpose_mul_importanceMat_mulVec_of_eq {α : Type*} {B N : ℕ}
    (M : Matrix (Fin B) (Fin N) ℝ) {w ρ : α → ℝ} {x : Fin B → α} (Δ : Fin B → ℝ)
    (h : ∀ β : Fin B, w (x β) = ρ (x β) ∧ ρ (x β) ≠ 0) :
    (Mᵀ * importanceMat w ρ x) *ᵥ Δ = Mᵀ *ᵥ Δ := by
  rw [importanceMat_eq_one_of_eq h, Matrix.mul_one]

/-- Least-squares optimality of the pseudoinverse update: for any Jacobian
`M : Matrix (Fin B) (Fin N) ℝ` and residual `Δ : EuclideanSpace ℝ (Fin B)`,
`M.pinv.toEuclideanLin (-Δ)` is the unique minimum-norm Euclidean least-squares minimizer of
`‖M.toEuclideanLin δθ - (-Δ)‖`. -/
theorem isLeastSquaresSol_neg_pinv {B N : ℕ} (M : Matrix (Fin B) (Fin N) ℝ)
    (Δ : EuclideanSpace ℝ (Fin B)) :
    M.IsLeastSquaresSol (-Δ) (M.pinv.toEuclideanLin (-Δ)) ∧
      (∀ y : EuclideanSpace ℝ (Fin N),
        M.IsLeastSquaresSol (-Δ) y → ‖M.pinv.toEuclideanLin (-Δ)‖ ≤ ‖y‖) :=
  ⟨Matrix.isLeastSquaresSol_pinv M (-Δ), fun _ hy ↦ Matrix.norm_pinv_toEuclideanLin_le hy⟩

/-- Generalized composite empirical loss `L(θ) = (1 / 2) ∑ β, F(f_θ(β), y_β)^2`. -/
noncomputable def genLoss {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ)
    (y : Fin B → ℝ) (θ : Fin N → ℝ) : ℝ := 1 / 2 * ∑ β : Fin B, (F (f θ β) (y β)) ^ 2
/-- Definitional expansion of `genLoss`. -/
theorem genLoss_def {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ) (y : Fin B → ℝ)
    (θ : Fin N → ℝ) : genLoss F f y θ = 1 / 2 * ∑ β : Fin B, (F (f θ β) (y β)) ^ 2 := rfl

/-- Generalized chain-rule Jacobian `M_{β i} = ∂₁F(f_θ(β), y_β) · ∂f_θ(β)/∂θ^i`. -/
noncomputable def genJacobian {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ)
    (y : Fin B → ℝ) (θ : Fin N → ℝ) : Matrix (Fin B) (Fin N) ℝ :=
  Matrix.of fun β i ↦ deriv (fun u ↦ F u (y β)) (f θ β) * paramPartial f θ i β
/-- Definitional expansion of `genJacobian`. -/
theorem genJacobian_def {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ)
    (y : Fin B → ℝ) (θ : Fin N → ℝ) : genJacobian F f y θ =
      Matrix.of fun β i ↦ deriv (fun u ↦ F u (y β)) (f θ β) * paramPartial f θ i β := rfl

/-- Generalized residual vector `Δ_β = F(f_θ(β), y_β)`. -/
noncomputable def genRes {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ)
    (y : Fin B → ℝ) (θ : Fin N → ℝ) (β : Fin B) : ℝ := F (f θ β) (y β)
/-- Definitional expansion of `genRes`. -/
theorem genRes_def {N B : ℕ} (F : ℝ → ℝ → ℝ) (f : (Fin N → ℝ) → Fin B → ℝ) (y : Fin B → ℝ)
    (θ : Fin N → ℝ) (β : Fin B) : genRes F f y θ β = F (f θ β) (y β) := rfl

/-- Chain-rule gradient identity for the generalized composite loss `genLoss F f y`:
`fderiv ℝ (genLoss F f y) θ (Pi.single i 1) = ((genJacobian F f y θ)ᵀ *ᵥ genRes F f y θ) i`. -/
theorem genLoss_fderiv_eq {N B : ℕ} {F : ℝ → ℝ → ℝ} {f : (Fin N → ℝ) → Fin B → ℝ}
    {y : Fin B → ℝ} {θ : Fin N → ℝ}
    (hF : ∀ β : Fin B, DifferentiableAt ℝ (fun u ↦ F u (y β)) (f θ β))
    (hf : ∀ β : Fin B, DifferentiableAt ℝ (fun θ' ↦ f θ' β) θ) (i : Fin N) :
    fderiv ℝ (genLoss F f y) θ (Pi.single i 1) = ((genJacobian F f y θ)ᵀ *ᵥ genRes F f y θ) i := by
  have hfderiv : HasFDerivAt (genLoss F f y)
      ((1 / 2 : ℝ) • ∑ β : Fin B, (2 * F (f θ β) (y β)) •
        (deriv (fun u ↦ F u (y β)) (f θ β) • fderiv ℝ (fun θ' ↦ f θ' β) θ)) θ :=
    (HasFDerivAt.fun_sum fun β _ ↦ hasFDerivAt_sq
      ((hF β).hasDerivAt.comp_hasFDerivAt (h₂ := fun u ↦ F u (y β)) θ (hf β).hasFDerivAt)).const_mul
      (1 / 2 : ℝ)
  rw [hfderiv.fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    genJacobian_def, Matrix.of_apply, genRes_def, paramPartial_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by ring

end EmpiricalMetric

/-! ### Concrete Non-Degenerate Witnesses on `[0, 1]` and `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

private lemma integral_Icc_quad (a b c : ℝ) :
    ∫ x in Set.Icc (0 : ℝ) 1, (a * x ^ 2 + b * x + c) = a / 3 + b / 2 + c := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ a / 3 * y ^ 3 + b / 2 * y ^ 2 + c * y)
        (a * x ^ 2 + b * x + c) x := fun x _ ↦ by
    have h3 : HasDerivAt (fun y : ℝ ↦ a / 3 * y ^ 3) (a * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (a / 3) using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ b / 2 * y ^ 2) (b * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (b / 2) using 1; ring
    have h1 : HasDerivAt (fun y : ℝ ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    convert (h3.fun_add h2).fun_add h1 using 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ ↦ a * x ^ 2 + b * x + c).intervalIntegrable
      0 1)).trans ?_; ring

private lemma paramPartial_affine_two (ψ : ℝ → ℝ) (θ : Fin 2 → ℝ) (x : ℝ) :
    let f : (Fin 2 → ℝ) → ℝ → ℝ := fun θ' y ↦ θ' 0 + θ' 1 * ψ y
    paramPartial f θ 0 x = 1 ∧ paramPartial f θ 1 x = ψ x := by
  intro f
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h1 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ θ' 1 * ψ x) (ψ x • p₁) θ :=
    (by simpa using (hasDerivAt_id (θ 1)).mul_const (ψ x) :
      HasDerivAt (fun u : ℝ ↦ u * ψ x) (ψ x) (θ 1)).comp_hasFDerivAt
      (h₂ := fun u : ℝ ↦ u * ψ x) θ p₁.hasFDerivAt
  have hf : HasFDerivAt (fun θ' ↦ f θ' x) (p₀ + ψ x • p₁) θ := p₀.hasFDerivAt.fun_add h1
  rw [paramPartial_def, paramPartial_def, hf.fderiv]; refine ⟨?_, ?_⟩ <;> simp [p₀, p₁]

/-- Non-degenerate witness on `Measure.restrict volume (Set.Icc (0 : ℝ) 1)`: the shifted Legendre
basis `1`, `√3 * (2 * x - 1)` yields a 2-parameter family whose pullback metric on `[0, 1]` equals
the identity matrix `1` for every `θ : Fin 2 → ℝ`. -/
theorem exists_pullbackMetric_eq_one_Icc :
    ∃ f : (Fin 2 → ℝ) → ℝ → ℝ,
      (∀ θ x, paramPartial f θ 0 x = 1 ∧ paramPartial f θ 1 x = Real.sqrt 3 * (2 * x - 1)) ∧
      (∀ θ, pullbackMetric (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) f θ = 1) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.sqrt 3 * (2 * x - 1)
  let f : (Fin 2 → ℝ) → ℝ → ℝ := fun θ x ↦ θ 0 + θ 1 * ψ x
  have hp := paramPartial_affine_two ψ
  refine ⟨f, hp, fun θ ↦ pullbackMetric_eq_one_of_orthonormal fun i j ↦ ?_⟩
  have hp0 : ∀ x, paramPartial f θ 0 x = 1 := fun x ↦ (hp θ x).1
  have hp1 : ∀ x, paramPartial f θ 1 x = ψ x := fun x ↦ (hp θ x).2
  have h01 : ∫ x in Set.Icc (0 : ℝ) 1, ψ x = 0 := by
    rw [show ψ = fun x ↦ 0 * x ^ 2 + (2 * Real.sqrt 3) * x + (-Real.sqrt 3) by
      ext x; simp only [ψ]; ring, integral_Icc_quad]; ring
  fin_cases i <;> fin_cases j
  · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial f θ 0 x * paramPartial f θ 0 x = 1; simp [hp0]
  · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial f θ 0 x * paramPartial f θ 1 x = 0
    simpa only [hp0, hp1, one_mul] using h01
  · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial f θ 1 x * paramPartial f θ 0 x = 0
    simpa only [hp0, hp1, mul_one] using h01
  · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial f θ 1 x * paramPartial f θ 1 x = 1
    rw [show (fun x : ℝ ↦ paramPartial f θ 1 x * paramPartial f θ 1 x) =
        fun x ↦ 12 * x ^ 2 + (-12) * x + 3 by
      ext x; rw [hp1]
      calc ψ x * ψ x = (Real.sqrt 3 * Real.sqrt 3) * (2 * x - 1) ^ 2 := by simp only [ψ]; ring
        _ = 12 * x ^ 2 + (-12) * x + 3 := by rw [Real.mul_self_sqrt (by norm_num)]; ring,
      integral_Icc_quad]; norm_num

/-- Non-degenerate witness on `Measure.restrict volume (Set.Icc (0 : ℝ) 1)`: the affine basis
`1`, `x` produces a nontrivial symmetric positive-definite pullback metric
`Matrix.of ![![1, 1 / 2], ![1 / 2, 1 / 3]] ≠ 1`. -/
theorem exists_pullbackMetric_posDef_ne_one_Icc :
    ∃ g : (Fin 2 → ℝ) → ℝ → ℝ,
      (∀ θ, pullbackMetric (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) g θ =
        Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1 / 3]]) ∧
      (∀ θ, (pullbackMetric (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) g θ).PosDef) ∧
      (∀ θ, pullbackMetric (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) g θ ≠ 1) := by
  let g : (Fin 2 → ℝ) → ℝ → ℝ := fun θ x ↦ θ 0 + θ 1 * x
  have hp := paramPartial_affine_two (fun x ↦ x)
  have hmet : ∀ θ, pullbackMetric (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) g θ =
      Matrix.of ![![(1 : ℝ), 1 / 2], ![1 / 2, 1 / 3]] := by
    intro θ; have hp0 : ∀ x, paramPartial g θ 0 x = 1 := fun x ↦ (hp θ x).1
    have hp1 : ∀ x, paramPartial g θ 1 x = x := fun x ↦ (hp θ x).2
    ext i j; fin_cases i <;> fin_cases j
    · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial g θ 0 x * paramPartial g θ 0 x = 1; simp [hp0]
    · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial g θ 0 x * paramPartial g θ 1 x = 1 / 2
      simp_rw [hp0, hp1, one_mul]; simpa using integral_Icc_quad 0 1 0
    · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial g θ 1 x * paramPartial g θ 0 x = 1 / 2
      simp_rw [hp0, hp1, mul_one]; simpa using integral_Icc_quad 0 1 0
    · change ∫ x in Set.Icc (0 : ℝ) 1, paramPartial g θ 1 x * paramPartial g θ 1 x = 1 / 3
      simp_rw [hp1]; simpa [sq] using integral_Icc_quad 1 0 0
  refine ⟨g, hmet, fun θ ↦ ?_, fun θ h1 ↦ ?_⟩
  · rw [hmet θ]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; fin_cases i <;> fin_cases j <;> simp) fun v hv ↦ ?_
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show v 0 * (1 * v 0 + 1 / 2 * v 1) + v 1 * (1 / 2 * v 0 + 1 / 3 * v 1) =
        (v 0 + 1 / 2 * v 1) ^ 2 + 1 / 12 * v 1 ^ 2 by ring]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hv1]; simp only [mul_zero, add_zero, zero_pow two_ne_zero]; positivity
    · positivity
  · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hmet θ ▸ h1); norm_num at h01

open scoped Matrix.Norms.Frobenius in
/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` and `Matrix (Fin 3) (Fin 2) ℝ`:
1. On `EuclideanSpace ℝ (Fin 2)`, projecting `u = !₂[3, 4]` onto the 1-dimensional orthonormal
   mode family `h 0 = EuclideanSpace.single 0 1` gives exact Pythagorean residual
   `‖u - modeApprox h c‖ ^ 2 = 16 + (3 - c 0) ^ 2`, uniquely minimized at `c = modeCoeff h u`.
2. For the full-column-rank `3 × 2` Jacobian `J = Matrix.of ![![1, 0], ![0, 1], ![1, 1]]`,
   `inducedInvMetric J (Jᵀ * J)⁻¹` is a nontrivial symmetric idempotent `3 × 3` range projector
   strictly minimizing `‖inducedInvMetric J X - 1‖ ^ 2` with value `1 < 3`. -/
theorem exists_hilbertProjection_and_inducedMetric_euclidean_fin_two :
    ∃ (h : Fin 1 → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
      (J : Matrix (Fin 3) (Fin 2) ℝ),
      Orthonormal ℝ h ∧
      (∀ c : Fin 1 → ℝ, ‖u - modeApprox h c‖ ^ 2 = 16 + (3 - c 0) ^ 2) ∧
      Function.Injective J.mulVec ∧
      inducedInvMetric J (Jᵀ * J)⁻¹ ≠ 0 ∧ inducedInvMetric J (Jᵀ * J)⁻¹ ≠ 1 ∧
      (inducedInvMetric J (Jᵀ * J)⁻¹).IsSymm ∧
      IsIdempotentElem (inducedInvMetric J (Jᵀ * J)⁻¹) ∧
      ‖inducedInvMetric J (Jᵀ * J)⁻¹ - 1‖ ^ 2 < ‖inducedInvMetric J 0 - 1‖ ^ 2 := by
  let h : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  let J : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
  have hh : Orthonormal ℝ h := by rw [orthonormal_subsingleton_iff]; simp [h, PiLp.norm_single]
  have hcoeff : modeCoeff h !₂[3, 4] 0 = 3 := by
    simp [modeCoeff_def, h, EuclideanSpace.inner_single_left]
  have hproj_sq : ‖!₂[3, 4] - modeApprox h (modeCoeff h !₂[3, 4])‖ ^ 2 = 16 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [modeApprox_def, h, hcoeff]; norm_num
  have hJ : Function.Injective J.mulVec := fun v w hvw ↦ by
    have h0 := congrFun hvw 0; have h1 := congrFun hvw 1
    simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> assumption
  have hGinv : (Jᵀ * J)⁻¹ = Matrix.of ![![(2 : ℝ) / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hP : inducedInvMetric J (Jᵀ * J)⁻¹ =
      Matrix.of ![![(2 : ℝ) / 3, -(1 / 3), 1 / 3], ![-(1 / 3), 2 / 3, 1 / 3],
        ![1 / 3, 1 / 3, 2 / 3]] := by
    rw [inducedInvMetric_def, hGinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨h, !₂[3, 4], J, hh, fun c ↦ by
    rw [norm_sub_modeApprox_sq hh !₂[3, 4] c, hproj_sq, Fin.sum_univ_one, hcoeff], hJ,
    fun h0 ↦ by have h00 := congrArg (· 0 0) (hP ▸ h0); norm_num at h00,
    fun h1 ↦ by have h00 := congrArg (· 0 0) (hP ▸ h1); norm_num at h00,
    isSymm_inducedInvMetric_inv hJ, isIdempotentElem_inducedInvMetric_inv hJ, ?_⟩
  rw [hP, inducedInvMetric_def, Matrix.mul_zero, Matrix.zero_mul, zero_sub, norm_neg,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_three]; norm_num

end ConcreteWitnesses

end Papers.arxiv_2604_01279
