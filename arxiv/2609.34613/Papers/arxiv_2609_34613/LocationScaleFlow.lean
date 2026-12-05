module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Papers.arxiv_2609_34613.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flexible Flow Paths in Location–Scale Families

This module formalizes the location–scale flow matching framework, continuity equation, affine ODE
uniqueness, Euclidean kinetic flow energy minimization, and sinusoidal interpolant analysis in
Zeyuan Yu, Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale
Families* (`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `locationScale_quantile_leftInverse`, `otQuantileDisplacement_coord_eq`: coordinate-wise quantile
  displacement reduction to `x₁ + σ_min • x`.
* `euclideanDivergence`, `hasDerivAt_locationScalePDF_continuity`,
  `deriv_locationScalePDF_continuity`, `hasDerivAt_log_locationScalePDF_along_flow`,
  `hasDerivAt_isoExpPowerPDF_continuity`, `locationScaleMeasure_map_flow_eq`,
  `map_affineFlow_eq_locationScaleMeasure`, `isoExpPowerMeasure_map_flow_eq`: Euclidean divergence,
  pointwise continuity equation, log-density evolution, and measure pushforward identities.
* `affineFlow_unique_general_iff`, `affineFlow_unique_global_iff`, `affineFlow_unique_iff`:
  existence and uniqueness of the affine sample flow solving the location–scale ODE.
* `integral_norm_locationScaleVectorField_sq`, `euclideanFlowEnergy_otInterpolant`,
  `locationScale_euclideanFlowEnergy_min`, `locationScale_euclideanFlowEnergy_eq_min_iff`,
  `isoExpPower_minEnergy`, `isoExpPower_two_minEnergy`,
  `isoExpPower_minEnergy_counterexample_q_one`, `otConditionalFlow_apply`,
  `hasDerivAt_otConditionalFlow`: minimal Euclidean kinetic flow energy, uniqueness of the affine
  OT interpolant, exponential-power scaling repair, and Gaussian specialization.
* `locationScaleVectorField_sinusoidal_eq`, `hasDerivAt_affineFlow_sinusoidal`,
  `sinusoidal_euclideanFlowEnergy_eq`, `sinusoidal_euclideanFlowEnergy_strict_gt`,
  `sinusoidal_isoExpPower_energy_strict_gt`: sinusoidal velocity field, sample flow, exact
  Euclidean energy, and strict suboptimality (`π ^ 2 / 8 > 1`).

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 2.1, Section 3, and Appendix A.

## Formalization Notes

* In `\label{prop:minengy}` (`pgFM_arXiv.tex:583–592` and `\label{apx:minengy}`,
  `pgFM_arXiv.tex:2474–2500`), the minimal Euclidean flow energy of `isoExpPowerMeasure` includes
  the exponential-power variance factor `expPowerVarScale d q` (`isoExpPower_minEnergy`), which
  equals `1` at `q = 2` (`isoExpPower_two_minEnergy`) and `8` at `(d, q) = (1, 1)`
  (`isoExpPower_minEnergy_counterexample_q_one`); see `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace Topology

local instance instContinuousSMulEuclidean {ι : Type*} [Finite ι] :
    ContinuousSMul ℝ (EuclideanSpace ℝ ι) := by cases nonempty_fintype ι; infer_instance

/-! ### Coordinate-Wise Optimal Transport Quantile Displacement -/

/-- Left-inverse quantile scaling for a univariate location–scale target `F₁`. -/
theorem locationScale_quantile_leftInverse {F₀ Q₀ F₁ : ℝ → ℝ} {x₁ σ_min : ℝ}
    (hQ₀ : Function.LeftInverse Q₀ F₀) (hσ : 0 < σ_min)
    (hF₁ : ∀ y, F₁ y = F₀ ((y - x₁) / σ_min)) :
    Function.LeftInverse (fun u ↦ x₁ + σ_min * Q₀ u) F₁ ∧
      ∀ x, (fun u ↦ x₁ + σ_min * Q₀ u) (F₀ x) = x₁ + σ_min * x :=
  ⟨fun y ↦ by dsimp only; rw [hF₁ y, hQ₀, mul_div_cancel₀ _ hσ.ne', add_sub_cancel],
    fun x ↦ by dsimp only; rw [hQ₀ x]⟩

/-- Coordinate-wise quantile displacement on `EuclideanSpace ℝ ι` reduces to `x₁ + σ_min • x`. -/
theorem otQuantileDisplacement_coord_eq {ι : Type*} (F₀ : ℝ → ℝ) (F₁ Q₁ : ι → ℝ → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {σ_min : ℝ} (hσ : 0 < σ_min)
    (hF₁ : ∀ i y, F₁ i y = F₀ ((y - x₁ i) / σ_min))
    (hQ₁ : ∀ i, Function.LeftInverse (Q₁ i) (F₁ i)) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun z ↦ WithLp.toLp 2 fun i ↦ Q₁ i (F₀ (z i))
    ψ x = x₁ + σ_min • x ∧ (1 - t) • x + t • ψ x = (1 - (1 - σ_min) * t) • x + t • x₁ := by
  intro ψ; have hψ : ψ x = x₁ + σ_min • x := by
    ext i; simp only [ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show F₀ (x i) = F₁ i (x₁ i + σ_min * x i) by
      rw [hF₁ i, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne'], hQ₁ i]
  exact ⟨hψ, by rw [hψ]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring⟩

/-! ### Euclidean Divergence and Continuity Equation -/

/-- Divergence of a vector field `v : E → E` as the trace of its Fréchet derivative. -/
def euclideanDivergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap
/-- Unapplied definitional expansion of `euclideanDivergence`. -/
theorem euclideanDivergence_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E → E) :
    euclideanDivergence v = fun x ↦ LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap := by rfl
/-- Pointwise evaluation of `euclideanDivergence`. -/
@[simp] theorem euclideanDivergence_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E → E) (x : E) :
    euclideanDivergence v x = LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap := by rfl

/-- Coordinate expansion of `euclideanDivergence` along `EuclideanSpace.basisFun ι ℝ`. -/
theorem euclideanDivergence_eq_sum_fderiv {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    euclideanDivergence v x = ∑ i : ι, (fderiv ℝ v x (EuclideanSpace.basisFun ι ℝ i)) i := by
  classical
  rw [euclideanDivergence_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪EuclideanSpace.basisFun ι ℝ i, fderiv ℝ v x (EuclideanSpace.basisFun ι ℝ i)⟫ = _
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]; simp

/-- Product rule for `euclideanDivergence` of a scalar-multiplied vector field `y ↦ f y • v y`. -/
theorem euclideanDivergence_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {v : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    euclideanDivergence (fun y ↦ f y • v y) x =
      f x * euclideanDivergence v x + ⟪v x, gradient f x⟫ := by
  have hfd : HasFDerivAt (fun y ↦ f y • v y)
      (f x • fderiv ℝ v x + (fderiv ℝ f x).smulRight (v x)) x :=
    hf.hasFDerivAt.smul hv.hasFDerivAt
  rw [euclideanDivergence_apply, hfd.fderiv]
  change LinearMap.trace ℝ E (f x • (fderiv ℝ v x).toLinearMap +
    ((fderiv ℝ f x).smulRight (v x)).toLinearMap) = _
  rw [map_add, map_smul, smul_eq_mul, euclideanDivergence_apply]; congr 1
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b, real_inner_comm (gradient f x),
    ← b.sum_repr' (gradient f x), sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, (fderiv ℝ f x (b i)) • v x⟫ = ⟪⟪b i, gradient f x⟫ • b i, v x⟫
  rw [HasFDerivAt.fderiv hf.hasGradientAt, InnerProductSpace.toDual_apply_apply,
    real_inner_comm (gradient f x) (b i), real_inner_smul_right, real_inner_smul_left]

private lemma hasFDerivAt_locationScaleVectorField {ι : Type*} [Finite ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (locationScaleVectorField μ σ t)
      ((deriv σ t / σ t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := by
  cases nonempty_fintype ι
  rw [show locationScaleVectorField μ σ t =
      fun y ↦ deriv μ t + (deriv σ t / σ t) • (y - μ t) from funext fun y ↦ by simp]
  exact ((((hasFDerivAt_id x).sub_const (μ t)).const_smul (deriv σ t / σ t)).const_add
    (deriv μ t)).congr_fderiv (by ext y; simp)

/-- Divergence of `locationScaleVectorField μ σ t` on `EuclideanSpace ℝ ι`. -/
theorem euclideanDivergence_locationScaleVectorField {ι : Type*} [Fintype ι]
    (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanDivergence (locationScaleVectorField μ σ t) x =
      (Fintype.card ι : ℝ) * (deriv σ t / σ t) := by
  rw [euclideanDivergence_apply, (hasFDerivAt_locationScaleVectorField μ σ t x).fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ ι) ((deriv σ t / σ t) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace, smul_eq_mul, mul_comm]

/-- Pointwise continuity equation for any location–scale density path (`0 < σ t`). -/
theorem hasDerivAt_locationScalePDF_continuity {ι : Type*} [Fintype ι]
    {p₀ : EuclideanSpace ℝ ι → ℝ} {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hp₀ : DifferentiableAt ℝ p₀ ((σ t)⁻¹ • (x - μ t)))
    (hμ : DifferentiableAt ℝ μ t) (hσ : DifferentiableAt ℝ σ t) (hσ_pos : 0 < σ t) :
    HasDerivAt (fun s ↦ locationScalePDF p₀ (Fintype.card ι) (μ s) (σ s) x)
      (- euclideanDivergence (fun y ↦ locationScalePDF p₀ (Fintype.card ι) (μ t) (σ t) y •
        locationScaleVectorField μ σ t y) x) t := by
  set d : ℕ := Fintype.card ι; set z : EuclideanSpace ℝ ι := (σ t)⁻¹ • (x - μ t)
  have hσ_ne : σ t ≠ 0 := hσ_pos.ne'
  have hg : HasDerivAt (fun s ↦ (σ s)⁻¹ • (x - μ s))
      (-(σ t)⁻¹ • locationScaleVectorField μ σ t x) t := by
    refine ((hσ.hasDerivAt.inv hσ_ne).smul (hμ.hasDerivAt.const_sub x)).congr_deriv ?_
    rw [locationScaleVectorField_apply]
    ext i; simp only [Pi.inv_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    field_simp [hσ_ne]; ring
  have hgrad0 : HasFDerivAt p₀ (InnerProductSpace.toDual ℝ _ (gradient p₀ z)) z :=
    hp₀.hasGradientAt
  have hp_sp : HasFDerivAt (locationScalePDF p₀ d (μ t) (σ t))
      (InnerProductSpace.toDual ℝ _ (((σ t) ^ (-(d : ℝ)) * (σ t)⁻¹) • gradient p₀ z)) x := by
    rw [show locationScalePDF p₀ d (μ t) (σ t) = fun y ↦ (σ t) ^ (-(d : ℝ)) •
        p₀ ((σ t)⁻¹ • (y - μ t)) from funext fun y ↦ by simp [smul_eq_mul]]
    refine ((hgrad0.comp x (((hasFDerivAt_id x).sub_const (μ t)).const_smul (σ t)⁻¹)).const_smul
      ((σ t) ^ (-(d : ℝ)))).congr_fderiv ?_
    ext y; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_smul_right,
      smul_eq_mul]; ring
  rw [show (fun s ↦ locationScalePDF p₀ d (μ s) (σ s) x) =
      fun s ↦ (σ s) ^ (-(d : ℝ)) * p₀ ((σ s)⁻¹ • (x - μ s)) from funext fun s ↦ by simp]
  refine ((hσ.hasDerivAt.rpow_const (Or.inl hσ_ne)).mul (hgrad0.comp_hasDerivAt t hg)).congr_deriv
    ?_
  have hrpow : (σ t) ^ (-(d : ℝ) - 1) = (σ t) ^ (-(d : ℝ)) * (σ t)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hσ_pos, Real.rpow_neg_one]
  rw [euclideanDivergence_smul hp_sp.differentiableAt
      (hasFDerivAt_locationScaleVectorField μ σ t x).differentiableAt,
    euclideanDivergence_locationScaleVectorField μ σ t x, HasGradientAt.gradient hp_sp,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (gradient p₀ z), locationScalePDF_apply, hrpow]
  dsimp only [d, z, Function.comp_apply]; field_simp [hσ_ne]; ring

/-- Derivative form of the location–scale continuity equation. -/
theorem deriv_locationScalePDF_continuity {ι : Type*} [Fintype ι]
    {p₀ : EuclideanSpace ℝ ι → ℝ} {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hp₀ : DifferentiableAt ℝ p₀ ((σ t)⁻¹ • (x - μ t)))
    (hμ : DifferentiableAt ℝ μ t) (hσ : DifferentiableAt ℝ σ t) (hσ_pos : 0 < σ t) :
    deriv (fun s ↦ locationScalePDF p₀ (Fintype.card ι) (μ s) (σ s) x) t =
      - euclideanDivergence (fun y ↦ locationScalePDF p₀ (Fintype.card ι) (μ t) (σ t) y •
        locationScaleVectorField μ σ t y) x :=
  (hasDerivAt_locationScalePDF_continuity hp₀ hμ hσ hσ_pos).deriv

/-- Log-density evolution along `x_s = μ s + σ s • z` for `0 < p₀ z` and `0 < σ t`. -/
theorem hasDerivAt_log_locationScalePDF_along_flow {ι : Type*} [Fintype ι]
    {p₀ : EuclideanSpace ℝ ι → ℝ} (μ : ℝ → EuclideanSpace ℝ ι) {σ : ℝ → ℝ} {t : ℝ}
    {z : EuclideanSpace ℝ ι} (hσ : DifferentiableAt ℝ σ t) (hσ_pos : 0 < σ t) (hp₀ : 0 < p₀ z) :
    HasDerivAt
      (fun s ↦ Real.log (locationScalePDF p₀ (Fintype.card ι) (μ s) (σ s) (μ s + σ s • z)))
      (- euclideanDivergence (locationScaleVectorField μ σ t) (μ t + σ t • z)) t := by
  have hev : (fun s ↦
        Real.log (locationScalePDF p₀ (Fintype.card ι) (μ s) (σ s) (μ s + σ s • z))) =ᶠ[𝓝 t]
      fun s ↦ -(Fintype.card ι : ℝ) * Real.log (σ s) + Real.log (p₀ z) := by
    filter_upwards [hσ.continuousAt.tendsto.eventually (lt_mem_nhds hσ_pos)] with s hs
    rw [locationScalePDF_apply, add_sub_cancel_left, inv_smul_smul₀ hs.ne' z,
      Real.log_mul (Real.rpow_pos_of_pos hs _).ne' hp₀.ne', Real.log_rpow hs]
  refine (((hσ.hasDerivAt.log hσ_pos.ne').const_mul (-(Fintype.card ι : ℝ)) |>.add_const
    (Real.log (p₀ z))).congr_deriv ?_).congr_of_eventuallyEq hev
  rw [euclideanDivergence_locationScaleVectorField μ σ t]; ring

/-- Pushforward identity along `x ↦ μ t + (σ t / σ 0) • (x - μ 0)` for `σ 0 ≠ 0`. -/
theorem locationScaleMeasure_map_flow_eq {ι : Type*} [Finite ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ)
    (hσ₀ : σ 0 ≠ 0) (t : ℝ) :
    (locationScaleMeasure P₀ (μ 0) (σ 0)).map (fun x ↦ μ t + (σ t / σ 0) • (x - μ 0)) =
      locationScaleMeasure P₀ (μ t) (σ t) := by
  cases nonempty_fintype ι
  rw [locationScaleMeasure_def, locationScaleMeasure_def, Measure.map_map (by fun_prop)
    (measurable_locationScaleTransform (μ 0) (σ 0))]
  congr 1; funext z; simp [Function.comp_apply, add_sub_cancel_left, smul_smul, hσ₀]

/-- Pushforward of `P₀` by `affineFlow μ σ t` equals `locationScaleMeasure P₀ (μ t) (σ t)`. -/
theorem map_affineFlow_eq_locationScaleMeasure {ι : Type*}
    (P₀ : Measure (EuclideanSpace ℝ ι)) (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) (t : ℝ) :
    P₀.map (affineFlow μ σ t) = locationScaleMeasure P₀ (μ t) (σ t) ∧
      (μ 0 = 0 → σ 0 = 1 → (locationScaleMeasure P₀ (μ 0) (σ 0)).map (affineFlow μ σ t) =
        locationScaleMeasure P₀ (μ t) (σ t)) := by
  have h1 : P₀.map (affineFlow μ σ t) = locationScaleMeasure P₀ (μ t) (σ t) := by
    rw [locationScaleMeasure_def, show affineFlow μ σ t = locationScaleTransform (μ t) (σ t) from
      funext (affineFlow_eq_locationScaleTransform μ σ t)]
  exact ⟨h1, fun hμ₀ hσ₀ ↦ by rw [hμ₀, hσ₀, locationScaleMeasure_zero_one, h1]⟩

private lemma differentiableAt_norm_rpow {ι : Type*} [Fintype ι] {q : ℝ} (hq : 0 < q)
    {z : EuclideanSpace ℝ ι} (hz : z ≠ 0 ∨ 1 < q) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ q) z := by
  by_cases hz0 : z ≠ 0
  · rw [show (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ q) = fun w ↦ (‖w‖ ^ 2) ^ (q / 2) from
      funext fun w ↦ (Real.sq_rpow_div_two (norm_nonneg w) q).symm]
    exact ((Real.hasDerivAt_rpow_const (p := q / 2)
      (Or.inl (pow_ne_zero 2 (norm_pos_iff.mpr hz0).ne'))).comp_hasFDerivAt z
      (hasFDerivAt_id z).norm_sq).differentiableAt
  · push Not at hz0; subst hz0; have hsub : 0 < q - 1 := sub_pos.mpr (hz.resolve_left (by simp))
    refine HasFDerivAt.differentiableAt (f' := (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ)) ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
      (Real.rpow_pos_of_pos hc (q - 1)⁻¹)] with h hh
    simp only [zero_add, norm_zero, Real.zero_rpow hq.ne', sub_zero, zero_apply,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) q)]
    by_cases hh0 : h = 0
    · simp [hh0, Real.zero_rpow hq.ne']
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hrle : ‖h‖ ^ (q - 1) ≤ c :=
        (Real.rpow_le_rpow hpos.le (by simpa [Metric.mem_ball] using hh : ‖h‖ < _).le
          hsub.le).trans_eq (Real.rpow_inv_rpow hc.le hsub.ne')
      rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hpos.ne' (q - 1)]
      exact mul_le_mul_of_nonneg_right hrle hpos.le

/-- Differentiability of `expPowerPDFReal 0 1 q` at `z` whenever `0 < q` and `z ≠ 0 ∨ 1 < q`. -/
theorem differentiableAt_expPowerPDFReal_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 0 < q) {z : EuclideanSpace ℝ ι} (hz : z ≠ 0 ∨ 1 < q) :
    DifferentiableAt ℝ (expPowerPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) z := by
  have hr := differentiableAt_norm_rpow hq hz
  rw [show expPowerPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q =
      fun w ↦ expPowerNormConst (Fintype.card ι) q * Real.exp (- ‖w‖ ^ q / 2) from
      funext (expPowerPDFReal_zero_one hq)]; fun_prop

/-- Continuity equation specialized to `expPowerPDFReal (μ s) ((σ s ^ 2) • 1) q`. -/
theorem hasDerivAt_isoExpPowerPDF_continuity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 0 < q) {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ ι} (hμ : DifferentiableAt ℝ μ t) (hσ : DifferentiableAt ℝ σ t)
    (hσ_pos : 0 < σ t) (hx : x ≠ μ t ∨ 1 < q) :
    HasDerivAt (fun s ↦ expPowerPDFReal (μ s) (((σ s) ^ 2) • (1 : Matrix ι ι ℝ)) q x)
      (- euclideanDivergence (fun y ↦ expPowerPDFReal (μ t) (((σ t) ^ 2) • (1 : Matrix ι ι ℝ))
        q y • locationScaleVectorField μ σ t y) x) t := by
  let p₀ := expPowerPDFReal (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q
  have hpdf : ∀ {m : EuclideanSpace ℝ ι} {s : ℝ}, 0 < s → ∀ y : EuclideanSpace ℝ ι,
      expPowerPDFReal m ((s ^ 2) • (1 : Matrix ι ι ℝ)) q y =
        locationScalePDF p₀ (Fintype.card ι) m s y := fun {m s} hs y ↦ by
    rw [locationScalePDF_apply]; dsimp only [p₀]
    rw [expPowerPDFReal_zero_one hq, expPowerPDFReal_smul_one hq hs,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div]; ring
  have hz : (σ t)⁻¹ • (x - μ t) ≠ 0 ∨ 1 < q := hx.imp_left fun hne h0 ↦
    hne (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (inv_ne_zero hσ_pos.ne')))
  have hev : (fun s ↦ expPowerPDFReal (μ s) (((σ s) ^ 2) • (1 : Matrix ι ι ℝ)) q x) =ᶠ[𝓝 t]
      fun s ↦ locationScalePDF p₀ (Fintype.card ι) (μ s) (σ s) x := by
    filter_upwards [hσ.continuousAt.tendsto.eventually (lt_mem_nhds hσ_pos)] with s hs
      using hpdf hs x
  rw [show (fun y ↦ expPowerPDFReal (μ t) (((σ t) ^ 2) • (1 : Matrix ι ι ℝ)) q y •
        locationScaleVectorField μ σ t y) = fun y ↦ locationScalePDF p₀ (Fintype.card ι) (μ t)
          (σ t) y • locationScaleVectorField μ σ t y from funext fun y ↦ by rw [hpdf hσ_pos y]]
  exact (hasDerivAt_locationScalePDF_continuity
    (differentiableAt_expPowerPDFReal_zero_one hq hz) hμ hσ hσ_pos).congr_of_eventuallyEq hev

/-- Measure pushforward identities for `isoExpPowerMeasure` for all `0 < q`. -/
theorem isoExpPowerMeasure_map_flow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℝ} (hq : 0 < q) (μ : ℝ → EuclideanSpace ℝ ι) {σ : ℝ → ℝ} {t : ℝ}
    (hσ₀ : 0 < σ 0) (hσt : 0 < σ t) :
    (isoExpPowerMeasure (μ 0) (σ 0) q).map (fun x ↦ μ t + (σ t / σ 0) • (x - μ 0)) =
        isoExpPowerMeasure (μ t) (σ t) q ∧
      (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map (affineFlow μ σ t) =
        isoExpPowerMeasure (μ t) (σ t) q := by
  rw [← isoExpPowerMeasure_eq_locationScaleMeasure hq hσ₀ (μ 0),
    ← isoExpPowerMeasure_eq_locationScaleMeasure hq hσt (μ t)]
  exact ⟨locationScaleMeasure_map_flow_eq _ μ σ hσ₀.ne' t,
    (map_affineFlow_eq_locationScaleMeasure _ μ σ t).1⟩

/-! ### Existence and Uniqueness of the Affine Flow -/

private lemma hasDerivAt_general_flow {ι : Type*} [Finite ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {t : ℝ} (hμ : DifferentiableAt ℝ μ t)
    (hσ : DifferentiableAt ℝ σ t) (hσ0 : σ 0 ≠ 0) (hσt : σ t ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ μ s + (σ s / σ 0) • (x - μ 0))
      (locationScaleVectorField μ σ t (μ t + (σ t / σ 0) • (x - μ 0))) t := by
  cases nonempty_fintype ι
  refine (hμ.hasDerivAt.add ((hσ.hasDerivAt.div_const (σ 0)).smul_const (x - μ 0))).congr_deriv ?_
  simp only [locationScaleVectorField_apply, add_sub_cancel_left, smul_smul]
  congr 2; field_simp [hσt, hσ0]

private lemma rescaled_sub_algebra {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ)
    {s : ℝ} (hσs : σ s ≠ 0) (y : EuclideanSpace ℝ ι) :
    σ⁻¹ s • (locationScaleVectorField μ σ s y - deriv μ s) +
      (-deriv σ s / σ s ^ 2) • (y - μ s) = 0 := by
  rw [locationScaleVectorField_apply, add_sub_cancel_left]
  ext i; simp only [Pi.inv_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp [hσs]; ring

/-- General ODE existence and uniqueness on `Set.Icc 0 T` (`0 ≤ T`). -/
theorem affineFlow_unique_general_iff {ι : Type*} [Finite ι] {T : ℝ} (hT : 0 ≤ T)
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} (hμ : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ μ t)
    (hσ : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ σ t) (hσ_pos : ∀ t ∈ Icc 0 T, 0 < σ t)
    (φ : ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (φ 0 = x ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt φ (locationScaleVectorField μ σ t (φ t)) (Icc 0 T) t) ↔
      ∀ t ∈ Icc 0 T, φ t = μ t + (σ t / σ 0) • (x - μ 0) := by
  cases nonempty_fintype ι
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT
  have hσ0_ne : σ 0 ≠ 0 := (hσ_pos 0 h0_mem).ne'
  refine ⟨fun ⟨hφ0, hode⟩ t ht ↦ ?_, fun hφ ↦ ⟨?_, fun t ht ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have ht0 : t = 0 := by simpa using ht
      subst ht0; rw [hφ0, div_self hσ0_ne, one_smul, add_sub_cancel]
    · let w : ℝ → EuclideanSpace ℝ ι := fun s ↦ (σ s)⁻¹ • (φ s - μ s)
      have hw : ∀ s ∈ Icc 0 T, HasDerivWithinAt w 0 (Icc 0 T) s := fun s hs ↦
        ((((hσ s hs).hasDerivAt.inv (hσ_pos s hs).ne').hasDerivWithinAt).smul
          ((hode s hs).fun_sub (hμ s hs).hasDerivAt.hasDerivWithinAt)).congr_deriv
          (rescaled_sub_algebra μ σ (hσ_pos s hs).ne' (φ s))
      have hw_fd : ∀ s ∈ Icc 0 T, fderivWithin ℝ w (Icc 0 T) s = 0 := fun s hs ↦ by
        rw [(hw s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos s hs)]; ext r; simp
      have hsc := congrArg (σ t • ·) (Convex.is_const_of_fderivWithin_eq_zero (convex_Icc 0 T)
        (fun s hs ↦ (hw s hs).differentiableWithinAt) hw_fd ht h0_mem)
      simp only [w, hφ0, smul_inv_smul₀ (hσ_pos t ht).ne', smul_smul, ← div_eq_mul_inv] at hsc
      exact eq_add_of_sub_eq' hsc
  · rw [hφ 0 h0_mem, div_self hσ0_ne, one_smul, add_sub_cancel]
  · have hψ := (hasDerivAt_general_flow (hμ t ht) (hσ t ht) hσ0_ne (hσ_pos t ht).ne'
      x).hasDerivWithinAt (s := Icc 0 T)
    rw [← hφ t ht] at hψ; exact hψ.congr (fun s hs ↦ hφ s hs) (hφ t ht)

/-- Global ODE existence and uniqueness on `ℝ`. -/
theorem affineFlow_unique_global_iff {ι : Type*} [Finite ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} (hμ : Differentiable ℝ μ) (hσ : Differentiable ℝ σ)
    (hσ_pos : ∀ t, 0 < σ t) (φ : ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (Differentiable ℝ φ ∧ φ 0 = x ∧ ∀ t, deriv φ t = locationScaleVectorField μ σ t (φ t)) ↔
      ∀ t, φ t = μ t + (σ t / σ 0) • (x - μ 0) := by
  cases nonempty_fintype ι; have hσ0_ne : σ 0 ≠ 0 := (hσ_pos 0).ne'
  refine ⟨fun ⟨hφ_diff, hφ0, hode⟩ t ↦ ?_, fun hφ ↦ ?_⟩
  · let w : ℝ → EuclideanSpace ℝ ι := fun s ↦ (σ s)⁻¹ • (φ s - μ s)
    have hw : ∀ s, HasDerivAt w 0 s := fun s ↦
      (((hσ s).hasDerivAt.inv (hσ_pos s).ne').smul
        (((hφ_diff s).hasDerivAt.fun_sub (hμ s).hasDerivAt).congr_deriv (by rw [hode s]))
        |>.congr_deriv (rescaled_sub_algebra μ σ (hσ_pos s).ne' (φ s)))
    have hsc := congrArg (σ t • ·) (is_const_of_deriv_eq_zero
      (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0)
    simp only [w, hφ0, smul_inv_smul₀ (hσ_pos t).ne', smul_smul, ← div_eq_mul_inv] at hsc
    exact eq_add_of_sub_eq' hsc
  · rw [funext hφ]
    have hd := fun t ↦ hasDerivAt_general_flow (hμ t) (hσ t) hσ0_ne (hσ_pos t).ne' x
    exact ⟨fun t ↦ (hd t).differentiableAt,
      by dsimp only; rw [div_self hσ0_ne, one_smul, add_sub_cancel], fun t ↦ (hd t).deriv⟩

/-- Standard flow-matching ODE characterization on `Set.Icc 0 1` under `μ 0 = 0` and `σ 0 = 1`. -/
theorem affineFlow_unique_iff {ι : Type*} [Finite ι] {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ}
    (hμ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ μ t)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ σ t)
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t) (hμ₀ : μ 0 = 0) (hσ₀ : σ 0 = 1)
    (φ : ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (φ 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (locationScaleVectorField μ σ t (φ t)) (Icc 0 1) t) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, φ t = affineFlow μ σ t x := by
  rw [affineFlow_unique_general_iff zero_le_one hμ hσ hσ_pos φ x]
  exact forall₂_congr fun t _ ↦ by rw [hμ₀, hσ₀, div_one, sub_zero, affineFlow_apply]

/-! ### Minimal Euclidean Flow Energy -/

private lemma ae_mem_Ioo_Icc : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with t ht ht_mem using ht.mpr ht_mem

/-- Instantaneous Euclidean velocity moment identity for a centered `L²` base measure `P₀`. -/
theorem integral_norm_locationScaleVectorField_sq {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0)
    (hL2 : MemLp id 2 P₀) (μ : ℝ → EuclideanSpace ℝ ι) {σ : ℝ → ℝ} {t : ℝ} (hσ : 0 < σ t) :
    ∫ x, ‖locationScaleVectorField μ σ t x‖ ^ 2 ∂(locationScaleMeasure P₀ (μ t) (σ t)) =
      ‖deriv μ t‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * (deriv σ t) ^ 2 := by
  have hcont : Continuous (fun x ↦ ‖locationScaleVectorField μ σ t x‖ ^ 2) := by
    rw [show (fun x ↦ ‖locationScaleVectorField μ σ t x‖ ^ 2) =
        fun x ↦ ‖deriv μ t + (deriv σ t / σ t) • (x - μ t)‖ ^ 2 from funext fun x ↦ by simp]
    fun_prop
  rw [locationScaleMeasure_def, integral_map
    (measurable_locationScaleTransform (μ t) (σ t)).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [show ∀ z : EuclideanSpace ℝ ι,
      ‖locationScaleVectorField μ σ t (locationScaleTransform (μ t) (σ t) z)‖ ^ 2 =
        (‖deriv μ t‖ ^ 2 + 2 * deriv σ t * ⟪deriv μ t, z⟫) + (deriv σ t) ^ 2 * ‖z‖ ^ 2 from
    fun z ↦ by
      rw [locationScaleTransform_apply, locationScaleVectorField_apply, add_sub_cancel_left,
        smul_smul, div_mul_cancel₀ _ hσ.ne', norm_add_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
  have hint_id : Integrable (fun z : EuclideanSpace ℝ ι ↦ z) P₀ := hL2.integrable one_le_two
  have hint_in : Integrable (fun z : EuclideanSpace ℝ ι ↦ ⟪deriv μ t, z⟫) P₀ :=
    (innerSL ℝ (deriv μ t)).integrable_comp hint_id
  have hint1 : Integrable (fun z ↦ ‖deriv μ t‖ ^ 2 + 2 * deriv σ t * ⟪deriv μ t, z⟫) P₀ :=
    (integrable_const _).add (hint_in.const_mul _)
  have hint2 : Integrable (fun z ↦ (deriv σ t) ^ 2 * ‖z‖ ^ 2) P₀ :=
    (hL2.integrable_norm_pow two_ne_zero).const_mul _
  rw [integral_add hint1 hint2, integral_add (integrable_const _) (hint_in.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  have hzero : ∫ z : EuclideanSpace ℝ ι, ⟪deriv μ t, z⟫ ∂P₀ = 0 := by
    change ∫ z, (innerSL ℝ (deriv μ t)) z ∂P₀ = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hint_id, hmean, map_zero]
  rw [hzero]; ring

private lemma integral_norm_deriv_sq_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1)) :
    (∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2) = ‖f 1 - f 0‖ ^ 2 +
        ∫ t in Icc (0 : ℝ) 1, ‖derivWithin f (Icc (0 : ℝ) 1) t - (f 1 - f 0)‖ ^ 2 ∧
      IntegrableOn (fun t ↦ ‖deriv f t‖ ^ 2) (Icc (0 : ℝ) 1) volume ∧
      ((∫ t in Icc (0 : ℝ) 1, ‖derivWithin f (Icc (0 : ℝ) 1) t - (f 1 - f 0)‖ ^ 2 = 0) ↔
        ∀ t ∈ Icc (0 : ℝ) 1, f t = (1 - t) • f 0 + t • f 1) := by
  set u := derivWithin f (Icc (0 : ℝ) 1); set Δ := f 1 - f 0
  have hderiv_ae : deriv f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u :=
    ae_mem_Ioo_Icc.mono fun t ht ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) volume := hu_cont.integrableOn_Icc
  have hftc : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, deriv f s = f t - f 0 := fun t ht ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hf.continuousOn.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦
        ((hf.contDiffAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))).differentiableAt
          one_ne_zero).hasDerivAt) ?_
    refine IntegrableOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
    exact (hu_int.congr_fun_ae hderiv_ae.symm).mono_set (Icc_subset_Icc_right ht.2)
  have hint_u : ∫ t in Icc (0 : ℝ) 1, u t = Δ := by
    rw [← integral_congr_ae hderiv_ae, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]; exact hftc 1 (right_mem_Icc.mpr zero_le_one)
  have hsq_ae : (fun t ↦ ‖deriv f t‖ ^ 2) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun t ↦ ‖u t‖ ^ 2 :=
    hderiv_ae.mono fun t ht ↦ by dsimp only; rw [ht]
  have hg_int : IntegrableOn (fun t ↦ u t - Δ) (Icc (0 : ℝ) 1) volume :=
    (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have hg_sq_int : IntegrableOn (fun t ↦ ‖u t - Δ‖ ^ 2) (Icc (0 : ℝ) 1) volume :=
    (by fun_prop : ContinuousOn _ _).integrableOn_Icc
  have hvol1 : volume.real (Icc (0 : ℝ) 1) = 1 := by simp [Measure.real]
  have hg0 : ∫ t in Icc (0 : ℝ) 1, (u t - Δ) = 0 := by
    rw [integral_sub hu_int ((by fun_prop : ContinuousOn _ _).integrableOn_Icc),
      hint_u, setIntegral_const, hvol1, one_smul, sub_self]
  have hinner_zero : ∫ t in Icc (0 : ℝ) 1, 2 * ⟪Δ, u t - Δ⟫ = 0 := by
    rw [integral_const_mul, show (∫ t in Icc (0 : ℝ) 1, ⟪Δ, u t - Δ⟫) =
        ∫ t in Icc (0 : ℝ) 1, (innerSL ℝ Δ) (u t - Δ) from rfl,
      ContinuousLinearMap.integral_comp_comm _ hg_int, hg0, map_zero, mul_zero]
  have hdecomp : (∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2) =
      ‖Δ‖ ^ 2 + ∫ t in Icc (0 : ℝ) 1, ‖u t - Δ‖ ^ 2 := by
    rw [integral_congr_ae hsq_ae]
    simp_rw [show ∀ t, ‖u t‖ ^ 2 = (‖Δ‖ ^ 2 + 2 * ⟪Δ, u t - Δ⟫) + ‖u t - Δ‖ ^ 2 from fun t ↦ by
      conv_lhs => rw [show u t = Δ + (u t - Δ) by abel]
      rw [norm_add_sq_real]]
    rw [integral_add ((by fun_prop : ContinuousOn _ _).integrableOn_Icc) hg_sq_int,
      integral_add ((by fun_prop : ContinuousOn _ _).integrableOn_Icc)
        ((by fun_prop : ContinuousOn _ _).integrableOn_Icc),
      setIntegral_const, hvol1, one_smul, hinner_zero, add_zero]
  refine ⟨hdecomp,
    ((by fun_prop : ContinuousOn (fun t ↦ ‖u t‖ ^ 2) _).integrableOn_Icc).congr_fun_ae
      hsq_ae.symm, ⟨fun h0 t ht ↦ ?_, fun hlin ↦ ?_⟩⟩
  · have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hg_sq_int).mp h0
    have hd_ae : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) 1 → deriv f s = Δ := by
      rw [← ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hderiv_ae, hae0] with s hs1 hs2
      exact hs1.trans (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs2)))
    have hsub : f t - f 0 = t • Δ := by
      rw [← hftc t ht]
      have hae_sub : ∀ᵐ s ∂volume, s ∈ uIoc 0 t → deriv f s = Δ := by
        filter_upwards [hd_ae] with s hs hs_mem
        rw [uIoc_of_le ht.1] at hs_mem; exact hs ⟨hs_mem.1.le, hs_mem.2.trans ht.2⟩
      rw [intervalIntegral.integral_congr_ae hae_sub, intervalIntegral.integral_const, sub_zero]
    rw [eq_add_of_sub_eq' hsub]; dsimp only [Δ]; module
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_Ioo_Icc, hderiv_ae] with t ht hdu
    have hev : f =ᶠ[𝓝 t] fun s ↦ (1 - s) • f 0 + s • f 1 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using hlin s hs
    have hd_lin : HasDerivAt (fun s : ℝ ↦ (1 - s) • f 0 + s • f 1) Δ t :=
      ((((hasDerivAt_id t).const_sub 1).smul_const (f 0)).fun_add
        ((hasDerivAt_id t).smul_const (f 1))).congr_deriv (by dsimp only [Δ]; module)
    change ‖u t - Δ‖ ^ 2 = 0
    rw [← hdu, hev.deriv_eq, hd_lin.deriv, sub_self, norm_zero, sq, mul_zero]

private lemma locationScale_euclideanFlowEnergy_decomp {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀]
    (hmean : ∫ z, z ∂P₀ = 0) (hL2 : MemLp id 2 P₀) {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ}
    (hμ : ContDiffOn ℝ 1 μ (Icc (0 : ℝ) 1)) (hσ : ContDiffOn ℝ 1 σ (Icc (0 : ℝ) 1))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t) :
    euclideanFlowEnergy (fun t ↦ locationScaleMeasure P₀ (μ t) (σ t))
        (locationScaleVectorField μ σ) =
      ‖μ 1 - μ 0‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * |σ 1 - σ 0| ^ 2 +
        (∫ t in Icc (0 : ℝ) 1, ‖derivWithin μ (Icc (0 : ℝ) 1) t - (μ 1 - μ 0)‖ ^ 2) +
        (∫ z, ‖z‖ ^ 2 ∂P₀) *
          (∫ t in Icc (0 : ℝ) 1, ‖derivWithin σ (Icc (0 : ℝ) 1) t - (σ 1 - σ 0)‖ ^ 2) := by
  obtain ⟨hμ_eq, hμ_int, _⟩ := integral_norm_deriv_sq_decomp hμ
  obtain ⟨hσ_eq, hσ_int, _⟩ := integral_norm_deriv_sq_decomp hσ
  rw [euclideanFlowEnergy_apply, setIntegral_congr_fun measurableSet_Icc fun t ht ↦
    integral_norm_locationScaleVectorField_sq P₀ hmean hL2 μ (hσ_pos t ht)]
  have hσ_sq_int : IntegrableOn (fun t ↦ (deriv σ t) ^ 2) (Icc (0 : ℝ) 1) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hσ_int
  rw [integral_add hμ_int (hσ_sq_int.const_mul _), integral_const_mul, hμ_eq,
    show (∫ t in Icc (0 : ℝ) 1, (deriv σ t) ^ 2) = |σ 1 - σ 0| ^ 2 +
      ∫ t in Icc (0 : ℝ) 1, ‖derivWithin σ (Icc (0 : ℝ) 1) t - (σ 1 - σ 0)‖ ^ 2 by
      simpa [Real.norm_eq_abs] using hσ_eq]; ring

private lemma otInterpolant_deriv_and_pos {ι : Type*} [Finite ι]
    (μ₀ μ₁ : EuclideanSpace ℝ ι) (σ₀ σ₁ : ℝ) :
    (∀ t, deriv (otInterpolantLoc μ₀ μ₁) t = μ₁ - μ₀) ∧
      (∀ t, deriv (otInterpolantScale σ₀ σ₁) t = σ₁ - σ₀) ∧
      (0 < σ₀ → 0 < σ₁ → ∀ t ∈ Icc (0 : ℝ) 1, 0 < otInterpolantScale σ₀ σ₁ t) := by
  cases nonempty_fintype ι
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun hσ₀ hσ₁ t ht ↦ ?_⟩
  · rw [otInterpolantLoc_def]
    exact (((((hasDerivAt_id t).const_sub 1).smul_const μ₀).fun_add
      ((hasDerivAt_id t).smul_const μ₁)).congr_deriv (by ext i; simp; ring)).deriv
  · rw [otInterpolantScale_def]
    exact (((((hasDerivAt_id t).const_sub 1).mul_const σ₀).fun_add
      ((hasDerivAt_id t).mul_const σ₁)).congr_deriv (by ring)).deriv
  · rw [otInterpolantScale_apply]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa using hσ₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hσ₀.le) (mul_pos ht0 hσ₁)

/-- Exact Euclidean flow energy of `(otInterpolantLoc μ₀ μ₁, otInterpolantScale σ₀ σ₁)`. -/
theorem euclideanFlowEnergy_otInterpolant {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0)
    (hL2 : MemLp id 2 P₀) (μ₀ μ₁ : EuclideanSpace ℝ ι) {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    euclideanFlowEnergy
      (fun t ↦ locationScaleMeasure P₀ (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t))
      (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) =
      ‖μ₁ - μ₀‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * |σ₁ - σ₀| ^ 2 := by
  obtain ⟨hdμ, hdσ, hpos⟩ := otInterpolant_deriv_and_pos μ₀ μ₁ σ₀ σ₁
  have hcongr : EqOn (fun t ↦ ∫ x,
        ‖locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁) t x‖ ^ 2
          ∂(locationScaleMeasure P₀ (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t)))
      (fun _ ↦ ‖μ₁ - μ₀‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * |σ₁ - σ₀| ^ 2) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ by
      dsimp only; rw [integral_norm_locationScaleVectorField_sq P₀ hmean hL2 _
        (hpos hσ₀ hσ₁ t ht), hdμ, hdσ, sq_abs]
  rw [euclideanFlowEnergy_apply, setIntegral_congr_fun measurableSet_Icc hcongr,
    setIntegral_const, show volume.real (Icc (0 : ℝ) 1) = 1 by simp [Measure.real], one_smul]

/-- Variational lower bound for the Euclidean kinetic flow energy over `C¹` paths on `[0, 1]`. -/
theorem locationScale_euclideanFlowEnergy_min {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0)
    (hL2 : MemLp id 2 P₀) {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ}
    {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ} (hμ : ContDiffOn ℝ 1 μ (Icc (0 : ℝ) 1))
    (hσ : ContDiffOn ℝ 1 σ (Icc (0 : ℝ) 1)) (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (hμ0 : μ 0 = μ₀) (hμ1 : μ 1 = μ₁) (hσ0 : σ 0 = σ₀) (hσ1 : σ 1 = σ₁) :
    ‖μ₁ - μ₀‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * |σ₁ - σ₀| ^ 2 ≤
      euclideanFlowEnergy (fun t ↦ locationScaleMeasure P₀ (μ t) (σ t))
        (locationScaleVectorField μ σ) := by
  subst hμ0; subst hμ1; subst hσ0; subst hσ1
  rw [locationScale_euclideanFlowEnergy_decomp P₀ hmean hL2 hμ hσ hσ_pos]
  have hm2_nn : 0 ≤ ∫ z, ‖z‖ ^ 2 ∂P₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hrμ_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖derivWithin μ (Icc (0 : ℝ) 1) t - (μ 1 - μ 0)‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hrσ_nn : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
      ‖derivWithin σ (Icc (0 : ℝ) 1) t - (σ 1 - σ 0)‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [mul_nonneg hm2_nn hrσ_nn]

/-- Equality characterization in the Euclidean kinetic energy bound for nondegenerate `P₀`. -/
theorem locationScale_euclideanFlowEnergy_eq_min_iff {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0)
    (hL2 : MemLp id 2 P₀) (hm2_pos : 0 < ∫ z, ‖z‖ ^ 2 ∂P₀)
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμ : ContDiffOn ℝ 1 μ (Icc (0 : ℝ) 1)) (hσ : ContDiffOn ℝ 1 σ (Icc (0 : ℝ) 1))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (hμ0 : μ 0 = μ₀) (hμ1 : μ 1 = μ₁) (hσ0 : σ 0 = σ₀) (hσ1 : σ 1 = σ₁) :
    euclideanFlowEnergy (fun t ↦ locationScaleMeasure P₀ (μ t) (σ t))
        (locationScaleVectorField μ σ) =
      ‖μ₁ - μ₀‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) * |σ₁ - σ₀| ^ 2 ↔
      ∀ t ∈ Icc (0 : ℝ) 1,
        μ t = otInterpolantLoc μ₀ μ₁ t ∧ σ t = otInterpolantScale σ₀ σ₁ t := by
  subst hμ0; subst hμ1; subst hσ0; subst hσ1
  obtain ⟨_, _, hμ_iff⟩ := integral_norm_deriv_sq_decomp hμ
  obtain ⟨_, _, hσ_iff⟩ := integral_norm_deriv_sq_decomp hσ
  rw [locationScale_euclideanFlowEnergy_decomp P₀ hmean hL2 hμ hσ hσ_pos]
  set rμ := ∫ t in Icc (0 : ℝ) 1, ‖derivWithin μ (Icc (0 : ℝ) 1) t - (μ 1 - μ 0)‖ ^ 2
  set rσ := ∫ t in Icc (0 : ℝ) 1, ‖derivWithin σ (Icc (0 : ℝ) 1) t - (σ 1 - σ 0)‖ ^ 2
  have hrμ_nn : 0 ≤ rμ := integral_nonneg fun _ ↦ sq_nonneg _
  have hrσ_nn : 0 ≤ rσ := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨fun heq ↦ ?_, fun hpath ↦ ?_⟩
  · have hrμ0 : rμ = 0 := by nlinarith [mul_nonneg hm2_pos.le hrσ_nn]
    have hrσ0 : rσ = 0 :=
      (mul_eq_zero.mp (by linarith : (∫ z, ‖z‖ ^ 2 ∂P₀) * rσ = 0)).resolve_left hm2_pos.ne'
    exact fun t ht ↦ ⟨by simpa [otInterpolantLoc_apply] using hμ_iff.mp hrμ0 t ht,
      by simpa [otInterpolantScale_apply, smul_eq_mul] using hσ_iff.mp hrσ0 t ht⟩
  · rw [hμ_iff.mpr fun t ht ↦ by simpa [otInterpolantLoc_apply] using (hpath t ht).1,
      hσ_iff.mpr fun t ht ↦ by simpa [otInterpolantScale_apply, smul_eq_mul] using (hpath t ht).2]
    ring

private lemma isoExpPower_base_moments_and_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ℝ} (hq : 0 < q) :
    let P₀ := expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q
    IsProbabilityMeasure P₀ ∧ (∫ z, z ∂P₀ = 0) ∧ MemLp id 2 P₀ ∧
      (∫ z, ‖z‖ ^ 2 ∂P₀ = (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q) ∧
      (0 < ∫ z, ‖z‖ ^ 2 ∂P₀) ∧
      ∀ (μ : ℝ → EuclideanSpace ℝ ι) {σ : ℝ → ℝ},
        (∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), 0 < σ t) → ∀ v,
        euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (μ t) (σ t) q) v =
          euclideanFlowEnergy (fun t ↦ locationScaleMeasure P₀ (μ t) (σ t)) v := by
  intro P₀
  have hm2 : ∫ z, ‖z‖ ^ 2 ∂P₀ = (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q := by
    simpa [P₀] using
      integral_norm_sub_sq_isoExpPowerMeasure hq zero_lt_one (0 : EuclideanSpace ℝ ι)
  refine ⟨isProbabilityMeasure_expPowerMeasure hq Matrix.PosDef.one 0,
    integral_id_expPowerMeasure_zero_one q, memLp_id_expPowerMeasure_zero_one hq, hm2,
    hm2 ▸ mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (expPowerVarScale_pos Fintype.card_pos hq),
    fun μ σ hσ v ↦ ?_⟩
  rw [euclideanFlowEnergy_apply, euclideanFlowEnergy_apply]
  exact integral_congr_ae (hσ.mono fun t ht ↦ by
    dsimp only [P₀]; rw [← isoExpPowerMeasure_eq_locationScaleMeasure hq ht (μ t)])

/-- Repaired Euclidean minimal flow energy for `isoExpPowerMeasure (μ t) (σ t) q` (`0 < q`). -/
theorem isoExpPower_minEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℝ}
    (hq : 0 < q) {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {μ₀ μ₁ : EuclideanSpace ℝ ι}
    {σ₀ σ₁ : ℝ} (hμ : ContDiffOn ℝ 1 μ (Icc (0 : ℝ) 1)) (hσ : ContDiffOn ℝ 1 σ (Icc (0 : ℝ) 1))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (hμ0 : μ 0 = μ₀) (hμ1 : μ 1 = μ₁) (hσ0 : σ 0 = σ₀) (hσ1 : σ 1 = σ₁) :
    let e_min := ‖μ₁ - μ₀‖ ^ 2 +
      (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * |σ₁ - σ₀| ^ 2
    e_min ≤ euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (μ t) (σ t) q)
        (locationScaleVectorField μ σ) ∧
      euclideanFlowEnergy
        (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) q)
        (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) = e_min ∧
      (euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (μ t) (σ t) q)
          (locationScaleVectorField μ σ) = e_min ↔
        ∀ t ∈ Icc (0 : ℝ) 1,
          μ t = otInterpolantLoc μ₀ μ₁ t ∧ σ t = otInterpolantScale σ₀ σ₁ t) := by
  intro e_min
  obtain ⟨hprob, hmean, hL2, hm2, hm2_pos, heng⟩ :=
    isoExpPower_base_moments_and_energy (ι := ι) hq
  have hσ0_pos : 0 < σ₀ := hσ0 ▸ hσ_pos 0 (left_mem_Icc.mpr zero_le_one)
  have hσ1_pos : 0 < σ₁ := hσ1 ▸ hσ_pos 1 (right_mem_Icc.mpr zero_le_one)
  obtain ⟨_, _, hot_pos⟩ := otInterpolant_deriv_and_pos μ₀ μ₁ σ₀ σ₁
  rw [heng μ ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hσ_pos)),
    heng _ ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (hot_pos hσ0_pos hσ1_pos))),
    show e_min = ‖μ₁ - μ₀‖ ^ 2 + (∫ z, ‖z‖ ^ 2
      ∂expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) * |σ₁ - σ₀| ^ 2 by
      dsimp only [e_min]; rw [hm2]]
  exact ⟨locationScale_euclideanFlowEnergy_min _ hmean hL2 hμ hσ hσ_pos hμ0 hμ1 hσ0 hσ1,
    euclideanFlowEnergy_otInterpolant _ hmean hL2 μ₀ μ₁ hσ0_pos hσ1_pos,
    locationScale_euclideanFlowEnergy_eq_min_iff _ hmean hL2 hm2_pos hμ hσ hσ_pos hμ0 hμ1 hσ0 hσ1⟩

/-- Gaussian (`q = 2`) specialization of `isoExpPower_minEnergy`. -/
theorem isoExpPower_two_minEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : ℝ → EuclideanSpace ℝ ι} {σ : ℝ → ℝ} {μ₀ μ₁ : EuclideanSpace ℝ ι} {σ₀ σ₁ : ℝ}
    (hμ : ContDiffOn ℝ 1 μ (Icc (0 : ℝ) 1)) (hσ : ContDiffOn ℝ 1 σ (Icc (0 : ℝ) 1))
    (hσ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ t)
    (hμ0 : μ 0 = μ₀) (hμ1 : μ 1 = μ₁) (hσ0 : σ 0 = σ₀) (hσ1 : σ 1 = σ₁) :
    ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card ι : ℝ) * |σ₁ - σ₀| ^ 2 ≤
        euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (μ t) (σ t) 2)
          (locationScaleVectorField μ σ) ∧
      euclideanFlowEnergy
          (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) 2)
          (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) =
        ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card ι : ℝ) * |σ₁ - σ₀| ^ 2 := by
  have h := isoExpPower_minEnergy (q := 2) zero_lt_two hμ hσ hσ_pos hμ0 hμ1 hσ0 hσ1
  rw [expPowerVarScale_two Fintype.card_pos, mul_one] at h; exact ⟨h.1, h.2.1⟩

/-- Concrete `d = 1, q = 1` specialization showing that the minimal Euclidean kinetic flow energy
of `isoExpPowerMeasure` between `(0, 1)` and `(0, 1 / 2)` equals `2`, strictly exceeding the
unscaled Gaussian value `‖μ₁ - μ₀‖ ^ 2 + d * |σ₁ - σ₀| ^ 2 = 1 / 4`. -/
theorem isoExpPower_minEnergy_counterexample_q_one :
    let μ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let μ₁ : EuclideanSpace ℝ (Fin 1) := 0
    let σ₀ : ℝ := 1
    let σ₁ : ℝ := 1 / 2
    euclideanFlowEnergy
        (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) 1)
        (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) = 2 ∧
      ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card (Fin 1) : ℝ) * |σ₁ - σ₀| ^ 2 = 1 / 4 ∧
      euclideanFlowEnergy
          (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) 1)
          (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) ≠
        ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card (Fin 1) : ℝ) * |σ₁ - σ₀| ^ 2 := by
  intro μ₀ μ₁ σ₀ σ₁
  have hμ_cd : ContDiffOn ℝ 1 (otInterpolantLoc μ₀ μ₁) (Icc (0 : ℝ) 1) := by
    rw [otInterpolantLoc_def]; fun_prop
  have hσ_cd : ContDiffOn ℝ 1 (otInterpolantScale σ₀ σ₁) (Icc (0 : ℝ) 1) := by
    rw [otInterpolantScale_def]; fun_prop
  obtain ⟨_, _, hot_pos⟩ := otInterpolant_deriv_and_pos μ₀ μ₁ σ₀ σ₁
  have hmin := (isoExpPower_minEnergy (ι := Fin 1) (q := 1) (μ₀ := μ₀) (μ₁ := μ₁)
    (σ₀ := σ₀) (σ₁ := σ₁) zero_lt_one hμ_cd hσ_cd (hot_pos zero_lt_one (by norm_num))
    (by simp) (by simp) (by simp) (by simp)).2.1
  have he1 : euclideanFlowEnergy
      (fun t ↦ isoExpPowerMeasure (otInterpolantLoc μ₀ μ₁ t) (otInterpolantScale σ₀ σ₁ t) 1)
      (locationScaleVectorField (otInterpolantLoc μ₀ μ₁) (otInterpolantScale σ₀ σ₁)) = 2 := by
    rw [hmin]; simp only [μ₀, μ₁, σ₀, σ₁, sub_self, norm_zero, Fintype.card_fin,
      expPowerVarScale_one_one, sq_abs]; norm_num
  have he2 : ‖μ₁ - μ₀‖ ^ 2 + (Fintype.card (Fin 1) : ℝ) * |σ₁ - σ₀| ^ 2 = 1 / 4 := by
    simp only [μ₀, μ₁, σ₀, σ₁, sub_self, norm_zero, Fintype.card_fin, sq_abs]; norm_num
  exact ⟨he1, he2, by rw [he1, he2]; norm_num⟩

/-- Conditional flow formula along `(otInterpolantLoc 0 x₁, otInterpolantScale 1 σ_min)`. -/
theorem otConditionalFlow_apply {ι : Type*} (x₁ : EuclideanSpace ℝ ι) (σ_min t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    affineFlow (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) t x =
      (1 - (1 - σ_min) * t) • x + t • x₁ := by
  ext i; simp only [affineFlow_apply, otInterpolantLoc_apply, otInterpolantScale_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring

/-- Time derivative and velocity field of the optimal-transport conditional flow. -/
theorem hasDerivAt_otConditionalFlow {ι : Type*} [Finite ι] (x₁ : EuclideanSpace ℝ ι)
    (σ_min t : ℝ) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ affineFlow (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) s x)
        (x₁ - (1 - σ_min) • x) t ∧
      (1 - (1 - σ_min) * t ≠ 0 →
        locationScaleVectorField (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) t x =
          (1 - (1 - σ_min) * t)⁻¹ • (x₁ - (1 - σ_min) • x)) := by
  cases nonempty_fintype ι
  obtain ⟨hdμ, hdσ, _⟩ := otInterpolant_deriv_and_pos (0 : EuclideanSpace ℝ ι) x₁ 1 σ_min
  refine ⟨?_, fun hne ↦ ?_⟩
  · rw [show (fun s ↦ affineFlow (otInterpolantLoc 0 x₁) (otInterpolantScale 1 σ_min) s x) =
        fun s ↦ (1 - (1 - σ_min) * s) • x + s • x₁ from
        funext fun s ↦ otConditionalFlow_apply x₁ σ_min s x]
    exact (((((hasDerivAt_id t).const_mul (1 - σ_min)).const_sub 1).smul_const x).fun_add
      ((hasDerivAt_id t).smul_const x₁)).congr_deriv (by ext i; simp; ring)
  · rw [locationScaleVectorField_apply, show deriv (otInterpolantLoc 0 x₁) t = x₁ by
      simpa using hdμ t, hdσ t, otInterpolantLoc_apply, otInterpolantScale_apply]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    rw [show (1 - t) * 1 + t * σ_min = 1 - (1 - σ_min) * t by ring]; field_simp [hne]; ring

/-! ### Nonlinear Sinusoidal Interpolant -/

/-- Positivity of `sinusoidalScale t = cos(π * t / 2)` for `t ∈ Set.Ico 0 1`. -/
theorem sinusoidalScale_pos_of_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < sinusoidalScale t := by
  rw [sinusoidalScale_apply]; refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · linarith [div_nonneg (mul_nonneg Real.pi_pos.le ht.1) zero_le_two, Real.pi_pos]
  · exact (div_lt_div_iff_of_pos_right zero_lt_two).mpr
      (by simpa using mul_lt_mul_of_pos_left ht.2 Real.pi_pos)

private lemma hasDerivAt_pi_half_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t :=
  (((hasDerivAt_id t).const_mul Real.pi).div_const 2).congr_deriv (by ring)
private lemma hasDerivAt_sinusoidalLoc {ι : Type*} [Finite ι] (x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (sinusoidalLoc x₁) ((Real.pi / 2 * Real.cos (Real.pi * t / 2)) • x₁) t := by
  cases nonempty_fintype ι; rw [sinusoidalLoc_def]
  refine (((Real.hasDerivAt_sin (Real.pi * t / 2)).comp t
    (hasDerivAt_pi_half_mul t)).smul_const x₁).congr_deriv ?_
  ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
private lemma hasDerivAt_sinusoidalScale (t : ℝ) :
    HasDerivAt sinusoidalScale (-(Real.pi / 2) * Real.sin (Real.pi * t / 2)) t := by
  rw [sinusoidalScale_def]
  refine ((Real.hasDerivAt_cos (Real.pi * t / 2)).comp t
    (hasDerivAt_pi_half_mul t)).congr_deriv ?_
  ring

/-- Explicit velocity field of `(sinusoidalLoc x₁, sinusoidalScale)` for `t ∈ Set.Ico 0 1`. -/
theorem locationScaleVectorField_sinusoidal_eq {ι : Type*} [Finite ι]
    (x₁ : EuclideanSpace ℝ ι) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x : EuclideanSpace ℝ ι) :
    locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale t x =
      (Real.pi / (2 * Real.cos (Real.pi * t / 2))) • (x₁ - Real.sin (Real.pi * t / 2) • x) := by
  cases nonempty_fintype ι
  have hc_ne : Real.cos (Real.pi * t / 2) ≠ 0 := by
    simpa [sinusoidalScale_apply] using (sinusoidalScale_pos_of_mem_Ico ht).ne'
  rw [locationScaleVectorField_apply, (hasDerivAt_sinusoidalLoc x₁ t).deriv,
    (hasDerivAt_sinusoidalScale t).deriv, sinusoidalLoc_apply, sinusoidalScale_apply]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hc_ne]; linear_combination Real.cos_sq_add_sin_sq (Real.pi * t / 2) * x₁ i

/-- The sinusoidal affine flow `cos(π * t / 2) • x + sin(π * t / 2) • x₁` solves the
location–scale flow ODE on `Set.Ico 0 1` from `x` at `t = 0` to `x₁` at `t = 1`. -/
theorem hasDerivAt_affineFlow_sinusoidal {ι : Type*} [Finite ι]
    (x₁ : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (∀ t, affineFlow (sinusoidalLoc x₁) sinusoidalScale t x =
        Real.cos (Real.pi * t / 2) • x + Real.sin (Real.pi * t / 2) • x₁) ∧
      affineFlow (sinusoidalLoc x₁) sinusoidalScale 0 x = x ∧
      affineFlow (sinusoidalLoc x₁) sinusoidalScale 1 x = x₁ ∧
      ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivAt (fun s ↦ affineFlow (sinusoidalLoc x₁) sinusoidalScale s x)
          (locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale t
            (affineFlow (sinusoidalLoc x₁) sinusoidalScale t x)) t := by
  cases nonempty_fintype ι
  have hform : ∀ t, affineFlow (sinusoidalLoc x₁) sinusoidalScale t x =
      Real.cos (Real.pi * t / 2) • x + Real.sin (Real.pi * t / 2) • x₁ := fun t ↦ by
    rw [affineFlow_apply, sinusoidalLoc_apply, sinusoidalScale_apply, add_comm]
  refine ⟨hform, by simp, by simp [mul_one], fun t ht ↦ ?_⟩
  have hc_ne : Real.cos (Real.pi * t / 2) ≠ 0 := by
    simpa [sinusoidalScale_apply] using (sinusoidalScale_pos_of_mem_Ico ht).ne'
  have hderiv : HasDerivAt (fun s ↦ affineFlow (sinusoidalLoc x₁) sinusoidalScale s x)
      (((Real.pi / 2 * Real.cos (Real.pi * t / 2)) • x₁) +
        ((-(Real.pi / 2) * Real.sin (Real.pi * t / 2)) • x)) t := by
    rw [show (fun s ↦ affineFlow (sinusoidalLoc x₁) sinusoidalScale s x) =
        fun s ↦ sinusoidalLoc x₁ s + sinusoidalScale s • x from funext fun s ↦ by simp]
    exact (hasDerivAt_sinusoidalLoc x₁ t).fun_add ((hasDerivAt_sinusoidalScale t).smul_const x)
  refine hderiv.congr_deriv ?_; rw [locationScaleVectorField_sinusoidal_eq x₁ ht, hform t]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hc_ne]; linear_combination Real.cos_sq_add_sin_sq (Real.pi * t / 2) * x₁ i

private lemma integral_cos_pi_half_sq_and_sin_pi_half_sq :
    (∫ t in Icc (0 : ℝ) 1, Real.cos (Real.pi * t / 2) ^ 2) = 1 / 2 ∧
      (∫ t in Icc (0 : ℝ) 1, Real.sin (Real.pi * t / 2) ^ 2) = 1 / 2 := by
  have hcos_pi : ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t) = 0 := by
    have hanti : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (Real.pi * s) / Real.pi) (Real.cos (Real.pi * t)) t :=
      fun t _ ↦ (((Real.hasDerivAt_sin (Real.pi * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul Real.pi)).div_const Real.pi).congr_deriv
        (by field_simp [Real.pi_ne_zero])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((by fun_prop : Continuous fun t ↦ Real.cos (Real.pi * t)).intervalIntegrable 0 1)]
    simp [Real.sin_pi]
  have hvol1 : volume.real (Icc (0 : ℝ) 1) = 1 := by simp [Measure.real]
  have hint_cos : ∫ t in Icc (0 : ℝ) 1, Real.cos (Real.pi * t) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      hcos_pi]
  have hcos2 : ∀ t : ℝ, Real.cos (Real.pi * t / 2) ^ 2 =
      (1 : ℝ) / 2 + (1 / 2) * Real.cos (Real.pi * t) := fun t ↦ by
    have h := Real.cos_sq (Real.pi * t / 2)
    rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at h; linarith
  have hc_eq : (∫ t in Icc (0 : ℝ) 1, Real.cos (Real.pi * t / 2) ^ 2) = 1 / 2 := by
    simp_rw [hcos2]
    rw [integral_add (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        ((by fun_prop : Continuous _).integrableOn_Icc),
      setIntegral_const, hvol1, one_smul, integral_const_mul, hint_cos, mul_zero, add_zero]
  refine ⟨hc_eq, ?_⟩
  simp_rw [Real.sin_sq]
  rw [integral_sub (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      ((by fun_prop : Continuous _).integrableOn_Icc),
    setIntegral_const, hvol1, one_smul, hc_eq]; norm_num

/-- Exact Euclidean kinetic flow energy `(π ^ 2 / 8) * (‖x₁‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂P₀)` of the
sinusoidal interpolant `(sinusoidalLoc x₁, sinusoidalScale)`. -/
theorem sinusoidal_euclideanFlowEnergy_eq {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀]
    (hmean : ∫ z, z ∂P₀ = 0) (hL2 : MemLp id 2 P₀) (x₁ : EuclideanSpace ℝ ι) :
    euclideanFlowEnergy
      (fun t ↦ locationScaleMeasure P₀ (sinusoidalLoc x₁ t) (sinusoidalScale t))
      (locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale) =
      (Real.pi ^ 2 / 8) * (‖x₁‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂P₀) := by
  rw [euclideanFlowEnergy_apply]
  have hae_eq : (fun t ↦ ∫ x,
        ‖locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale t x‖ ^ 2
          ∂(locationScaleMeasure P₀ (sinusoidalLoc x₁ t) (sinusoidalScale t))) =ᵐ[
            volume.restrict (Icc (0 : ℝ) 1)]
      fun t ↦ (Real.pi ^ 2 / 4 * ‖x₁‖ ^ 2) * Real.cos (Real.pi * t / 2) ^ 2 +
        (Real.pi ^ 2 / 4 * ∫ z, ‖z‖ ^ 2 ∂P₀) * Real.sin (Real.pi * t / 2) ^ 2 := by
    filter_upwards [ae_mem_Ioo_Icc] with t ht
    rw [integral_norm_locationScaleVectorField_sq P₀ hmean hL2 _
        (sinusoidalScale_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩),
      (hasDerivAt_sinusoidalLoc x₁ t).deriv, (hasDerivAt_sinusoidalScale t).deriv, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [integral_congr_ae hae_eq]
  obtain ⟨hc, hs⟩ := integral_cos_pi_half_sq_and_sin_pi_half_sq
  rw [integral_add ((by fun_prop : Continuous _).integrableOn_Icc)
      ((by fun_prop : Continuous _).integrableOn_Icc),
    integral_const_mul, integral_const_mul, hc, hs]; ring

/-- Strict Euclidean energy suboptimality `(π ^ 2 / 8) > 1` of the sinusoidal interpolant. -/
theorem sinusoidal_euclideanFlowEnergy_strict_gt {ι : Type*} [Fintype ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀] (hmean : ∫ z, z ∂P₀ = 0)
    (hL2 : MemLp id 2 P₀) {x₁ : EuclideanSpace ℝ ι} (hpos : 0 < ‖x₁‖ ^ 2 + ∫ z, ‖z‖ ^ 2 ∂P₀) :
    ‖x₁‖ ^ 2 + (∫ z, ‖z‖ ^ 2 ∂P₀) <
      euclideanFlowEnergy
        (fun t ↦ locationScaleMeasure P₀ (sinusoidalLoc x₁ t) (sinusoidalScale t))
        (locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale) := by
  rw [sinusoidal_euclideanFlowEnergy_eq P₀ hmean hL2 x₁]
  nlinarith [show (1 : ℝ) < Real.pi ^ 2 / 8 by nlinarith [Real.pi_gt_three]]

/-- Sinusoidal Euclidean kinetic energy and strict non-minimality for `isoExpPowerMeasure`. -/
theorem sinusoidal_isoExpPower_energy_strict_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ℝ} (hq : 0 < q) (x₁ : EuclideanSpace ℝ ι) :
    let m₂ := (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q
    euclideanFlowEnergy (fun t ↦ isoExpPowerMeasure (sinusoidalLoc x₁ t) (sinusoidalScale t) q)
        (locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale) =
      (Real.pi ^ 2 / 8) * (‖x₁‖ ^ 2 + m₂) ∧
      ‖x₁‖ ^ 2 + m₂ < euclideanFlowEnergy
        (fun t ↦ isoExpPowerMeasure (sinusoidalLoc x₁ t) (sinusoidalScale t) q)
        (locationScaleVectorField (sinusoidalLoc x₁) sinusoidalScale) := by
  intro m₂
  obtain ⟨hprob, hmean, hL2, hm2, hm2_pos0, heng⟩ :=
    isoExpPower_base_moments_and_energy (ι := ι) hq
  rw [heng _ (ae_mem_Ioo_Icc.mono fun _ ht ↦ sinusoidalScale_pos_of_mem_Ico ⟨ht.1.le, ht.2⟩),
    show m₂ = ∫ z, ‖z‖ ^ 2
      ∂expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q from hm2.symm]
  exact ⟨sinusoidal_euclideanFlowEnergy_eq _ hmean hL2 x₁,
    sinusoidal_euclideanFlowEnergy_strict_gt _ hmean hL2
      (add_pos_of_nonneg_of_pos (sq_nonneg ‖x₁‖) hm2_pos0)⟩

end Papers.arxiv_2609_34613

end
end
