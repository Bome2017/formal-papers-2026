module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Vladimirov, "Discover the GLM and
   pseudo-Lagrangian equations of fluid dynamics on four pages", arXiv:2601.13237 (v1),
   https://arxiv.org/abs/2601.13237. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_13237/README.md.
-/

public import Papers.arxiv_2601_13237.PseudoLagrangian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ensemble Averaging and Commutation with Differential Operators

Formalizes the ensemble-averaging foundation of Section 4 of V. A. Vladimirov, *"Discover the GLM
and pseudo-Lagrangian equations of fluid dynamics on four pages"* (`arXiv:2601.13237v1`):
- Probability-measure ensemble averaging `⟨·⟩` (`ensembleAvg`, `ensembleAvgVec`) and its density
  realization `∫ g(α) f(α) dα` with `f ≥ 0` and `∫ f dα = 1` (`densityEnsembleMeasure`,
  `isProbabilityMeasure_densityEnsembleMeasure`, `ensembleAvg_densityEnsembleMeasure`).
- Linearity and mean-invariance of `⟨·⟩`.
- Commutation of `⟨·⟩` with `partialT`, `partialX`, and `materialDeriv` under dominated
  differentiation (`partialT_ensembleAvg`, `partialX_ensembleAvg`, `materialDeriv_ensembleAvg`).

## Main declarations

* `ensembleAvg`, `ensembleAvgVec`, `densityEnsembleMeasure`,
  `isProbabilityMeasure_densityEnsembleMeasure`, `ensembleAvg_densityEnsembleMeasure`: ensemble
  averaging operators (`\eqref{assign}`, `\eqref{average}`).
* `partialT_ensembleAvg`, `partialX_ensembleAvg`, `materialDeriv_ensembleAvg`: commutation of
  `⟨·⟩` with space-time and material derivatives.

## Source correspondence

* `main.tex` (`arXiv:2601.13237v1`), Section 4:
  `\label{assign}`, `\label{average}`.
-/

public section

open PaperLib
open MeasureTheory Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2601_13237

/-! ### Ensemble averaging and probability density measures (`\eqref{assign}`, `\eqref{average}`) -/

/-- Ensemble average `⟨φ⟩(x, t) = ∫ ω, φ ω x t ∂μ` of an ensemble-indexed scalar field. -/
noncomputable def ensembleAvg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ScalarField) (x : Coord3) (t : ℝ) : ℝ :=
  ∫ ω, φ ω x t ∂μ

@[simp]
theorem ensembleAvg_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg μ φ x t = ∫ ω, φ ω x t ∂μ := (rfl)

/-- Ensemble average `⟨v⟩(x, t)` of an ensemble-indexed vector field, defined componentwise. -/
noncomputable def ensembleAvgVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → VectorField) (x : Coord3) (t : ℝ) : Coord3 :=
  WithLp.toLp 2 fun i ↦ ensembleAvg μ (fun ω y s ↦ v ω y s i) x t

@[simp]
theorem ensembleAvgVec_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v : Ω → VectorField) (x : Coord3) (t : ℝ) (i : Fin 3) :
    ensembleAvgVec μ v x t i = ∫ ω, v ω x t i ∂μ := (rfl)

/-- Ensemble measure `f(α) dν(α)` induced by a distribution density `f : Ω → ℝ` (`\eqref{average}`).
-/
noncomputable def densityEnsembleMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (f : Ω → ℝ) : Measure Ω :=
  ν.withDensity fun ω ↦ ENNReal.ofReal (f ω)

/-- If `f ≥ 0` is `ν`-integrable with `∫ f(α) dν(α) = 1`, then `densityEnsembleMeasure ν f` is a
probability measure (`\eqref{average}`). -/
theorem isProbabilityMeasure_densityEnsembleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {f : Ω → ℝ} (hf_int : Integrable f ν) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_one : ∫ ω, f ω ∂ν = 1) :
    IsProbabilityMeasure (densityEnsembleMeasure ν f) := by
  rw [isProbabilityMeasure_iff, densityEnsembleMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nonneg),
    hf_one, ENNReal.ofReal_one]

/-- Ensemble averaging with respect to `densityEnsembleMeasure ν f` coincides with integrating
`g(α) f(α)` against `ν` (`\eqref{average}`). -/
theorem ensembleAvg_densityEnsembleMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (φ : Ω → ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg (densityEnsembleMeasure ν f) φ x t = ∫ ω, φ ω x t * f ω ∂ν := by
  have h_eq : (fun ω ↦ ENNReal.ofReal (f ω)) = fun ω ↦ ((Real.toNNReal (f ω) : ℝ≥0) : ℝ≥0∞) := by
    funext ω
    rfl
  rw [ensembleAvg_apply, densityEnsembleMeasure, h_eq,
    integral_withDensity_eq_integral_smul hf_meas.real_toNNReal]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  change (Real.toNNReal (f ω) : ℝ) * φ ω x t = φ ω x t * f ω
  rw [Real.coe_toNNReal (f ω) (hf_nonneg ω), mul_comm]

/-! ### Linearity and mean-invariance of `ensembleAvg` -/

theorem ensembleAvg_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg μ (fun _ ↦ φ) x t = φ x t := by
  simp [ensembleAvg_apply]

theorem ensembleAvgVec_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : VectorField) (x : Coord3) (t : ℝ) :
    ensembleAvgVec μ (fun _ ↦ v) x t = v x t := by
  ext i
  simp [ensembleAvgVec_apply]

theorem ensembleAvg_const_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (c : ScalarField) (φ : Ω → ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg μ (fun ω y s ↦ c y s * φ ω y s) x t = c x t * ensembleAvg μ φ x t := by
  simp only [ensembleAvg_apply, integral_const_mul]

theorem ensembleAvg_mul_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ScalarField) (c : ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg μ (fun ω y s ↦ φ ω y s * c y s) x t = ensembleAvg μ φ x t * c x t := by
  simp only [ensembleAvg_apply, integral_mul_const]

theorem ensembleAvg_neg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : Ω → ScalarField) (x : Coord3) (t : ℝ) :
    ensembleAvg μ (fun ω y s ↦ -φ ω y s) x t = -ensembleAvg μ φ x t := by
  simp only [ensembleAvg_apply, integral_neg]

theorem ensembleAvg_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ ψ : Ω → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : Integrable (fun ω ↦ φ ω x t) μ) (hψ : Integrable (fun ω ↦ ψ ω x t) μ) :
    ensembleAvg μ (fun ω y s ↦ φ ω y s + ψ ω y s) x t =
      ensembleAvg μ φ x t + ensembleAvg μ ψ x t := by
  simp only [ensembleAvg_apply]
  exact integral_add hφ hψ

theorem ensembleAvg_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ ψ : Ω → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : Integrable (fun ω ↦ φ ω x t) μ) (hψ : Integrable (fun ω ↦ ψ ω x t) μ) :
    ensembleAvg μ (fun ω y s ↦ φ ω y s - ψ ω y s) x t =
      ensembleAvg μ φ x t - ensembleAvg μ ψ x t := by
  simp only [ensembleAvg_apply]
  exact integral_sub hφ hψ

theorem ensembleAvg_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {φ : ι → Ω → ScalarField} {x : Coord3} {t : ℝ}
    (hφ : ∀ a ∈ s, Integrable (fun ω ↦ φ a ω x t) μ) :
    ensembleAvg μ (fun ω y r ↦ ∑ a ∈ s, φ a ω y r) x t =
      ∑ a ∈ s, ensembleAvg μ (φ a) x t := by
  simp only [ensembleAvg_apply]
  exact integral_finsetSum s hφ

/-! ### Commutation of `ensembleAvg` with `partialT`, `partialX`, and `materialDeriv` -/

/-- Commutation of ensemble averaging with `partialT` via dominated differentiation under the
integral sign (`\eqref{assign}`–`\eqref{average}`). -/
theorem partialT_ensembleAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ScalarField} {bound : Ω → ℝ} {s : Set ℝ} {x : Coord3} {t : ℝ}
    (hs : s ∈ 𝓝 t)
    (h_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun ω ↦ φ ω x r) μ)
    (h_int : Integrable (fun ω ↦ φ ω x t) μ)
    (h_dmeas : AEStronglyMeasurable (fun ω ↦ partialT (φ ω) x t) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ r ∈ s, |partialT (φ ω) x r| ≤ bound ω)
    (h_bint : Integrable bound μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ r ∈ s, DifferentiableAt ℝ (fun τ ↦ φ ω x τ) r) :
    Integrable (fun ω ↦ partialT (φ ω) x t) μ ∧
      partialT (ensembleAvg μ φ) x t = ensembleAvg μ (fun ω ↦ partialT (φ ω)) x t := by
  have h_deriv : ∀ᵐ ω ∂μ, ∀ r ∈ s, HasDerivAt (fun τ ↦ φ ω x τ) (partialT (φ ω) x r) r := by
    filter_upwards [h_diff] with ω hω r hr
    rw [partialT_def]
    exact (hω r hr).hasDerivAt
  have h_norm : ∀ᵐ ω ∂μ, ∀ r ∈ s, ‖partialT (φ ω) x r‖ ≤ bound ω := by
    simpa only [Real.norm_eq_abs] using h_bound
  obtain ⟨hint, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun r ω ↦ φ ω x r)
    (F' := fun r ω ↦ partialT (φ ω) x r) hs h_meas h_int h_dmeas h_norm h_bint h_deriv
  exact ⟨hint, by rw [partialT_def, ensembleAvg_apply]; exact hd.deriv⟩

/-- Commutation of ensemble averaging with `partialX i` via dominated Fréchet differentiation under
the integral sign (`\eqref{assign}`–`\eqref{average}`). -/
theorem partialX_ensembleAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Ω → ScalarField} {bound : Ω → ℝ} {s : Set Coord3} {x : Coord3} {t : ℝ}
    (hs : s ∈ 𝓝 x)
    (h_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω ↦ φ ω y t) μ)
    (h_int : Integrable (fun ω ↦ φ ω x t) μ)
    (h_dmeas : AEStronglyMeasurable (fun ω ↦ fderiv ℝ (fun z ↦ φ ω z t) x) μ)
    (h_bound : ∀ᵐ ω ∂μ, ∀ y ∈ s, ‖fderiv ℝ (fun z ↦ φ ω z t) y‖ ≤ bound ω)
    (h_bint : Integrable bound μ)
    (h_diff : ∀ᵐ ω ∂μ, ∀ y ∈ s, DifferentiableAt ℝ (fun z ↦ φ ω z t) y) (i : Fin 3) :
    Integrable (fun ω ↦ partialX i (φ ω) x t) μ ∧
      partialX i (ensembleAvg μ φ) x t = ensembleAvg μ (fun ω ↦ partialX i (φ ω)) x t := by
  have h_fderiv : ∀ᵐ ω ∂μ, ∀ y ∈ s,
      HasFDerivAt (fun z ↦ φ ω z t) (fderiv ℝ (fun z ↦ φ ω z t) y) y := by
    filter_upwards [h_diff] with ω hω y hy using (hω y hy).hasFDerivAt
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, ε_pos, hε⟩
  have x_in : x ∈ Metric.ball x ε := Metric.mem_ball_self ε_pos
  have diff_x : ∀ᵐ ω ∂μ, HasFDerivAt (fun z ↦ φ ω z t) (fderiv ℝ (fun z ↦ φ ω z t) x) x :=
    h_fderiv.mono fun ω hω ↦ hω x (hε x_in)
  have hlip : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (bound ω))
      (fun z ↦ φ ω z t) (Metric.ball x ε) := by
    refine (h_fderiv.and h_bound).mono fun ω ⟨ha_deriv, ha_bound⟩ ↦ ?_
    refine (convex_ball x ε).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y hy ↦ (ha_deriv y (hε hy)).hasFDerivWithinAt) fun y hy ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
    exact (ha_bound y (hε hy)).trans (le_abs_self _)
  obtain ⟨hF_int, hd⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds x ε_pos)
    h_meas h_int h_dmeas hlip h_bint diff_x
  let ev : (Coord3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
  have hp_int : Integrable (fun ω ↦ partialX i (φ ω) x t) μ := by
    have hcomp : (fun ω ↦ partialX i (φ ω) x t) =
        fun ω ↦ ev (fderiv ℝ (fun z ↦ φ ω z t) x) := by
      funext ω
      rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]
      rfl
    rw [hcomp]
    exact ev.integrable_comp hF_int
  refine ⟨hp_int, ?_⟩
  have hfn : (fun y ↦ ensembleAvg μ φ y t) = fun y ↦ ∫ ω, φ ω y t ∂μ := by
    funext y
    rw [ensembleAvg_apply]
  rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv, hfn, hd.fderiv,
    ContinuousLinearMap.integral_apply hF_int, ensembleAvg_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [partialX_def, Curvilinear.partialDeriv_eq_fderiv]

/-- Commutation of ensemble averaging with the mean material derivative `D̄ = ∂_t + ū_k ∂_k`
when the velocity `ū` is deterministic (independent of `ω`). -/
theorem materialDeriv_ensembleAvg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {uBar : VectorField} {φ : Ω → ScalarField} {x : Coord3} {t : ℝ}
    (hT_int : Integrable (fun ω ↦ partialT (φ ω) x t) μ)
    (hX_int : ∀ k : Fin 3, Integrable (fun ω ↦ partialX k (φ ω) x t) μ)
    (hT_comm : partialT (ensembleAvg μ φ) x t = ensembleAvg μ (fun ω ↦ partialT (φ ω)) x t)
    (hX_comm : ∀ k : Fin 3,
      partialX k (ensembleAvg μ φ) x t = ensembleAvg μ (fun ω ↦ partialX k (φ ω)) x t) :
    materialDeriv uBar (ensembleAvg μ φ) x t =
      ensembleAvg μ (fun ω ↦ materialDeriv uBar (φ ω)) x t := by
  have hsum_int : Integrable
      (fun ω ↦ ∑ k : Fin 3, uBar x t k * partialX k (φ ω) x t) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hX_int k).const_mul (uBar x t k)
  have hfn : (fun ω ↦ materialDeriv uBar (φ ω)) =
      fun ω y s ↦ partialT (φ ω) y s + ∑ k : Fin 3, uBar y s k * partialX k (φ ω) y s := by
    funext ω y s
    rw [materialDeriv_def]
  rw [materialDeriv_def, hT_comm, hfn, ensembleAvg_add hT_int hsum_int]
  congr 1
  rw [ensembleAvg_finset_sum Finset.univ (fun k _ ↦ (hX_int k).const_mul (uBar x t k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hX_comm k]
  exact (ensembleAvg_const_mul μ (fun y s ↦ uBar y s k) (fun ω ↦ partialX k (φ ω)) x t).symm

end Papers.arxiv_2601_13237
