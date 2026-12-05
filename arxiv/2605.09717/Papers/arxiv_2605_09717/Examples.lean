module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Germain, "The general regularisation
   scheme applied to conditional density estimation", arXiv:2605.09717,
   https://arxiv.org/abs/2605.09717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.IntegralOperator
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# General Regularisation Scheme: Statistical Examples

Formalization of Sections 2.1.1–2.1.4 of Gilles Germain, *The general regularisation scheme applied
to conditional density estimation* (`arXiv:2605.09717v1`,
`paper_CDE.tex`), under standard Lean axioms:

1. **Density estimation (Section 2.1.1)**: Assumption `(A3)` identity
   `E_Z[f(Z) qX(Z)] = E_X[f(X) qZ(X)]` and repaired `(A4)` norm bound `κ * MZ`.
2. **Density ratio estimation (Section 2.1.2)**: Assumption `(A3)` identity
   `E_Y[f(Y) (qX(Y) / qY(Y))] = E_X[f(X)]` and repaired `(A4)` norm bound `κ`.
3. **Score estimation (Section 2.1.3)**: Stein/Fisher integration-by-parts identity
   `E_X[⟪f(X), ∇ log qX(X)⟫] = E_X[-div f(X)]` for compactly supported `C¹` vector fields on
   `EuclideanSpace ℝ (Fin d)` and positive `C¹` densities `qX`.
4. **Bounded regression (Section 2.1.4)**: Assumption `(A1)` square-integrability `MemLp fStar 2`,
   tower-property `(A3)` identity `E[f(X) E[Y | X]] = E[f(X) Y]`, and repaired `(A4)` norm bound
   `κ * B`.

## Main declarations

* `Papers.arxiv_2605_09717.densityEstimation_A3`,
  `Papers.arxiv_2605_09717.densityEstimation_A4_norm_le`.
* `Papers.arxiv_2605_09717.densityRatioEstimation_A3`,
  `Papers.arxiv_2605_09717.densityRatioEstimation_A4_norm_le`.
* `Papers.arxiv_2605_09717.scoreEstimation_A3`.
* `Papers.arxiv_2605_09717.regression_A1_memLp`,
  `Papers.arxiv_2605_09717.regression_A3`,
  `Papers.arxiv_2605_09717.regression_A4_norm_le`.

## Source correspondence

* `paper_CDE.tex` (`arXiv:2605.09717v1`), Sections 2.1.1–2.1.4 (`\label{sec density}`, lines
  336–407).

## Formalization Notes

* Lines 352, 367, and 404 report `C = κ² ‖q_Z‖_∞²`, `κ²`, and `κ² B²` for the Assumption `(A4)`
  Hilbert-norm bound on `T₂ k(·, v)`, squaring the true norm bounds `κ ‖q_Z‖_∞`, `κ`, and `κ B`.
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09717

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

section Examples

variable {𝒵 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H 𝒵 ℝ]

/-- **Density estimation (Assumption (A3))**: for nonnegative densities `qX, qZ` against a
reference measure `ν`, `E_Z[f(Z) qX(Z)] = E_X[f(X) qZ(X)]`. -/
theorem densityEstimation_A3 [MeasurableSpace 𝒵] {ν : Measure 𝒵} {qX qZ : 𝒵 → ℝ}
    (hqX : AEMeasurable qX ν) (hqX_nn : 0 ≤ᵐ[ν] qX)
    (hqZ : AEMeasurable qZ ν) (hqZ_nn : 0 ≤ᵐ[ν] qZ) (f : 𝒵 → ℝ) :
    ∫ z, f z * qX z ∂(ν.withDensity (fun z ↦ ENNReal.ofReal (qZ z))) =
      ∫ x, f x * qZ x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (qX x))) := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hqZ hqZ_nn,
    TauCeti.Probability.integral_withDensity_ofReal hqX hqX_nn]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [smul_eq_mul]
  ring

/-- **Density estimation (repaired Assumption (A4))**:
`‖qZ x • scalarKerVec H x‖ ≤ κ * MZ` whenever `scalarKernel H z z ≤ κ ^ 2` and `|qZ x| ≤ MZ`. -/
theorem densityEstimation_A4_norm_le {κ MZ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2)
    {qZ : 𝒵 → ℝ} (hqZ : ∀ x : 𝒵, |qZ x| ≤ MZ) (x : 𝒵) :
    ‖qZ x • RKHS.scalarKerVec H x‖ ≤ κ * MZ := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (RKHS.norm_scalarKerVec_le hκ hbound x) (hqZ x) (abs_nonneg _) hκ

/-- **Density ratio estimation (Assumption (A3))**: if `μX = ν.withDensity qX`,
`μY = ν.withDensity qY`, and `qX y ≠ 0 → qY y ≠ 0` almost everywhere, then
`E_Y[f(Y) * (qX(Y) / qY(Y))] = E_X[f(X)]`. -/
theorem densityRatioEstimation_A3 [MeasurableSpace 𝒵] {ν : Measure 𝒵} {qX qY : 𝒵 → ℝ}
    (hqX : AEMeasurable qX ν) (hqX_nn : 0 ≤ᵐ[ν] qX)
    (hqY : AEMeasurable qY ν) (hqY_nn : 0 ≤ᵐ[ν] qY)
    (habs : ∀ᵐ y ∂ν, qX y ≠ 0 → qY y ≠ 0) (f : 𝒵 → ℝ) :
    ∫ y, f y * (qX y / qY y) ∂(ν.withDensity (fun y ↦ ENNReal.ofReal (qY y))) =
      ∫ x, f x ∂(ν.withDensity (fun x ↦ ENNReal.ofReal (qX x))) := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hqY hqY_nn,
    TauCeti.Probability.integral_withDensity_ofReal hqX hqX_nn]
  refine integral_congr_ae ?_
  filter_upwards [habs] with y hy
  simp only [smul_eq_mul]
  by_cases h0 : qX y = 0
  · simp [h0]
  · rw [mul_comm (qY y), mul_assoc, div_mul_cancel₀ _ (hy h0), mul_comm]

/-- **Density ratio estimation (repaired Assumption (A4))**:
`‖scalarKerVec H x‖ ≤ κ` whenever `scalarKernel H z z ≤ κ ^ 2`. -/
theorem densityRatioEstimation_A4_norm_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2) (x : 𝒵) :
    ‖RKHS.scalarKerVec H x‖ ≤ κ :=
  RKHS.norm_scalarKerVec_le hκ hbound x

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] in
/-- **Score estimation (Assumption (A3))**: for a compactly supported `C¹` vector field
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` and a strictly positive `C¹` density
`qX : EuclideanSpace ℝ (Fin d) → ℝ` with law `μX = volume.withDensity (ENNReal.ofReal ∘ qX)`,
integration by parts yields `E_X[⟪f(X), ∇ log qX(X)⟫] = E_X[-div f(X)]`. -/
theorem scoreEstimation_A3 {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f)
    {qX : EuclideanSpace ℝ (Fin d) → ℝ} (hqX : ContDiff ℝ 1 qX) (hqX_pos : ∀ x, 0 < qX x) :
    let μX : Measure (EuclideanSpace ℝ (Fin d)) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (qX x))
    ∫ x, ⟪f x, gradient (fun y ↦ Real.log (qX y)) x⟫_ℝ ∂μX =
      ∫ x, -∑ i : Fin d, fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ)) ∂μX := by
  intro μX
  have hqX_meas : AEMeasurable qX volume := hqX.continuous.measurable.aemeasurable
  have hqX_nn : 0 ≤ᵐ[volume] qX := Filter.Eventually.of_forall fun x ↦ (hqX_pos x).le
  rw [TauCeti.Probability.integral_withDensity_ofReal hqX_meas hqX_nn,
    TauCeti.Probability.integral_withDensity_ofReal hqX_meas hqX_nn]
  have hcoord (i : Fin d) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ f x i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hf
  have hsupp_coord (i : Fin d) :
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ f x i) := by
    refine HasCompactSupport.intro hsupp.isCompact fun x hx ↦ ?_
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hf0]
  have hsupp_i (i : Fin d) : HasCompactSupport (fun x ↦ f x i * qX x) := by
    refine HasCompactSupport.intro hsupp.isCompact fun x hx ↦ ?_
    have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hf0]
  have hprod_cd (i : Fin d) : ContDiff ℝ 1 (fun x ↦ f x i * qX x) := (hcoord i).mul hqX
  have hcont_fd_f (i : Fin d) :
      Continuous (fun x ↦ fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
      ((hcoord i).continuous_fderiv one_ne_zero)
  have hcont_fd_q (i : Fin d) :
      Continuous (fun x ↦ fderiv ℝ qX x (EuclideanSpace.single i (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
      (hqX.continuous_fderiv one_ne_zero)
  have hint_rhs (i : Fin d) :
      Integrable (fun x ↦ qX x * fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ)))
        volume := by
    have hsp : HasCompactSupport
        (fun x ↦ qX x * fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ))) := by
      refine HasCompactSupport.intro ((hsupp_coord i).fderiv ℝ).isCompact fun x hx ↦ ?_
      have h0 : fderiv ℝ (fun y ↦ f y i) x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
    exact (hqX.continuous.mul (hcont_fd_f i)).integrable_of_hasCompactSupport hsp
  have hint_q_deriv (i : Fin d) :
      Integrable (fun x ↦ f x i * fderiv ℝ qX x (EuclideanSpace.single i (1 : ℝ))) volume := by
    have hsp : HasCompactSupport
        (fun x ↦ f x i * fderiv ℝ qX x (EuclideanSpace.single i (1 : ℝ))) := by
      refine HasCompactSupport.intro hsupp.isCompact fun x hx ↦ ?_
      have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hf0]
    exact ((hcoord i).continuous.mul (hcont_fd_q i)).integrable_of_hasCompactSupport hsp
  have hlog_eq (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      qX x * (f x i * fderiv ℝ (fun y ↦ Real.log (qX y)) x (EuclideanSpace.single i (1 : ℝ))) =
        f x i * fderiv ℝ qX x (EuclideanSpace.single i (1 : ℝ)) := by
    have hd2 := (hqX.differentiable one_ne_zero).differentiableAt (x := x)
    have hlog := (HasFDerivAt.log hd2.hasFDerivAt (hqX_pos x).ne').fderiv
    change qX x * (f x i * (fderiv ℝ (fun y ↦ Real.log (qX y)) x)
      (EuclideanSpace.single i (1 : ℝ))) = _
    rw [hlog]
    have hne : qX x ≠ 0 := (hqX_pos x).ne'
    simp only [smul_apply, smul_eq_mul]
    field_simp [hne]
  have hibp (i : Fin d) :
      ∫ x, qX x *
          (f x i * fderiv ℝ (fun y ↦ Real.log (qX y)) x (EuclideanSpace.single i (1 : ℝ))) =
        -∫ x, qX x * fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ)) := by
    let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (hprod_cd i) (hsupp_i i) e_i
    have hfderiv_eq (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun y ↦ f y i * qX y) x e_i =
          qX x * fderiv ℝ (fun y ↦ f y i) x e_i + f x i * fderiv ℝ qX x e_i := by
      have hd1 := ((hcoord i).differentiable one_ne_zero).differentiableAt (x := x)
      have hd2 := (hqX.differentiable one_ne_zero).differentiableAt (x := x)
      have hmul := (hd1.hasFDerivAt.mul hd2.hasFDerivAt).fderiv
      change (fderiv ℝ ((fun y ↦ f y i) * qX) x) e_i = _
      rw [hmul]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [hlog_eq i]
    have hsum_int :
        ∫ x, (qX x * fderiv ℝ (fun y ↦ f y i) x e_i + f x i * fderiv ℝ qX x e_i) = 0 := by
      simpa only [hfderiv_eq] using hzero
    rw [integral_add (hint_rhs i) (hint_q_deriv i)] at hsum_int
    linarith
  have hgrad_inner (x : EuclideanSpace ℝ (Fin d)) :
      qX x • ⟪f x, gradient (fun y ↦ Real.log (qX y)) x⟫_ℝ =
        ∑ i : Fin d, qX x *
          (f x i * fderiv ℝ (fun y ↦ Real.log (qX y)) x (EuclideanSpace.single i (1 : ℝ))) := by
    have hfx_sum : f x = ∑ i : Fin d, (f x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [smul_eq_mul, real_inner_comm, inner_gradient_left]
    conv_lhs => rhs; rw [hfx_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have hint_lhs (i : Fin d) :
      Integrable (fun x ↦ qX x *
        (f x i * fderiv ℝ (fun y ↦ Real.log (qX y)) x (EuclideanSpace.single i (1 : ℝ))))
        volume := by
    simpa only [hlog_eq i] using hint_q_deriv i
  have hrhs_eq (x : EuclideanSpace ℝ (Fin d)) :
      qX x • (-∑ i : Fin d, fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ))) =
        -∑ i : Fin d, qX x * fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single i (1 : ℝ)) := by
    simp [smul_eq_mul, mul_neg, Finset.mul_sum]
  simp_rw [hgrad_inner, hrhs_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_lhs i, integral_neg,
    integral_finsetSum Finset.univ fun i _ ↦ hint_rhs i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ hibp i

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] in
/-- **Regression (Assumption (A1))**: if `‖Y ω‖ ≤ B` almost surely, then the conditional mean
function `fStar` with `fStar (X ω) =ᵐ[P] P[Y | mX]` belongs to `L²(P.map X)`. -/
theorem regression_A1_memLp [MeasurableSpace 𝒵] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒵} (hX : Measurable X) {Y : Ω → ℝ}
    {B : ℝ} (hY_meas : AEStronglyMeasurable Y P) (hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B)
    {fStar : 𝒵 → ℝ} (hfStar_meas : AEStronglyMeasurable fStar (P.map X))
    (hfStar_ce : (fun ω ↦ fStar (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance]) :
    MemLp fStar 2 (P.map X) := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hY_int : Integrable Y P := Integrable.of_bound hY_meas B hY_bound
  have hmono := condExp_mono (m := MeasurableSpace.comap X inferInstance)
    hY_int.norm (integrable_const B) hY_bound
  have hce_bound : ∀ᵐ ω ∂P, ‖(P[Y | MeasurableSpace.comap X inferInstance]) ω‖ ≤ B := by
    filter_upwards [norm_condExp_le (m := MeasurableSpace.comap X inferInstance) (μ := P) Y,
      hmono] with ω h1 h2
    have hconst : (P[(fun _ ↦ B) | MeasurableSpace.comap X inferInstance]) ω = B := by
      rw [condExp_const hmX B]
    exact h1.trans (hconst ▸ h2)
  have hmk_meas : MeasurableSet {z : 𝒵 | ‖hfStar_meas.mk fStar z‖ ≤ B} :=
    measurableSet_le hfStar_meas.stronglyMeasurable_mk.norm.measurable measurable_const
  have hmk_map : ∀ᵐ ω ∂P, fStar (X ω) = hfStar_meas.mk fStar (X ω) :=
    ae_of_ae_map hX.aemeasurable hfStar_meas.ae_eq_mk
  have hmk_ae : ∀ᵐ z ∂(P.map X), ‖hfStar_meas.mk fStar z‖ ≤ B := by
    rw [ae_map_iff hX.aemeasurable hmk_meas]
    filter_upwards [hmk_map, hfStar_ce, hce_bound] with ω hmk hce hbd
    simpa only [← hmk, hce] using hbd
  have hf_ae : ∀ᵐ z ∂(P.map X), ‖fStar z‖ ≤ B := by
    filter_upwards [hfStar_meas.ae_eq_mk, hmk_ae] with z hz hbd
    simpa only [hz] using hbd
  exact MemLp.of_bound hfStar_meas B hf_ae

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H 𝒵 ℝ] in
/-- **Regression (Assumption (A3))**: by the tower property of conditional expectation,
`E[f(X) fStar(X)] = E[f(X) Y]` whenever `‖Y ω‖ ≤ B` almost surely, `fStar(X) = P[Y | X]` almost
surely, and `f ∈ L²(P.map X)` (`paper_CDE.tex`, Section 2.1.4, lines 400–403). -/
theorem regression_A3 [MeasurableSpace 𝒵] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒵} (hX : Measurable X) {Y : Ω → ℝ}
    {B : ℝ} (hY_meas : AEStronglyMeasurable Y P) (hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B)
    {fStar : 𝒵 → ℝ}
    (hfStar_ce : (fun ω ↦ fStar (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    {f : 𝒵 → ℝ} (hf : MemLp f 2 (P.map X)) :
    ∫ ω, f (X ω) * fStar (X ω) ∂P = ∫ ω, f (X ω) * Y ω ∂P := by
  have hmX : MeasurableSpace.comap X inferInstance ≤ mΩ := hX.comap_le
  have hY_int : Integrable Y P := Integrable.of_bound hY_meas B hY_bound
  have hfX : MemLp (fun ω ↦ f (X ω)) 2 P := hf.comp_measurePreserving ⟨hX, rfl⟩
  have hfX_int : Integrable (fun ω ↦ f (X ω)) P := hfX.integrable one_le_two
  have hprod_int : Integrable (fun ω ↦ f (X ω) * Y ω) P :=
    (hfX_int.bdd_mul hY_meas hY_bound).congr (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  let g : 𝒵 → ℝ := hf.aestronglyMeasurable.mk f
  have hgX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ g (X ω)) :=
    (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hfgX : (fun ω ↦ f (X ω)) =ᵐ[P] (fun ω ↦ g (X ω)) :=
    ae_of_ae_map hX.aemeasurable hf.aestronglyMeasurable.ae_eq_mk
  have hgY_int : Integrable (fun ω ↦ g (X ω) * Y ω) P :=
    hprod_int.congr (by filter_upwards [hfgX] with ω hω; rw [hω])
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (m := MeasurableSpace.comap X inferInstance) hgX_sm hgY_int hY_int
  have hce_congr :
      P[(fun ω ↦ g (X ω) * Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        P[(fun ω ↦ f (X ω) * Y ω) | MeasurableSpace.comap X inferInstance] :=
    condExp_congr_ae (by filter_upwards [hfgX] with ω hω; rw [hω])
  have hcongr : (fun ω ↦ f (X ω) * fStar (X ω)) =ᵐ[P]
      P[(fun ω ↦ f (X ω) * Y ω) | MeasurableSpace.comap X inferInstance] := by
    filter_upwards [hfgX, hfStar_ce, hpull, hce_congr] with ω hfg hstar hp hce
    have hmul : P[(fun ω' ↦ g (X ω')) * Y | MeasurableSpace.comap X inferInstance] ω =
        P[(fun ω' ↦ g (X ω') * Y ω') | MeasurableSpace.comap X inferInstance] ω := rfl
    rw [hfg, hstar, ← hce, ← hmul, hp, Pi.mul_apply]
  rw [integral_congr_ae hcongr, integral_condExp hmX]

/-- **Regression (repaired Assumption (A4))**:
`‖y • scalarKerVec H x‖ ≤ κ * B` whenever `scalarKernel H z z ≤ κ ^ 2` and `|y| ≤ B`. -/
theorem regression_A4_norm_le {κ B : ℝ} (hκ : 0 ≤ κ)
    (hbound : ∀ z : 𝒵, RKHS.scalarKernel H z z ≤ κ ^ 2) {y : ℝ} (hy : |y| ≤ B) (x : 𝒵) :
    ‖y • RKHS.scalarKerVec H x‖ ≤ κ * B := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul (RKHS.norm_scalarKerVec_le hκ hbound x) hy (abs_nonneg _) hκ

end Examples

end Papers.arxiv_2605_09717
