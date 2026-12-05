module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2; prev. v1),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31109.Frames
public import Papers.arxiv_2605_31109.Surfaces
public import Papers.arxiv_2605_31109.MultiscaleSurfaces
public import Papers.arxiv_2605_31109.SingleReflection
public import Papers.arxiv_2605_31109.MultiReflection
public import Papers.arxiv_2605_31109.MultiscaleOperator
public import Papers.arxiv_2605_31109.Witnesses
public import Papers.arxiv_2605_31109.CounterexamplesCompositionKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Scattering Operator Composition and Height-Surface Summation

Concrete refutations of `SatisfiesCompositionEquation 1 1`,
`SatisfiesCompositionAdmissibility 1 1` (`theorem:scattering_kernel_composition`), and
`SatisfiesSummationActionLaw` (`theorem:scattering_kernel_summation`) using the genuine kernel
`compKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0`.

For every single unit normal `nm : UnitSphere 3`, `⟪localFrameX nm.1, stdE2⟫_ℝ ≤ 0`, so any
single composite multi-scale operator maps `2 • stdE2` into `{w | w 0 ≤ 0}` at `k = 0` and
cannot reach `Δt = 5 / 4 ≤ 2` for `k ≥ 1`, whereas iterated application across
`(n₁, n₂) = ((3/5, 0, 4/5), (-5/13, 0, 12/13))` maps `2 • stdE2` to `(32/65, 0, 126/65)` with
strictly positive first coordinate inside `boxV`. The composition refutations use `dataUnit 1`
(`compUniformCondDensity`), while `erratum_summationActionLaw_false` constructs non-flat
`MultiscaleHeightSurface 1` surfaces (`components := fun _ ↦ sinHeightSurface`, `nG := e₂`)
with upper-hemisphere normal PDF `upperHemisphereNormalFun n = π⁻¹ max (n 2) 0`,
proved to be the exact height-normal Jacobian pushforward of `slopeCauchy2D s = π⁻¹ (1 + ‖s‖²)⁻²`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 3104–4831):
  `\label{theorem:scattering_kernel_composition}`, `\label{eq:scattering_operator_summation}`.
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set KineticTransport
open scoped ENNReal Topology InnerProductSpace Matrix

noncomputable section

/-! ### 1. Sign constraint on `localFrameX` and rational two-frame rotation witnesses -/

/-- Every local `x_L`-axis satisfies `⟪localFrameX nm.1, stdE2⟫_ℝ ≤ 0`, forbidding positive
first coordinate for vectors aligned with `+stdE2`. -/
theorem localFrameX_inner_stdE2_nonpos (nm : UnitSphere 3) :
    ⟪localFrameX nm.1, stdE2⟫_ℝ ≤ 0 := by
  rw [localFrameX_def]
  split_ifs with hcross
  · rw [inner_neg_left, inner_smul_left, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, norm_stdE2, one_pow,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
    have habs : |⟪stdE2, nm.1⟫_ℝ| ≤ 1 := by
      calc |⟪stdE2, nm.1⟫_ℝ| ≤ ‖stdE2‖ * ‖nm.1‖ := abs_real_inner_le_norm stdE2 nm.1
        _ = 1 := by rw [norm_stdE2, mem_sphere_zero_iff_norm.mp nm.2, mul_one]
    have hsq : ⟪stdE2, nm.1⟫_ℝ ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
    have hcomm : ⟪nm.1, stdE2⟫_ℝ = ⟪stdE2, nm.1⟫_ℝ := real_inner_comm _ _
    have hnorm : 0 ≤ ‖stdE2 - ⟪stdE2, nm.1⟫_ℝ • nm.1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    rw [hcomm]; nlinarith
  · rw [stdE0_def, stdE2_def, EuclideanSpace.inner_single_left]
    simp

theorem localFrameIsoOfNormal_two_smul_stdE2_zero_nonpos (nm : UnitSphere 3) :
    localFrameIsoOfNormal nm ((2 : ℝ) • stdE2) 0 ≤ 0 := by
  rw [localFrameIsoOfNormal_apply_zero, inner_smul_right]
  nlinarith [localFrameX_inner_stdE2_nonpos nm]

private def nComp1Vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 5, 0, 4 / 5]
private def nComp2Vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(5 / 13), 0, 12 / 13]

private theorem norm_nComp1Vec : ‖nComp1Vec‖ = 1 := by
  have hsq : ‖nComp1Vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [nComp1Vec]; norm_num
  nlinarith [norm_nonneg nComp1Vec]

private theorem norm_nComp2Vec : ‖nComp2Vec‖ = 1 := by
  have hsq : ‖nComp2Vec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [nComp2Vec]; norm_num
  nlinarith [norm_nonneg nComp2Vec]

private def nComp1 : UnitSphere 3 :=
  ⟨nComp1Vec, mem_sphere_zero_iff_norm.mpr norm_nComp1Vec⟩

private def nComp2 : UnitSphere 3 :=
  ⟨nComp2Vec, mem_sphere_zero_iff_norm.mpr norm_nComp2Vec⟩

private theorem euclidCross_nComp1_ne : euclidCross nComp1.1 stdE2 ≠ 0 := by
  intro hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
  simp only [euclidCross_apply, cross_apply, nComp1, nComp1Vec, stdE2_apply,
    PiLp.zero_apply] at h1
  norm_num at h1

private theorem euclidCross_nComp2_ne : euclidCross nComp2.1 stdE2 ≠ 0 := by
  intro hz
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
  simp only [euclidCross_apply, cross_apply, nComp2, nComp2Vec, stdE2_apply,
    PiLp.zero_apply] at h1
  norm_num at h1

private theorem localFrameX_nComp1 :
    localFrameX nComp1.1 = WithLp.toLp 2 ![4 / 5, 0, -(3 / 5)] := by
  have hinner : ⟪stdE2, nComp1.1⟫_ℝ = 4 / 5 := by
    rw [stdE2_def, EuclideanSpace.inner_single_left]; simp [nComp1, nComp1Vec]
  have hnorm : ‖stdE2 - ⟪stdE2, nComp1.1⟫_ℝ • nComp1.1‖ = 3 / 5 := by
    have hsq : ‖stdE2 - ⟪stdE2, nComp1.1⟫_ℝ • nComp1.1‖ ^ 2 = (3 / 5 : ℝ) ^ 2 := by
      rw [hinner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [nComp1, nComp1Vec]; norm_num
    nlinarith [norm_nonneg (stdE2 - ⟪stdE2, nComp1.1⟫_ℝ • nComp1.1)]
  rw [localFrameX_def, ite_eq_left_iff.mpr fun h ↦ absurd euclidCross_nComp1_ne h,
    hnorm, hinner]
  ext i; fin_cases i <;> simp [nComp1, nComp1Vec] <;> norm_num

private theorem localFrameY_nComp1 :
    localFrameY nComp1.1 = WithLp.toLp 2 ![0, 1, 0] := by
  rw [localFrameY_def, localFrameX_nComp1]
  ext i; fin_cases i
  · simp [euclidCross_apply, cross_apply, nComp1, nComp1Vec]
  · simp [euclidCross_apply, cross_apply, nComp1, nComp1Vec]; norm_num
  · simp [euclidCross_apply, cross_apply, nComp1, nComp1Vec]

private theorem localFrameX_nComp2 :
    localFrameX nComp2.1 = WithLp.toLp 2 ![-(12 / 13), 0, -(5 / 13)] := by
  have hinner : ⟪stdE2, nComp2.1⟫_ℝ = 12 / 13 := by
    rw [stdE2_def, EuclideanSpace.inner_single_left]; simp [nComp2, nComp2Vec]
  have hnorm : ‖stdE2 - ⟪stdE2, nComp2.1⟫_ℝ • nComp2.1‖ = 5 / 13 := by
    have hsq : ‖stdE2 - ⟪stdE2, nComp2.1⟫_ℝ • nComp2.1‖ ^ 2 = (5 / 13 : ℝ) ^ 2 := by
      rw [hinner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [nComp2, nComp2Vec]; norm_num
    nlinarith [norm_nonneg (stdE2 - ⟪stdE2, nComp2.1⟫_ℝ • nComp2.1)]
  rw [localFrameX_def, ite_eq_left_iff.mpr fun h ↦ absurd euclidCross_nComp2_ne h,
    hnorm, hinner]
  ext i; fin_cases i <;> simp [nComp2, nComp2Vec] <;> norm_num

private theorem localFrameY_nComp2 :
    localFrameY nComp2.1 = WithLp.toLp 2 ![0, -1, 0] := by
  rw [localFrameY_def, localFrameX_nComp2]
  ext i; fin_cases i
  · simp [euclidCross_apply, cross_apply, nComp2, nComp2Vec]
  · simp [euclidCross_apply, cross_apply, nComp2, nComp2Vec]; norm_num
  · simp [euclidCross_apply, cross_apply, nComp2, nComp2Vec]

private theorem euclid3_eq_toLp {v : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) : v = WithLp.toLp 2 ![a, b, c] := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private theorem tf_nComp1_neg_stdE2 :
    localFrameIsoOfNormal nComp1 (-stdE2) = WithLp.toLp 2 ![3 / 5, 0, -(4 / 5)] := by
  refine euclid3_eq_toLp ?_ ?_ ?_
  · rw [localFrameIsoOfNormal_apply_zero, localFrameX_nComp1, inner_neg_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp
  · rw [localFrameIsoOfNormal_apply_one, localFrameY_nComp1, inner_neg_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp
  · rw [localFrameIsoOfNormal_apply_two, inner_neg_right, stdE2_def,
      EuclideanSpace.inner_single_right]; simp [nComp1, nComp1Vec]

private theorem composed_neg_stdE2 :
    localFrameIsoOfNormal nComp2 (localFrameIsoOfNormal nComp1 (-stdE2)) =
      WithLp.toLp 2 ![-(16 / 65), 0, -(63 / 65)] := by
  rw [tf_nComp1_neg_stdE2]
  refine euclid3_eq_toLp ?_ ?_ ?_
  · rw [localFrameIsoOfNormal_apply_zero, localFrameX_nComp2, PiLp.inner_apply, Fin.sum_univ_three]
    simp; norm_num
  · rw [localFrameIsoOfNormal_apply_one, localFrameY_nComp2, PiLp.inner_apply, Fin.sum_univ_three]
    simp
  · rw [localFrameIsoOfNormal_apply_two, PiLp.inner_apply, Fin.sum_univ_three]
    simp [nComp2, nComp2Vec]; norm_num

private theorem composed_two_stdE2 :
    localFrameIsoOfNormal nComp2 (localFrameIsoOfNormal nComp1 ((2 : ℝ) • stdE2)) =
      WithLp.toLp 2 ![32 / 65, 0, 126 / 65] := by
  have h1 : localFrameIsoOfNormal nComp1 ((2 : ℝ) • stdE2) =
      WithLp.toLp 2 ![-(6 / 5), 0, 8 / 5] := by
    refine euclid3_eq_toLp ?_ ?_ ?_
    · rw [localFrameIsoOfNormal_apply_zero, localFrameX_nComp1, inner_smul_right, stdE2_def,
        EuclideanSpace.inner_single_right]; simp; norm_num
    · rw [localFrameIsoOfNormal_apply_one, localFrameY_nComp1, inner_smul_right, stdE2_def,
        EuclideanSpace.inner_single_right]; simp
    · rw [localFrameIsoOfNormal_apply_two, inner_smul_right, stdE2_def,
        EuclideanSpace.inner_single_right]; simp [nComp1, nComp1Vec]; norm_num
  rw [h1]
  refine euclid3_eq_toLp ?_ ?_ ?_
  · rw [localFrameIsoOfNormal_apply_zero, localFrameX_nComp2, PiLp.inner_apply, Fin.sum_univ_three]
    simp; norm_num
  · rw [localFrameIsoOfNormal_apply_one, localFrameY_nComp2, PiLp.inner_apply, Fin.sum_univ_three]
    simp
  · rw [localFrameIsoOfNormal_apply_two, PiLp.inner_apply, Fin.sum_univ_three]
    simp [nComp2, nComp2Vec]; norm_num

/-! ### 2. Unit shadowing system, conditional normal densities, and finite upper bounds -/

private def unitShadowingSystem : ShadowingSystem where
  twoPoint _ _ := 1
  onePoint _ := 1
  masking _ := 1
  hazard _ := 0
  twoPoint_nonneg _ _ := zero_le_one
  twoPoint_le_one _ _ := le_rfl
  onePoint_nonneg _ := zero_le_one
  onePoint_le_one _ := le_rfl
  masking_nonneg _ := zero_le_one
  masking_le_one _ := le_rfl
  hazard_nonneg _ := le_rfl

private theorem unitShadowingSystem_admissible : SingleScaleAdmissible unitShadowingSystem := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [HasShadowingLimits_def]
    exact ⟨fun _ ↦ tendsto_const_nhds, fun _ ↦ tendsto_const_nhds⟩
  · rw [HasTimeReversalSymmetry_def]; intro _; rfl
  · rw [HasShadowingReciprocity_def]; intro _ _; rfl
  · rw [HasCorrectedHazardRate_def]; intro _ τ _
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) τ = -1 * 0
    rw [deriv_const]; ring
  · rw [HasShadowingIntegralCondition_iff]; intro φr
    have hzero : (fun τ : ℝ ↦ unitShadowingSystem.twoPoint (ballisticState φr τ) φr *
        unitShadowingSystem.hazard (ballisticState φr τ)) = fun _ ↦ (0 : ℝ) := by
      ext τ; change (1 : ℝ) * 0 = 0; ring
    rw [recollisionProb_def, hzero, integral_zero]
    refine ⟨?_, integrableOn_zero⟩
    change (0 : ℝ) = 1 - 1; ring

private def compUniformCondDensity : ConditionalNormalDensity where
  toFun _ _ := (sphereArea 3)⁻¹
  measurable_toFun := measurable_const
  nonneg _ _ := inv_nonneg.mpr (sphereArea_pos (by omega)).le
  integrable _ := integrable_const _
  integral_eq_one _ := by
    rw [integral_const, smul_eq_mul, ← sphereArea_def]
    exact mul_inv_cancel₀ (sphereArea_pos (by omega)).ne'

private def compUniformVelCond : VelConditionalNormalDensity :=
  VelConditionalNormalDensity.ofVelIndependent compUniformCondDensity

private def stdE2CompSphere : UnitSphere 3 :=
  ⟨stdE2, mem_sphere_zero_iff_norm.mpr norm_stdE2⟩

private def dataOfCondDensity (p : ConditionalNormalDensity) : MultiscaleShadowingData 1 where
  systems _ := unitShadowingSystem
  condPdfs _ := VelConditionalNormalDensity.ofVelIndependent p
  nG := stdE2CompSphere

private def dataUnit (m : ℕ) : MultiscaleShadowingData m where
  systems _ := unitShadowingSystem
  condPdfs _ := compUniformVelCond
  nG := stdE2CompSphere

private theorem dataUnit_onePoint (m : ℕ) (k : Fin m) (φ : PhaseState) :
    ((dataUnit m).systems k).onePoint φ = 1 := rfl

private theorem dataUnit_masking (m : ℕ) (k : Fin m) (φ : PhaseState) :
    ((dataUnit m).systems k).masking φ = 1 := rfl

private theorem dataUnit_twoPoint (m : ℕ) (k : Fin m) (φ1 φ2 : PhaseState) :
    ((dataUnit m).systems k).twoPoint φ1 φ2 = 1 := rfl

private lemma unitData_cond12 (p : ConditionalNormalDensity) :
    HasMultiscaleShadowingCondition1 (dataOfCondDensity p) ∧
      HasMultiscaleShadowingCondition2 (dataOfCondDensity p) := by
  refine ⟨?_, ?_⟩
  · rw [hasMultiscaleShadowingCondition1_one_iff]
    exact unitShadowingSystem_admissible.2.2.1
  · rw [HasMultiscaleShadowingCondition2_def]
    intro φr nPrev
    have hhaz : ∀ τ : ℝ,
        multiscaleHazard (dataOfCondDensity p) (ballisticState φr τ) φr nPrev = 0 := fun τ ↦
      multiscaleHazard_eq_zero_of_unitShadowing (dataOfCondDensity p)
        (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _ _
    simp_rw [hhaz, neg_zero, mul_zero, integral_zero, multiscaleOnePointShadowing_one]
    change (0 : ℝ) = 1 - 1; ring

private theorem singleReflectionKernelENN_le_of_le {KL : PhaseKernel} {M : ℝ}
    (hM : 0 ≤ M) (hKL_le : ∀ a b, KL a b ≤ M)
    {pn : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    (hpn_nn : ∀ v nm, 0 ≤ pn v nm)
    (hpn_int : ∀ v, Integrable (pn v) (sphereMeasure 3))
    (φi φr : PhaseState) :
    singleReflectionKernelENN KL pn φi φr ≤ ENNReal.ofReal M := by
  rw [singleReflectionKernelENN_def]
  let qn : UnitSphere 3 → ℝ := pn φi.2.1
  have hqn_nn : ∀ nm, 0 ≤ qn nm := hpn_nn φi.2.1
  let Q := visibleFlux qn φi.2.1
  rcases eq_or_lt_of_le (visibleFlux_nonneg hqn_nn φi.2.1) with hQ0 | hQpos
  · have hz : ∀ nm : UnitSphere 3,
        ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nm) = 0 := fun nm ↦ by
      rw [singleReflectionIntegrand_def, show visibleFlux qn φi.2.1 = 0 from hQ0.symm, div_zero,
        mul_zero, zero_mul, ENNReal.ofReal_zero]
    have hfun : (fun nm : UnitSphere 3 ↦
        ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nm)) = fun _ ↦ 0 :=
      funext hz
    rw [hfun, lintegral_zero]
    exact bot_le
  · have hle : ∀ nm : UnitSphere 3,
        ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nm) ≤
          ENNReal.ofReal M *
            ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q) := fun nm ↦ by
      rw [← ENNReal.ofReal_mul hM]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [singleReflectionIntegrand_def]
      have hfac : 0 ≤ visibleFluxSmooth φi.2.1 nm.1 / Q * qn nm :=
        mul_nonneg (div_nonneg (visibleFluxSmooth_nonneg _ _) hQpos.le) (hqn_nn nm)
      calc KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
              (transformPhaseState (localFrameIsoOfNormal nm) φr) *
            (visibleFluxSmooth φi.2.1 nm.1 / visibleFlux qn φi.2.1) * qn nm
          = KL (transformPhaseState (localFrameIsoOfNormal nm) φi)
              (transformPhaseState (localFrameIsoOfNormal nm) φr) *
            (visibleFluxSmooth φi.2.1 nm.1 / Q * qn nm) := by ring
        _ ≤ M * (visibleFluxSmooth φi.2.1 nm.1 / Q * qn nm) :=
            mul_le_mul_of_nonneg_right (hKL_le _ _) hfac
        _ = M * (visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q) := by ring
    calc ∫⁻ nm, ENNReal.ofReal (singleReflectionIntegrand KL pn φi φr nm)
            ∂(sphereMeasure 3)
        ≤ ∫⁻ nm, ENNReal.ofReal M *
            ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q)
            ∂(sphereMeasure 3) := lintegral_mono hle
      _ = ENNReal.ofReal M *
            ∫⁻ nm, ENNReal.ofReal (visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q)
              ∂(sphereMeasure 3) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal M := by
          have hint : Integrable (fun nm : UnitSphere 3 ↦
              visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q) (sphereMeasure 3) :=
            (integrable_visibleFluxSmooth_mul hpn_int φi.2.1).div_const Q
          have hnn : ∀ nm : UnitSphere 3,
              0 ≤ visibleFluxSmooth φi.2.1 nm.1 * qn nm / Q := fun nm ↦
            div_nonneg (mul_nonneg (visibleFluxSmooth_nonneg _ _) (hqn_nn nm)) hQpos.le
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), integral_div,
            ← show visibleFlux qn φi.2.1 = ∫ nm, visibleFluxSmooth φi.2.1 nm.1 * qn nm
              ∂(sphereMeasure 3) from visibleFlux_def qn φi.2.1,
            div_self hQpos.ne', ENNReal.ofReal_one, mul_one]

private theorem unitSystem_scatteringOperatorENN_le (data : MultiscaleShadowingData 1)
    (hsys : data.systems 0 = unitShadowingSystem) {KL : PhaseKernel} {M : ℝ}
    (hM : 0 ≤ M) (hKL_le : ∀ a b, KL a b ≤ M) (φi φr : PhaseState) :
    scatteringOperatorENN data (fun _ ↦ 1) KL φi φr ≤ ENNReal.ofReal M := by
  have h1p : ∀ φ, (data.systems 0).onePoint φ = 1 := fun φ ↦ by rw [hsys]; rfl
  have hmask : ∀ φ, (data.systems 0).masking φ = 1 := fun φ ↦ by rw [hsys]; rfl
  have h2p : ∀ k φ1 φ2, (data.systems k).twoPoint φ1 φ2 = 1 := fun k φ1 φ2 ↦ by
    rw [Fin.eq_zero k, hsys]; rfl
  have h1p' : ∀ k φ, (data.systems k).onePoint φ = 1 := fun k φ ↦ by
    rw [Fin.eq_zero k]; exact h1p φ
  have hmask' : ∀ k φ, (data.systems k).masking φ = 1 := fun k φ ↦ by
    rw [Fin.eq_zero k]; exact hmask φ
  have hhaz : ∀ φr τ nPrev, 0 ≤ τ →
      multiscaleHazard data (ballisticState φr τ) φr nPrev = 0 := fun φr τ nPrev _ ↦
    multiscaleHazard_eq_zero_of_unitShadowing data h2p h1p' hmask' _ _ _
  rw [scatteringOperator_one_eq_singleReflection_of_zeroHazard data KL hhaz h1p hmask]
  exact singleReflectionKernelENN_le_of_le hM hKL_le
    (fun v nm ↦ (data.condPdfs 0).apply_nonneg nm data.nG v)
    (fun v ↦ (data.condPdfs 0).integrable data.nG v) φi φr

/-! ### 3. Slope-induced upper-hemisphere normal density (`slopeCauchy2D`) -/

/-- Two-dimensional isotropic slope probability density `p_s(s) = π⁻¹ (1 + ‖s‖²)⁻²` on `ℝ²`. -/
def slopeCauchy2D (s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.pi⁻¹ * (1 + ‖s‖ ^ 2)⁻¹ ^ 2

/-- Definitional unfolding of `slopeCauchy2D`. -/
theorem slopeCauchy2D_def (s : EuclideanSpace ℝ (Fin 2)) :
    slopeCauchy2D s = Real.pi⁻¹ * (1 + ‖s‖ ^ 2)⁻¹ ^ 2 := by
  rw [slopeCauchy2D]

private def slopeCauchyRad (r : ℝ) : ℝ :=
  Real.pi⁻¹ * (1 + r ^ 2)⁻¹ ^ 2

private lemma slopeCauchyRad_deriv (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(2 * Real.pi)⁻¹ * (1 + x ^ 2)⁻¹)
      (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) • slopeCauchyRad r) r := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by simpa using hsq.const_add 1
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (-(2 * r) / (1 + r ^ 2) ^ 2) r :=
    h1.inv (by positivity)
  refine (hinv.const_mul (-(2 * Real.pi)⁻¹)).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpos : 1 + r ^ 2 ≠ 0 := by positivity
  simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul,
    slopeCauchyRad]
  field_simp [hpi, hpos]

private lemma slopeCauchyRad_tendsto :
    Tendsto (fun x : ℝ ↦ -(2 * Real.pi)⁻¹ * (1 + x ^ 2)⁻¹) atTop (𝓝 0) := by
  have htop : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun x : ℝ ↦ (by nlinarith : x ≤ 1 + x ^ 2)) tendsto_id
  simpa using (tendsto_const_nhds (x := -(2 * Real.pi)⁻¹)).mul
    (tendsto_inv_atTop_zero.comp htop)

/-- Integrability of `slopeCauchy2D` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_slopeCauchy2D : Integrable slopeCauchy2D := by
  have hfun : slopeCauchy2D = fun s : EuclideanSpace ℝ (Fin 2) ↦ slopeCauchyRad ‖s‖ := by
    ext s; simp [slopeCauchy2D_def, slopeCauchyRad]
  rw [hfun, integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
  refine integrableOn_Ioi_deriv_of_nonneg
    (slopeCauchyRad_deriv 0).continuousAt.continuousWithinAt
    (fun r _ ↦ slopeCauchyRad_deriv r) (fun r hr ↦ ?_) slopeCauchyRad_tendsto
  have hr0 : 0 ≤ r := hr.out.le
  have hrad_nn : 0 ≤ slopeCauchyRad r := by rw [slopeCauchyRad]; positivity
  exact smul_nonneg (pow_nonneg hr0 _) hrad_nn

/-- Normalization `∫ s : ℝ², slopeCauchy2D s = 1`. -/
theorem integral_slopeCauchy2D :
    ∫ s : EuclideanSpace ℝ (Fin 2), slopeCauchy2D s = 1 := by
  have hfun : slopeCauchy2D = fun s : EuclideanSpace ℝ (Fin 2) ↦ slopeCauchyRad ‖s‖ := by
    ext s; simp [slopeCauchy2D_def, slopeCauchyRad]
  rw [hfun, integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2))) slopeCauchyRad]
  have hint_rad : ∫ y in Ioi (0 : ℝ),
      y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1) • slopeCauchyRad y =
      (2 * Real.pi)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg
      (slopeCauchyRad_deriv 0).continuousAt.continuousWithinAt
      (fun r _ ↦ slopeCauchyRad_deriv r)
      (fun r hr ↦ smul_nonneg (pow_nonneg hr.out.le _) (by rw [slopeCauchyRad]; positivity))
      slopeCauchyRad_tendsto]
    norm_num
  have harea : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = 2 * Real.pi := by
    rw [← Measure.toSphere_real_apply_univ, ← sphereMeasure_def, ← sphereArea_def,
      sphereArea_two]
  rw [hint_rad, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, harea]
  exact mul_inv_cancel₀ (by positivity)

/-- Upper-hemisphere normal PDF `p_n(n) = π⁻¹ max (n 2) 0` on `S²` induced by `slopeCauchy2D`. -/
def upperHemisphereNormalFun (n : UnitSphere 3) : ℝ :=
  Real.pi⁻¹ * max (n.1 2) 0

/-- Definitional unfolding of `upperHemisphereNormalFun`. -/
theorem upperHemisphereNormalFun_def (n : UnitSphere 3) :
    upperHemisphereNormalFun n = Real.pi⁻¹ * max (n.1 2) 0 := by
  rw [upperHemisphereNormalFun]

/-- Exact height-surface Jacobian pushforward identity relating `upperHemisphereNormalFun` to
`slopeCauchy2D` via `(n 2)⁻¹ ^ 3` (`s = (-n₀/n₂, -n₁/n₂)`). -/
theorem upperHemisphereNormalFun_eq_slopePushforward (n : UnitSphere 3) :
    upperHemisphereNormalFun n =
      if 0 < n.1 2 then
        (n.1 2)⁻¹ ^ 3 * slopeCauchy2D (WithLp.toLp 2 ![-n.1 0 / n.1 2, -n.1 1 / n.1 2])
      else 0 := by
  rw [upperHemisphereNormalFun_def]
  split_ifs with hz
  · have hmax : max (n.1 2) 0 = n.1 2 := max_eq_left hz.le
    have hnorm_sq : ‖WithLp.toLp 2 ![-n.1 0 / n.1 2, -n.1 1 / n.1 2]‖ ^ 2 =
        (n.1 0 ^ 2 + n.1 1 ^ 2) / (n.1 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
        norm_div, norm_neg, Real.norm_eq_abs, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      simp_rw [div_pow, sq_abs]
      ring
    have hsph : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp n.2
      have h2 : ‖n.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
      simpa using h2
    have hne : n.1 2 ≠ 0 := hz.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1 : 1 + (n.1 0 ^ 2 + n.1 1 ^ 2) / n.1 2 ^ 2 = (n.1 2 ^ 2)⁻¹ := by
      field_simp [hne]
      linear_combination hsph
    rw [hmax, slopeCauchy2D_def, hnorm_sq, h1, inv_inv]
    field_simp [hne, hpi]
  · rw [max_eq_right (not_lt.mp hz), mul_zero]

private lemma radial_Iio_one_integral :
    Integrable (fun r : Ioi (0 : ℝ) ↦ (Set.Iio (1 : ℝ)).indicator (fun y : ℝ ↦ y) r.1)
      (Measure.volumeIoiPow 2) ∧
      (∫ r : Ioi (0 : ℝ),
        (Set.Iio (1 : ℝ)).indicator (fun y : ℝ ↦ y) r.1 ∂(Measure.volumeIoiPow 2)) = 1 / 4 := by
  let g : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun z ↦ z ^ 3)
  have hpow : IntegrableOn (fun y : ℝ ↦ y ^ 3) (Ioo (0 : ℝ) 1) :=
    ((continuous_pow 3).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hg_int : Integrable g := (integrable_indicator_iff measurableSet_Ioo).mpr hpow
  have hrad_int : IntegrableOn (fun y : ℝ ↦ y ^ 2 * (Set.Iio (1 : ℝ)).indicator (fun z ↦ z) y)
      (Ioi (0 : ℝ)) := by
    refine hg_int.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    by_cases hy1 : y < 1
    · have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, hy1⟩
      simp [g, hy1, hy01]; ring
    · have hy01 : y ∉ Ioo (0 : ℝ) 1 := fun h ↦ hy1 h.2
      simp [g, hy1, hy01]
  have hmeas_w : Measurable (fun r : Ioi (0 : ℝ) ↦ Real.toNNReal (r.1 ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).real_toNNReal
  have hmeas_enn : Measurable (fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.1 ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const 2)
  refine ⟨?_, ?_⟩
  · rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hmeas_enn (by simp)]
    refine (integrableOn_iff_comap_subtypeVal measurableSet_Ioi
      (f := fun y : ℝ ↦ (ENNReal.ofReal (y ^ 2)).toReal •
        (Set.Iio (1 : ℝ)).indicator (fun z ↦ z) y)).mp ?_
    refine hrad_int.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg hy.le 2)]
  · simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul hmeas_w,
      integral_subtype_comap measurableSet_Ioi
        (fun a : ℝ ↦ Real.toNNReal (a ^ 2) • (Set.Iio (1 : ℝ)).indicator (fun z ↦ z) a),
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hy.out.le 2), smul_eq_mul]]
    have hrew : ∫ y in Ioi (0 : ℝ), y ^ 2 * (Set.Iio (1 : ℝ)).indicator (fun z : ℝ ↦ z) y =
        ∫ y in Ioo (0 : ℝ) 1, y ^ 3 := by
      have hsub : ∀ y : ℝ, y ^ 2 * (Set.Iio (1 : ℝ)).indicator (fun z : ℝ ↦ z) y =
          (Set.Iio (1 : ℝ)).indicator (fun z : ℝ ↦ z ^ 3) y := fun y ↦ by
        by_cases hy : y ∈ Set.Iio (1 : ℝ)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
      simp_rw [hsub]
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    rw [hrew, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num

private lemma integral_ball_max_polar :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun x ↦ max (x 2) 0) x =
      (∫ n : UnitSphere 3, max (n.1 2) 0 ∂(sphereMeasure 3)) * (1 / 4 : ℝ) := by
  let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun x ↦ max (x 2) 0)
  have hcompl : ∫ x : EuclideanSpace ℝ (Fin 3), F x =
      ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        F x.1 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) := by
    have hs : MeasurableSet ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ :
        Set (EuclideanSpace ℝ (Fin 3))) := (measurableSet_singleton _).compl
    exact ((integral_subtype_comap (μ := volume) hs F).trans
      (by rw [restrict_compl_singleton])).symm
  let e : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ
      (UnitSphere 3 × Ioi (0 : ℝ)) :=
    homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))
  have hmp : MeasurePreserving e ((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑))
      ((sphereMeasure 3).prod (Measure.volumeIoiPow 2)) := by
    simpa [sphereMeasure_def, finrank_euclideanSpace_fin] using
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
  have hcomp_eq :
      (fun x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ↦ F x.1) =
        fun x ↦ F (e.symm (e x)).1 := by
    ext x; simp
  have hpolar :
      ∫ x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
          F x.1 ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap (↑)) =
        ∫ q : UnitSphere 3 × Ioi (0 : ℝ), F (e.symm q).1
          ∂((sphereMeasure 3).prod (Measure.volumeIoiPow 2)) := by
    rw [hcomp_eq]
    exact hmp.integral_comp (Homeomorph.measurableEmbedding e) (fun q ↦ F (e.symm q).1)
  have hprod_eq : (fun q : UnitSphere 3 × Ioi (0 : ℝ) ↦ F (e.symm q).1) =
      fun q ↦ max (q.1.1 2) 0 * (Set.Iio (1 : ℝ)).indicator (fun y : ℝ ↦ y) q.2.1 := by
    ext ⟨n, r⟩
    have hcoe : (e.symm (n, r) : EuclideanSpace ℝ (Fin 3)) = r.1 • n.1 := rfl
    have hr_pos : 0 < r.1 := r.2
    have hnorm : ‖r.1 • n.1‖ = r.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp n.2, mul_one]
    have hmem : r.1 • n.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      r.1 ∈ Set.Iio (1 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right, hnorm, Set.mem_Iio]
    dsimp only [F]
    rw [hcoe]
    by_cases hr1 : r.1 ∈ Set.Iio (1 : ℝ)
    · rw [Set.indicator_of_mem (hmem.mpr hr1), Set.indicator_of_mem hr1, PiLp.smul_apply,
        smul_eq_mul]
      rcases le_or_gt (n.1 2) 0 with hle | hlt
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr_pos.le hle),
          max_eq_right hle, zero_mul]
      · rw [max_eq_left (mul_pos hr_pos hlt).le, max_eq_left hlt.le, mul_comm]
    · rw [Set.indicator_of_notMem (fun h ↦ hr1 (hmem.mp h)), Set.indicator_of_notMem hr1,
        mul_zero]
  have h1_int : Integrable (fun n : UnitSphere 3 ↦ max (n.1 2) 0) (sphereMeasure 3) := by
    have hc : Continuous (fun n : UnitSphere 3 ↦ max (n.1 2) 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).max
        continuous_const
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨h2_int, h2_val⟩ := radial_Iio_one_integral
  rw [hcompl, hpolar, hprod_eq,
    integral_prod_mul (f := fun n : UnitSphere 3 ↦ max (n.1 2) 0)
      (g := fun r : Ioi (0 : ℝ) ↦ (Set.Iio (1 : ℝ)).indicator (fun y : ℝ ↦ y) r.1),
    h2_val]

private lemma integral_ball_max_cartesian :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun x ↦ max (x 2) 0) x =
      Real.pi / 4 := by
  let F : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun x ↦ max (x 2) 0)
  have hF_int : Integrable F := by
    refine (integrable_indicator_iff measurableSet_ball).mpr ?_
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ max (x 2) 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).max continuous_const
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  let e3 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  let e2 := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  let Φ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    (e3.trans eSplit).trans ((MeasurableEquiv.refl ℝ).prodCongr e2)
  have hmp3 : MeasurePreserving e3 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmpSplit : MeasurePreserving eSplit volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hmp2 : MeasurePreserving e2 volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hmpProd : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr e2)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod hmp2
  have hmpΦ : MeasurePreserving Φ volume (volume.prod volume) := by
    have h12 : MeasurePreserving (e3.trans eSplit) volume (volume.prod volume) :=
      ⟨(e3.trans eSplit).measurable, by
        rw [← Measure.volume_eq_prod]
        exact (hmpSplit.comp hmp3).map_eq⟩
    exact hmpProd.comp h12
  have hsymm_apply : ∀ (z : ℝ) (xy : EuclideanSpace ℝ (Fin 2)),
      Φ.symm (z, xy) = vec3OfXY xy z := fun z xy ↦ by
    ext i
    change ((eSplit.symm (z, e2.symm xy)) i) = vec3OfXY xy z i
    fin_cases i
    · change eSplit.symm (z, e2.symm xy) ((2 : Fin 3).succAbove 0) = vec3OfXY xy z 0
      simp only [eSplit, e2, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.coe_toLp_symm, vec3OfXY_zero]
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 z xy.ofLp 0
    · change eSplit.symm (z, e2.symm xy) ((2 : Fin 3).succAbove 1) = vec3OfXY xy z 1
      simp only [eSplit, e2, MeasurableEquiv.piFinSuccAbove_symm_apply,
        MeasurableEquiv.coe_toLp_symm, vec3OfXY_one]
      exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) 2 z xy.ofLp 1
    · simp [eSplit]
  have hnorm3 : ∀ (z : ℝ) (xy : EuclideanSpace ℝ (Fin 2)),
      ‖vec3OfXY xy z‖ ^ 2 = ‖xy‖ ^ 2 + z ^ 2 := fun z xy ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hΦ_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ F (Φ.symm p))
      (volume.prod volume) :=
    (hmpΦ.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hF_int
  have hinner : ∀ z : ℝ,
      (∫ xy : EuclideanSpace ℝ (Fin 2), F (vec3OfXY xy z)) =
        (Set.Ioo (0 : ℝ) 1).indicator (fun z ↦ z * (Real.pi * (1 - z ^ 2))) z := fun z ↦ by
    by_cases hz : z ∈ Set.Ioo (0 : ℝ) 1
    · have hz0 : 0 < z := hz.1
      have hz1 : z < 1 := hz.2
      have hr2_pos : 0 < 1 - z ^ 2 := by nlinarith
      let r : ℝ := Real.sqrt (1 - z ^ 2)
      have hslice : (fun xy : EuclideanSpace ℝ (Fin 2) ↦ F (vec3OfXY xy z)) =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r).indicator (fun _ ↦ z) := by
        ext xy
        have hmem : vec3OfXY xy z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
            xy ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
          rw [Metric.mem_ball, dist_zero_right, Metric.mem_ball, dist_zero_right]
          constructor
          · intro hlt
            have hlt2 : ‖vec3OfXY xy z‖ ^ 2 < 1 := by
              nlinarith [norm_nonneg (vec3OfXY xy z)]
            rw [hnorm3] at hlt2
            exact Real.lt_sqrt_of_sq_lt (by linarith)
          · intro hlt
            have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
            have hlt2 : ‖xy‖ ^ 2 < 1 - z ^ 2 := by
              rw [← Real.sq_sqrt hr2_pos.le]
              nlinarith [norm_nonneg xy]
            have h32 : ‖vec3OfXY xy z‖ ^ 2 < 1 := by rw [hnorm3]; linarith
            nlinarith [norm_nonneg (vec3OfXY xy z)]
        dsimp only [F]
        by_cases hxy : xy ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
        · rw [Set.indicator_of_mem (hmem.mpr hxy), Set.indicator_of_mem hxy]
          simp [vec3OfXY_two, max_eq_left hz0.le]
        · rw [Set.indicator_of_notMem (fun h ↦ hxy (hmem.mp h)), Set.indicator_of_notMem hxy]
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = Real.pi * (1 - z ^ 2) := by
        rw [Measure.real, EuclideanSpace.volume_ball]
        have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
        have hGamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num
        rw [Fintype.card_fin, Nat.cast_ofNat, hGamma, div_one, Real.sq_sqrt Real.pi_pos.le,
          ← ENNReal.ofReal_pow hr_nn, ← ENNReal.ofReal_mul (pow_nonneg hr_nn 2),
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr_nn 2) Real.pi_pos.le),
          Real.sq_sqrt hr2_pos.le, mul_comm]
      rw [hslice, integral_indicator_const _ measurableSet_ball, smul_eq_mul, hvol,
        Set.indicator_of_mem hz, mul_comm]
    · have hzero : ∀ xy : EuclideanSpace ℝ (Fin 2), F (vec3OfXY xy z) = 0 := fun xy ↦ by
        dsimp only [F]
        rcases le_or_gt z 0 with hz0 | hz0
        · by_cases hmem : vec3OfXY xy z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 <;>
            simp [hmem, max_eq_right hz0]
        · have hz1 : 1 ≤ z := by
            by_contra hlt
            exact hz ⟨hz0, not_le.mp hlt⟩
          have hnot : vec3OfXY xy z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            rw [Metric.mem_ball, dist_zero_right]
            intro hlt
            have h32 : ‖vec3OfXY xy z‖ ^ 2 < 1 := by
              nlinarith [norm_nonneg (vec3OfXY xy z)]
            rw [hnorm3] at h32
            nlinarith [sq_nonneg ‖xy‖]
          simp [hnot]
      simp_rw [hzero]
      rw [integral_zero, Set.indicator_of_notMem hz]
  rw [← hmpΦ.symm.integral_comp' F, integral_prod _ hΦ_int]
  simp_rw [hsymm_apply, hinner]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t ^ 2 - Real.pi / 4 * t ^ 4)
        (z * (Real.pi * (1 - z ^ 2))) z := fun z _ ↦ by
    have hd := ((hasDerivAt_pow 2 z).const_mul (Real.pi / 2)).sub
      ((hasDerivAt_pow 4 z).const_mul (Real.pi / 4))
    refine hd.congr_deriv ?_
    ring
  have hint_ivl : IntervalIntegrable (fun z : ℝ ↦ z * (Real.pi * (1 - z ^ 2))) volume 0 1 :=
    (continuous_id.mul (continuous_const.mul
      (continuous_const.sub (continuous_pow 2)))).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl]
  ring

/-- Normalization `∫ n : S², upperHemisphereNormalFun n = 1`. -/
theorem integral_upperHemisphereNormalFun :
    ∫ n : UnitSphere 3, upperHemisphereNormalFun n ∂(sphereMeasure 3) = 1 := by
  have heq : (∫ n : UnitSphere 3, max (n.1 2) 0 ∂(sphereMeasure 3)) * (1 / 4 : ℝ) =
      Real.pi / 4 :=
    integral_ball_max_polar.symm.trans integral_ball_max_cartesian
  have hmax_int : ∫ n : UnitSphere 3, max (n.1 2) 0 ∂(sphereMeasure 3) = Real.pi := by
    linarith
  have hfun : upperHemisphereNormalFun = fun n : UnitSphere 3 ↦ Real.pi⁻¹ * max (n.1 2) 0 := by
    ext n; exact upperHemisphereNormalFun_def n
  rw [hfun, integral_const_mul, hmax_int]
  exact inv_mul_cancel₀ Real.pi_pos.ne'

/-- Height-surface-induced upper-hemisphere conditional normal PDF
`p_n(nCurr | nPrev) = π⁻¹ max (nCurr 2) 0` on `S²`. -/
def slopeInducedUpperCondDensity : ConditionalNormalDensity where
  toFun nCurr _ := upperHemisphereNormalFun nCurr
  measurable_toFun := by
    have hcont : Continuous (fun q : UnitSphere 3 × UnitSphere 3 ↦
        upperHemisphereNormalFun q.1) := by
      have hfun : (fun q : UnitSphere 3 × UnitSphere 3 ↦ upperHemisphereNormalFun q.1) =
          fun q ↦ Real.pi⁻¹ * max (q.1.1 2) 0 := by
        ext q; exact upperHemisphereNormalFun_def q.1
      rw [hfun]
      exact continuous_const.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
          (continuous_subtype_val.comp continuous_fst)).max continuous_const)
    exact hcont.measurable
  nonneg nCurr _ := by
    rw [upperHemisphereNormalFun_def]
    exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (le_max_right _ _)
  integrable _ := by
    have hcont : Continuous upperHemisphereNormalFun := by
      have hfun : upperHemisphereNormalFun = fun n : UnitSphere 3 ↦ Real.pi⁻¹ * max (n.1 2) 0 := by
        ext n; exact upperHemisphereNormalFun_def n
      rw [hfun]
      exact continuous_const.mul
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).max
          continuous_const)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  integral_eq_one _ := integral_upperHemisphereNormalFun

/-- Pointwise evaluation of `slopeInducedUpperCondDensity`. -/
@[simp]
theorem slopeInducedUpperCondDensity_apply (nCurr nPrev : UnitSphere 3) :
    slopeInducedUpperCondDensity nCurr nPrev = upperHemisphereNormalFun nCurr := by
  rw [slopeInducedUpperCondDensity]

/-! ### 4. Vanishing of any single composite operator on `(φi0, φr0)` -/

private def φi0 : PhaseState := (0, -stdE2, 0)
private def φr0 : PhaseState := (0, (2 : ℝ) • stdE2, 5 / 4)

private theorem multiscaleBounceEvalENN_zero_weight {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) :
    ∀ (k : ℕ) (φi φr : PhaseState),
      multiscaleBounceEvalENN hm data ML compKernel k φi φr (fun _ ↦ 0) = 0
  | 0, φi, φr => by rw [multiscaleBounceEvalENN_zero]; simp
  | k + 1, φi, φrNext => by
      rw [multiscaleBounceEvalENN_succ]
      have hstep : ∀ φrPrev nPrev,
          multiscaleOperatorStepENN hm data ML compKernel φrPrev nPrev φrNext (fun _ ↦ 0) = 0 :=
        fun φrPrev nPrev ↦ by rw [multiscaleOperatorStepENN_def]; simp
      simp_rw [hstep]
      rw [show (fun φrPrev ↦ multiscaleBounceEvalENN hm data ML compKernel k φi φrPrev
          (fun _ ↦ 0)) = fun _ ↦ 0 from funext fun φrPrev ↦
        multiscaleBounceEvalENN_zero_weight hm data ML k φi φrPrev, lintegral_zero]

private theorem multiscaleBounceEvalENN_eq_zero_of_time_le {m : ℕ} (hm : 0 < m)
    (data : MultiscaleShadowingData m) (ML : PhaseState → ℝ) :
    ∀ (k : ℕ) (φi φr : PhaseState) (g : (Fin m → UnitSphere 3) → ℝ≥0∞),
      φr.2.2 ≤ φi.2.2 + (k + 1 : ℝ) →
      multiscaleBounceEvalENN hm data ML compKernel k φi φr g = 0
  | 0, φi, φr, g, hle => by
      rw [multiscaleBounceEvalENN_zero]
      have hker : ∀ n : Fin m → UnitSphere 3,
          multiscaleStepKernelENN hm data ML compKernel φi n φr = 0 := fun n ↦ by
        rw [multiscaleStepKernelENN_def]
        have hint : ∀ nm : UnitSphere 3,
            multiscaleStepIntegrandENN hm data ML compKernel φi n φr nm = 0 := fun nm ↦ by
          rw [multiscaleStepIntegrandENN_def]
          have hcomp : compKernel (transformPhaseState (localFrameIsoOfNormal nm) φi)
              (transformPhaseState (localFrameIsoOfNormal nm) φr) = 0 :=
            compKernel_eq_zero_of_time_le (by simpa [transformPhaseState_def] using hle)
          simp [hcomp]
        simp_rw [hint, lintegral_zero]
      simp_rw [hker, mul_zero, zero_mul, lintegral_zero]
  | k + 1, φi, φrNext, g, hle => by
      rw [multiscaleBounceEvalENN_succ]
      have hterm : ∀ φrPrev : PhaseState,
          multiscaleBounceEvalENN hm data ML compKernel k φi φrPrev
            (fun nPrev ↦ multiscaleOperatorStepENN hm data ML compKernel φrPrev nPrev φrNext g) =
          0 := fun φrPrev ↦ by
        rcases le_or_gt φrPrev.2.2 (φi.2.2 + (k + 1 : ℝ)) with hprev | hprev
        · exact multiscaleBounceEvalENN_eq_zero_of_time_le hm data ML k φi φrPrev _ hprev
        · have hstep : ∀ nPrev,
              multiscaleOperatorStepENN hm data ML compKernel φrPrev nPrev φrNext g = 0 :=
            fun nPrev ↦ by
              rw [multiscaleOperatorStepENN_def]
              refine setLIntegral_eq_zero measurableSet_Ici fun τ hτ ↦ ?_
              have hτ0 : 0 ≤ τ := hτ
              have hker : ∀ nNext,
                  multiscaleStepKernelENN hm data ML compKernel (ballisticState φrPrev τ) nNext
                    φrNext = 0 := fun nNext ↦ by
                rw [multiscaleStepKernelENN_def]
                have hint : ∀ nm : UnitSphere 3,
                    multiscaleStepIntegrandENN hm data ML compKernel (ballisticState φrPrev τ)
                      nNext φrNext nm = 0 := fun nm ↦ by
                  rw [multiscaleStepIntegrandENN_def]
                  have htime : (transformPhaseState (localFrameIsoOfNormal nm) φrNext).2.2 ≤
                      (transformPhaseState (localFrameIsoOfNormal nm)
                        (ballisticState φrPrev τ)).2.2 + 1 := by
                    simp only [transformPhaseState_snd, ballisticState_snd]
                    have : (k + 1 : ℝ) + 1 = ((k + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
                    linarith
                  simp [compKernel_eq_zero_of_time_le htime]
                simp_rw [hint, lintegral_zero]
              simp_rw [hker, zero_mul, lintegral_zero, mul_zero]; rfl
          simp_rw [hstep]
          exact multiscaleBounceEvalENN_zero_weight hm data ML k φi φrPrev
      simp_rw [hterm, lintegral_zero]

private theorem composite_vanishes_on_witness (m : ℕ) (data12 : MultiscaleShadowingData m) :
    scatteringOperator data12 (fun _ ↦ 1) compKernel φi0 φr0 = 0 := by
  cases m with
  | zero =>
      rw [scatteringOperator_zero_eq data12 (fun _ ↦ 1) compKernel
        (compKernel_nonneg.apply φi0 φr0)]
      exact compKernel_eq_zero_of_unit_neg_coord0_nonpos
        (by simp [φi0, norm_stdE2])
        (by simp [φi0, stdE2_apply])
        (by simp [φr0, stdE2_apply])
  | succ r =>
      have hm : 0 < r + 1 := Nat.succ_pos r
      have hterm0 : multiscaleOperatorTermENN hm data12 (fun _ ↦ 1) compKernel 0 φi0 φr0 = 0 := by
        rw [multiscaleOperatorTermENN_zero]
        have hker : ∀ n : Fin (r + 1) → UnitSphere 3,
            multiscaleStepKernelENN hm data12 (fun _ ↦ 1) compKernel φi0 n φr0 = 0 := fun n ↦ by
          rw [multiscaleStepKernelENN_def]
          have hint : ∀ nm : UnitSphere 3,
              multiscaleStepIntegrandENN hm data12 (fun _ ↦ 1) compKernel φi0 n φr0 nm = 0 :=
            fun nm ↦ by
              rw [multiscaleStepIntegrandENN_def]
              rcases le_or_gt 0 ⟪φi0.2.1, nm.1⟫_ℝ with hge | hlt
              · simp [visibleFluxSmooth_eq_zero_of_nonneg hge]
              · have hnorm : ‖(transformPhaseState (localFrameIsoOfNormal nm) φi0).2.1‖ = 1 := by
                  simp [φi0, transformPhaseState_snd, norm_stdE2]
                have ha2 : (transformPhaseState (localFrameIsoOfNormal nm) φi0).2.1 2 < 0 := by
                  rw [transformPhaseState_snd, localFrameIsoOfNormal_apply_two]
                  simpa [φi0, real_inner_comm] using hlt
                have hb0 : (transformPhaseState (localFrameIsoOfNormal nm) φr0).2.1 0 ≤ 0 := by
                  rw [transformPhaseState_snd]
                  exact localFrameIsoOfNormal_two_smul_stdE2_zero_nonpos nm
                simp [compKernel_eq_zero_of_unit_neg_coord0_nonpos hnorm ha2 hb0]
          simp_rw [hint, lintegral_zero]
        simp_rw [hker, mul_zero, zero_mul, lintegral_zero]
      have hterms : ∀ k : ℕ,
          multiscaleOperatorTermENN hm data12 (fun _ ↦ 1) compKernel k φi0 φr0 = 0 := fun k ↦ by
        cases k with
        | zero => exact hterm0
        | succ k' =>
            rw [multiscaleOperatorTermENN_def]
            refine multiscaleBounceEvalENN_eq_zero_of_time_le hm data12 _ (k' + 1) φi0 φr0 _ ?_
            have hk0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
            simp only [φi0, φr0]
            push_cast
            linarith
      rw [scatteringOperator_def, scatteringOperatorENN_pos_eq hm]
      simp_rw [hterms, tsum_zero, ENNReal.toReal_zero]

/-! ### 5. Continuity of `localFrameIsoOfNormal` and strict positivity of iterated operator -/

private theorem continuous_euclidCross_stdE2 :
    Continuous (fun n : UnitSphere 3 ↦ euclidCross n.1 stdE2) := by
  have heq : (fun n : UnitSphere 3 ↦ euclidCross n.1 stdE2) = fun n ↦
      WithLp.toLp 2 (n.1.ofLp ⨯₃ stdE2.ofLp) := by
    funext n; ext i; simp [euclidCross_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp only [cross_apply, stdE2_apply]
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).mul
      continuous_const |>.sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).mul
        continuous_const)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).mul
      continuous_const |>.sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).mul
        continuous_const)
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val).mul
      continuous_const |>.sub
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtype_val).mul
        continuous_const)

/-- Continuity of `localFrameX` on unit normals away from `±stdE2`. -/
theorem continuousAt_localFrameX {n0 : UnitSphere 3}
    (hcross : euclidCross n0.1 stdE2 ≠ 0) :
    ContinuousAt (fun n : UnitSphere 3 ↦ localFrameX n.1) n0 := by
  let U : Set (UnitSphere 3) := {n | euclidCross n.1 stdE2 ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_euclidCross_stdE2
  let f : UnitSphere 3 → EuclideanSpace ℝ (Fin 3) := fun n ↦
    -(‖stdE2 - ⟪stdE2, n.1⟫_ℝ • n.1‖⁻¹ • (stdE2 - ⟪stdE2, n.1⟫_ℝ • n.1))
  have hf_eq : (fun n : UnitSphere 3 ↦ localFrameX n.1) =ᶠ[𝓝 n0] f := by
    filter_upwards [hU_open.mem_nhds hcross] with n hn
    have hn' : euclidCross n.1 stdE2 ≠ 0 := hn
    rw [localFrameX_def, ite_eq_left_iff.mpr fun h ↦ absurd hn' h]
  have hperp_ne : stdE2 - ⟪stdE2, n0.1⟫_ℝ • n0.1 ≠ 0 := by
    intro h0
    have he2 : stdE2 = ⟪stdE2, n0.1⟫_ℝ • n0.1 := sub_eq_zero.mp h0
    apply hcross
    rw [he2]
    ext i; fin_cases i <;> simp [euclidCross_apply]
  have hg : Continuous (fun n : UnitSphere 3 ↦ stdE2 - ⟪stdE2, n.1⟫_ℝ • n.1) :=
    continuous_const.sub ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).smul
      continuous_subtype_val)
  have hf_cont : ContinuousAt f n0 :=
    (((hg.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hperp_ne)).smul
      hg.continuousAt).neg)
  exact hf_cont.congr hf_eq.symm

/-- Continuity of `localFrameY` on unit normals away from `±stdE2`. -/
theorem continuousAt_localFrameY {n0 : UnitSphere 3}
    (hcross : euclidCross n0.1 stdE2 ≠ 0) :
    ContinuousAt (fun n : UnitSphere 3 ↦ localFrameY n.1) n0 := by
  have heq : (fun n : UnitSphere 3 ↦ localFrameY n.1) = fun n ↦
      WithLp.toLp 2 (n.1.ofLp ⨯₃ (localFrameX n.1).ofLp) := by
    funext n; ext i; rw [localFrameY_def]; simp [euclidCross_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ ?_)
  have hn : ∀ j : Fin 3, ContinuousAt (fun n : UnitSphere 3 ↦ n.1 j) n0 := fun j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp continuous_subtype_val).continuousAt
  have hx : ∀ j : Fin 3, ContinuousAt (fun n : UnitSphere 3 ↦ localFrameX n.1 j) n0 := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).continuousAt.comp
      (continuousAt_localFrameX hcross)
  fin_cases i <;> simp only [cross_apply]
  · exact ((hn 1).mul (hx 2)).sub ((hn 2).mul (hx 1))
  · exact ((hn 2).mul (hx 0)).sub ((hn 0).mul (hx 2))
  · exact ((hn 0).mul (hx 1)).sub ((hn 1).mul (hx 0))

/-- Continuity of `(n, v) ↦ localFrameIsoOfNormal n v` away from `n = ±stdE2`. -/
theorem continuousAt_localFrameIso_comp {α : Type*} [TopologicalSpace α]
    {a0 : α} {n : α → UnitSphere 3} {v : α → EuclideanSpace ℝ (Fin 3)}
    (hn : ContinuousAt n a0) (hv : ContinuousAt v a0)
    (hcross : euclidCross (n a0).1 stdE2 ≠ 0) :
    ContinuousAt (fun a ↦ localFrameIsoOfNormal (n a) (v a)) a0 := by
  have heq : (fun a ↦ localFrameIsoOfNormal (n a) (v a)) = fun a ↦
      WithLp.toLp 2
        ![⟪localFrameX (n a).1, v a⟫_ℝ, ⟪localFrameY (n a).1, v a⟫_ℝ, ⟪(n a).1, v a⟫_ℝ] := by
    ext a i; fin_cases i <;> simp
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ ?_)
  have hx : ContinuousAt (fun a ↦ localFrameX (n a).1) a0 :=
    (continuousAt_localFrameX hcross).comp hn
  have hy : ContinuousAt (fun a ↦ localFrameY (n a).1) a0 :=
    (continuousAt_localFrameY hcross).comp hn
  have hz : ContinuousAt (fun a ↦ (n a).1) a0 := continuous_subtype_val.continuousAt.comp hn
  fin_cases i
  · exact hx.inner hv
  · exact hy.inner hv
  · exact hz.inner hv

private theorem iterated_pos_on_witness_of_condDensity (p : ConditionalNormalDensity)
    {c : ℝ} (hc_pos : 0 < c)
    (hp_lb : ∀ nm : UnitSphere 3, (1 / 2 : ℝ) < nm.1 2 → c ≤ p nm stdE2CompSphere) :
    0 < scatteringOperator (dataOfCondDensity p) (fun _ ↦ 1)
      (scatteringOperator (dataOfCondDensity p) (fun _ ↦ 1) compKernel) φi0 φr0 := by
  let data := dataOfCondDensity p
  have hsys : data.systems 0 = unitShadowingSystem := rfl
  have h1p : ∀ φ, (data.systems 0).onePoint φ = 1 := fun _ ↦ rfl
  have hmask : ∀ φ, (data.systems 0).masking φ = 1 := fun _ ↦ rfl
  have h2p : ∀ k φ1 φ2, (data.systems k).twoPoint φ1 φ2 = 1 := fun _ _ _ ↦ rfl
  have h1p' : ∀ k φ, (data.systems k).onePoint φ = 1 := fun _ _ ↦ rfl
  have hmask' : ∀ k φ, (data.systems k).masking φ = 1 := fun _ _ ↦ rfl
  have hhaz : ∀ φr τ nPrev, 0 ≤ τ →
      multiscaleHazard data (ballisticState φr τ) φr nPrev = 0 := fun φr τ nPrev _ ↦
    multiscaleHazard_eq_zero_of_unitShadowing data h2p h1p' hmask' _ _ _
  have hpdf : ∀ v nm, data.condPdfs 0 nm data.nG v = p nm stdE2CompSphere := fun v nm ↦ by
    exact VelConditionalNormalDensity.ofVelIndependent_apply p nm stdE2CompSphere v
  obtain ⟨M, hM, hKL_le⟩ := compKernel_bound
  let K2 : PhaseKernel := scatteringOperator data (fun _ ↦ 1) compKernel
  have hK2_nn : IsNonneg K2 := scatteringOperator_nonneg _ _ _
  have hK2_le : ∀ a b, K2 a b ≤ M := fun a b ↦ by
    dsimp only [K2]
    rw [scatteringOperator_def]
    have hle := unitSystem_scatteringOperatorENN_le data hsys hM hKL_le a b
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa [ENNReal.toReal_ofReal hM] using this
  have htop : scatteringOperatorENN data (fun _ ↦ 1) K2 φi0 φr0 < ⊤ :=
    lt_of_le_of_lt (unitSystem_scatteringOperatorENN_le data hsys hM hK2_le φi0 φr0)
      ENNReal.ofReal_lt_top
  refine scatteringOperator_pos_of_term_zero_pos Nat.one_pos data (fun _ ↦ 1) K2
    φi0 φr0 ?_ htop
  let tf := localFrameIsoOfNormal
  have hc1_neg' : ContinuousAt (fun q : UnitSphere 3 × UnitSphere 3 ↦ tf q.1 (-stdE2))
      (nComp1, nComp2) :=
    continuousAt_localFrameIso_comp continuousAt_fst continuousAt_const euclidCross_nComp1_ne
  have hc1_two' : ContinuousAt (fun q : UnitSphere 3 × UnitSphere 3 ↦ tf q.1 ((2 : ℝ) • stdE2))
      (nComp1, nComp2) :=
    continuousAt_localFrameIso_comp continuousAt_fst continuousAt_const euclidCross_nComp1_ne
  have hc2_pos : ContinuousAt
      (fun q : UnitSphere 3 × UnitSphere 3 ↦ tf q.2 (tf q.1 (-stdE2))) (nComp1, nComp2) :=
    continuousAt_localFrameIso_comp continuousAt_snd hc1_neg' euclidCross_nComp2_ne
  have hc2_neg : ContinuousAt
      (fun q : UnitSphere 3 × UnitSphere 3 ↦ -(tf q.2 (tf q.1 (-stdE2)))) (nComp1, nComp2) :=
    hc2_pos.neg
  have hc2_two : ContinuousAt
      (fun q : UnitSphere 3 × UnitSphere 3 ↦ tf q.2 (tf q.1 ((2 : ℝ) • stdE2)))
      (nComp1, nComp2) :=
    continuousAt_localFrameIso_comp continuousAt_snd hc1_two' euclidCross_nComp2_ne
  have hc_inn : ContinuousAt
      (fun q : UnitSphere 3 × UnitSphere 3 ↦ ⟪tf q.1 (-stdE2), q.2.1⟫_ℝ) (nComp1, nComp2) :=
    hc1_neg'.inner (continuous_subtype_val.continuousAt.comp continuousAt_snd)
  have hmemU0 : -(tf nComp2 (tf nComp1 (-stdE2))) ∈ boxU := by
    rw [composed_neg_stdE2, mem_boxU_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> norm_num
  have hmemV0 : tf nComp2 (tf nComp1 ((2 : ℝ) • stdE2)) ∈ boxV := by
    rw [composed_two_stdE2, mem_boxV_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> norm_num
  have hinn0 : ⟪tf nComp1 (-stdE2), nComp2.1⟫_ℝ < -(1 / 2 : ℝ) := by
    rw [tf_nComp1_neg_stdE2, PiLp.inner_apply, Fin.sum_univ_three]
    simp [nComp2, nComp2Vec]; norm_num
  have hn1_0 : (1 / 2 : ℝ) < nComp1.1 2 := by simp [nComp1, nComp1Vec]; norm_num
  have hn2_0 : (1 / 2 : ℝ) < nComp2.1 2 := by simp [nComp2, nComp2Vec]; norm_num
  have hnhds1 : ∀ᶠ q : UnitSphere 3 × UnitSphere 3 in 𝓝 (nComp1, nComp2),
      (1 / 2 : ℝ) < q.1.1 2 :=
    (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (continuous_subtype_val.comp continuous_fst))).mem_nhds hn1_0
  have hnhds2 : ∀ᶠ q : UnitSphere 3 × UnitSphere 3 in 𝓝 (nComp1, nComp2),
      (1 / 2 : ℝ) < q.2.1 2 :=
    (isOpen_Ioi.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (continuous_subtype_val.comp continuous_snd))).mem_nhds hn2_0
  have hnhdsU : ∀ᶠ q in 𝓝 (nComp1, nComp2), -(tf q.2 (tf q.1 (-stdE2))) ∈ boxU :=
    hc2_neg.preimage_mem_nhds (isOpen_boxU.mem_nhds hmemU0)
  have hnhdsV : ∀ᶠ q in 𝓝 (nComp1, nComp2), tf q.2 (tf q.1 ((2 : ℝ) • stdE2)) ∈ boxV :=
    hc2_two.preimage_mem_nhds (isOpen_boxV.mem_nhds hmemV0)
  have hnhdsI : ∀ᶠ q in 𝓝 (nComp1, nComp2), ⟪tf q.1 (-stdE2), q.2.1⟫_ℝ < -(1 / 2 : ℝ) :=
    hc_inn.preimage_mem_nhds (isOpen_Iio.mem_nhds hinn0)
  have hprod : {q : UnitSphere 3 × UnitSphere 3 |
      (1 / 2 : ℝ) < q.1.1 2 ∧ (1 / 2 : ℝ) < q.2.1 2 ∧ -(tf q.2 (tf q.1 (-stdE2))) ∈ boxU ∧
      tf q.2 (tf q.1 ((2 : ℝ) • stdE2)) ∈ boxV ∧ ⟪tf q.1 (-stdE2), q.2.1⟫_ℝ < -(1 / 2 : ℝ)} ∈
      𝓝 (nComp1, nComp2) :=
    hnhds1.and (hnhds2.and (hnhdsU.and (hnhdsV.and hnhdsI)))
  rcases mem_nhds_prod_iff.mp hprod with ⟨U1, hU1, U2, hU2, hsub⟩
  rcases mem_nhds_iff.mp hU1 with ⟨W1, hW1_sub, hW1_open, hW1_mem⟩
  rcases mem_nhds_iff.mp hU2 with ⟨W2, hW2_sub, hW2_open, hW2_mem⟩
  have hQ_le_one : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 →
      visibleFlux (fun nm ↦ p nm stdE2CompSphere) v ≤ 1 := fun v hv ↦ by
    rw [visibleFlux_def]
    have hint : Integrable (fun nL : UnitSphere 3 ↦
        visibleFluxSmooth v nL.1 * p nL stdE2CompSphere) (sphereMeasure 3) :=
      integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable stdE2CompSphere) v
    calc ∫ nL, visibleFluxSmooth v nL.1 * p nL stdE2CompSphere ∂(sphereMeasure 3)
        ≤ ∫ nL, 1 * p nL stdE2CompSphere ∂(sphereMeasure 3) := by
          refine integral_mono hint ((p.integrable stdE2CompSphere).const_mul 1) fun nL ↦ ?_
          have hle : visibleFluxSmooth v nL.1 ≤ 1 := by
            rw [visibleFluxSmooth_def]; split_ifs
            · calc |⟪v, nL.1⟫_ℝ| ≤ ‖v‖ * ‖nL.1‖ := abs_real_inner_le_norm _ _
                _ = 1 := by rw [hv, mem_sphere_zero_iff_norm.mp nL.2, mul_one]
            · exact zero_le_one
          exact mul_le_mul_of_nonneg_right hle (p.apply_nonneg nL stdE2CompSphere)
      _ = 1 := by
          simp_rw [one_mul]
          exact p.integral_eq_one stdE2CompSphere
  have hQ_pos_of_open : ∀ (v : EuclideanSpace ℝ (Fin 3)) (W : Set (UnitSphere 3))
      (n0 : UnitSphere 3), IsOpen W → n0 ∈ W →
      (∀ nm ∈ W, (1 / 2 : ℝ) ≤ visibleFluxSmooth v nm.1) →
      (∀ nm ∈ W, c ≤ p nm stdE2CompSphere) →
      0 < visibleFlux (fun nm ↦ p nm stdE2CompSphere) v := by
    intro v W n0 hWo hn0 hvis hpW
    rw [visibleFlux_def]
    have hint : Integrable (fun nm : UnitSphere 3 ↦
        visibleFluxSmooth v nm.1 * p nm stdE2CompSphere) (sphereMeasure 3) :=
      integrable_visibleFluxSmooth_mul (fun _ ↦ p.integrable stdE2CompSphere) v
    have hnn : ∀ nm : UnitSphere 3, 0 ≤ visibleFluxSmooth v nm.1 * p nm stdE2CompSphere :=
      fun nm ↦ mul_nonneg (visibleFluxSmooth_nonneg _ _) (p.apply_nonneg nm stdE2CompSphere)
    have hW_pos : 0 < (sphereMeasure 3).real W :=
      ENNReal.toReal_pos (hWo.measure_pos (sphereMeasure 3) ⟨n0, hn0⟩).ne'
        (measure_lt_top (sphereMeasure 3) W).ne
    have hδ_pos : 0 < (1 / 2 : ℝ) * c * (sphereMeasure 3).real W := by positivity
    have hmono : (1 / 2 : ℝ) * c * (sphereMeasure 3).real W ≤
        ∫ nm in W, visibleFluxSmooth v nm.1 * p nm stdE2CompSphere ∂(sphereMeasure 3) := by
      calc (1 / 2 : ℝ) * c * (sphereMeasure 3).real W
          = ∫ _ in W, (1 / 2 : ℝ) * c ∂(sphereMeasure 3) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ nm in W, visibleFluxSmooth v nm.1 * p nm stdE2CompSphere ∂(sphereMeasure 3) := by
            refine setIntegral_mono_on
              (integrableOn_const (measure_lt_top (sphereMeasure 3) W).ne)
              hint.integrableOn hWo.measurableSet fun nm hnm ↦ ?_
            exact mul_le_mul (hvis nm hnm) (hpW nm hnm) hc_pos.le
              (visibleFluxSmooth_nonneg _ _)
    exact lt_of_lt_of_le hδ_pos (hmono.trans (setIntegral_le_integral hint (ae_of_all _ hnn)))
  have hW1_pos : 0 < sphereMeasure 3 W1 := hW1_open.measure_pos (sphereMeasure 3) ⟨nComp1, hW1_mem⟩
  have hW2_pos : 0 < sphereMeasure 3 W2 := hW2_open.measure_pos (sphereMeasure 3) ⟨nComp2, hW2_mem⟩
  have hlower_n1 : ∀ n1 ∈ W1,
      ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) * sphereMeasure 3 W2 ≤
        ENNReal.ofReal (K2 (transformPhaseState (tf n1) φi0)
          (transformPhaseState (tf n1) φr0)) := fun n1 hn1 ↦ by
    have hvis_n2 : ∀ n2 ∈ W2,
        (1 / 2 : ℝ) ≤ visibleFluxSmooth (transformPhaseState (tf n1) φi0).2.1 n2.1 :=
      fun n2 hn2 ↦ by
        obtain ⟨_, _, _, _, hI⟩ :=
          @hsub (n1, n2) (Set.mk_mem_prod (hW1_sub hn1) (hW2_sub hn2))
        rw [transformPhaseState_snd, visibleFluxSmooth_eq_neg_of_neg
          (by simpa [φi0] using hI.trans (by norm_num : -(1 / 2 : ℝ) < 0))]
        simpa [φi0] using (by linarith : 1 / 2 ≤ -⟪tf n1 (-stdE2), n2.1⟫_ℝ)
    have hp_n2 : ∀ n2 ∈ W2, c ≤ p n2 stdE2CompSphere := fun n2 hn2 ↦
      hp_lb n2 (@hsub (n1, n2) (Set.mk_mem_prod (hW1_sub hn1) (hW2_sub hn2))).2.1
    have hQpos : 0 < visibleFlux (fun nm ↦ data.condPdfs 0 nm data.nG
        (transformPhaseState (tf n1) φi0).2.1)
        (transformPhaseState (tf n1) φi0).2.1 := by
      simp_rw [hpdf]
      exact hQ_pos_of_open _ W2 nComp2 hW2_open hW2_mem hvis_n2 hp_n2
    have hQ1 : visibleFlux (fun nm ↦ data.condPdfs 0 nm data.nG
        (transformPhaseState (tf n1) φi0).2.1)
        (transformPhaseState (tf n1) φi0).2.1 ≤ 1 := by
      simp_rw [hpdf]
      exact hQ_le_one _ (by simp [φi0, transformPhaseState_snd, norm_stdE2])
    have hle_k2 : ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) * sphereMeasure 3 W2 ≤
        scatteringOperatorENN data (fun _ ↦ 1) compKernel
          (transformPhaseState (tf n1) φi0) (transformPhaseState (tf n1) φr0) := by
      rw [scatteringOperator_one_eq_singleReflection_of_zeroHazard data compKernel
        hhaz h1p hmask, singleReflectionKernelENN_def]
      calc ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) * sphereMeasure 3 W2
          = ∫⁻ _ in W2, ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c)
              ∂(sphereMeasure 3) := (setLIntegral_const W2 _).symm
        _ ≤ ∫⁻ n2 in W2, ENNReal.ofReal (singleReflectionIntegrand compKernel
              (fun _ nm ↦ data.condPdfs 0 nm data.nG _)
              (transformPhaseState (tf n1) φi0) (transformPhaseState (tf n1) φr0) n2)
              ∂(sphereMeasure 3) := by
            refine lintegral_mono_ae
              (ae_restrict_mem hW2_open.measurableSet |>.mono fun n2 hn2 ↦ ?_)
            obtain ⟨_, _, hU, hV, _⟩ :=
              @hsub (n1, n2) (Set.mk_mem_prod (hW1_sub hn1) (hW2_sub hn2))
            refine ENNReal.ofReal_le_ofReal ?_
            rw [singleReflectionIntegrand_def]
            have hcomp_lb : (3 / 25 : ℝ) ≤
                compKernel (transformPhaseState (tf n2) (transformPhaseState (tf n1) φi0))
                  (transformPhaseState (tf n2) (transformPhaseState (tf n1) φr0)) := by
              refine compKernel_pos_lower_bound ?_ ?_ ?_ ?_ ?_
              · simp only [φi0, φr0, transformPhaseState_fst, sub_self]
                exact zero_mem_unitCube3
              · simp [φi0, φr0, transformPhaseState_snd]; norm_num
              · simp [φi0, φr0, transformPhaseState_snd]; norm_num
              · simpa [φi0, transformPhaseState_snd] using hU
              · simpa [φr0, transformPhaseState_snd] using hV
            have hdiv : (1 / 2 : ℝ) ≤
                visibleFluxSmooth (transformPhaseState (tf n1) φi0).2.1 n2.1 /
                  visibleFlux (fun nm ↦ data.condPdfs 0 nm data.nG
                    (transformPhaseState (tf n1) φi0).2.1)
                    (transformPhaseState (tf n1) φi0).2.1 := by
              rw [le_div_iff₀ hQpos]
              linarith [hvis_n2 n2 hn2]
            have hp_ge : c ≤ data.condPdfs 0 n2 data.nG (transformPhaseState (tf n1) φi0).2.1 := by
              rw [hpdf]; exact hp_n2 n2 hn2
            exact mul_le_mul (mul_le_mul hcomp_lb hdiv (by norm_num)
              (compKernel_nonneg.apply _ _)) hp_ge hc_pos.le
              (mul_nonneg (compKernel_nonneg.apply _ _)
                (div_nonneg (visibleFluxSmooth_nonneg _ _) hQpos.le))
        _ ≤ ∫⁻ n2, ENNReal.ofReal (singleReflectionIntegrand compKernel
              (fun _ nm ↦ data.condPdfs 0 nm data.nG _)
              (transformPhaseState (tf n1) φi0) (transformPhaseState (tf n1) φr0) n2)
              ∂(sphereMeasure 3) := setLIntegral_le_lintegral W2 _
    have hlt_top : scatteringOperatorENN data (fun _ ↦ 1) compKernel
        (transformPhaseState (tf n1) φi0) (transformPhaseState (tf n1) φr0) ≠ ⊤ :=
      (lt_of_le_of_lt (unitSystem_scatteringOperatorENN_le data hsys hM hKL_le _ _)
        ENNReal.ofReal_lt_top).ne
    simpa [K2, scatteringOperator_def, ENNReal.ofReal_toReal hlt_top] using hle_k2
  have hvis_n1 : ∀ n1 ∈ W1, (1 / 2 : ℝ) ≤ visibleFluxSmooth φi0.2.1 n1.1 := fun n1 hn1 ↦ by
    have h1 : (1 / 2 : ℝ) < n1.1 2 :=
      (@hsub (n1, nComp2) (Set.mk_mem_prod (hW1_sub hn1) (hW2_sub hW2_mem))).1
    have hlt : ⟪φi0.2.1, n1.1⟫_ℝ < 0 := by
      rw [show φi0.2.1 = -stdE2 from rfl, inner_neg_left, stdE2_def,
        EuclideanSpace.inner_single_left]
      simp; linarith
    rw [visibleFluxSmooth_eq_neg_of_neg hlt, show φi0.2.1 = -stdE2 from rfl,
      inner_neg_left, stdE2_def, EuclideanSpace.inner_single_left]
    simp; linarith
  have hp_n1 : ∀ n1 ∈ W1, c ≤ p n1 stdE2CompSphere := fun n1 hn1 ↦
    hp_lb n1 (@hsub (n1, nComp2) (Set.mk_mem_prod (hW1_sub hn1) (hW2_sub hW2_mem))).1
  have hQpos0 : 0 < visibleFlux (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1 := by
    simp_rw [hpdf]
    exact hQ_pos_of_open _ W1 nComp1 hW1_open hW1_mem hvis_n1 hp_n1
  have hQ1_0 : visibleFlux (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1 ≤ 1 := by
    simp_rw [hpdf]
    exact hQ_le_one _ (by simp [φi0, norm_stdE2])
  rw [multiscaleOperatorTermENN_zero, multiscaleNormalHierarchyMeasure_one, lintegral_dirac]
  simp only [normalAvgMultiscaleMasking_one, multiscaleMasking_one, multiscaleOnePointShadowing_one,
    hmask, h1p, div_one, ENNReal.ofReal_one, one_mul, mul_one, multiscaleCondPdfProd_one]
  rw [multiscaleStepKernelENN_one_eq_singleReflectionKernelENN data K2 φi0 φr0 rfl,
    singleReflectionKernelENN_def]
  have hpos_const : 0 < ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) *
      sphereMeasure 3 W2 * ENNReal.ofReal ((1 / 2 : ℝ) * c) * sphereMeasure 3 W1 := by
    refine ENNReal.mul_pos (mul_ne_zero (mul_ne_zero ?_ hW2_pos.ne') ?_) hW1_pos.ne'
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine lt_of_lt_of_le hpos_const ?_
  calc ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) *
        sphereMeasure 3 W2 * ENNReal.ofReal ((1 / 2 : ℝ) * c) * sphereMeasure 3 W1
      = ∫⁻ _ in W1, (ENNReal.ofReal ((3 / 25 : ℝ) * (1 / 2) * c) *
          sphereMeasure 3 W2) * ENNReal.ofReal ((1 / 2 : ℝ) * c)
          ∂(sphereMeasure 3) := (setLIntegral_const W1 _).symm
    _ ≤ ∫⁻ n1 in W1, ENNReal.ofReal (singleReflectionIntegrand K2
          (fun _ nm ↦ data.condPdfs 0 nm data.nG _) φi0 φr0 n1)
          ∂(sphereMeasure 3) := by
        refine lintegral_mono_ae (ae_restrict_mem hW1_open.measurableSet |>.mono fun n1 hn1 ↦ ?_)
        have hdiv : (1 / 2 : ℝ) * c ≤
            (visibleFluxSmooth φi0.2.1 n1.1 / visibleFlux
              (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1) *
              data.condPdfs 0 n1 data.nG φi0.2.1 := by
          have hq : (1 / 2 : ℝ) ≤
              visibleFluxSmooth φi0.2.1 n1.1 / visibleFlux
                (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1 := by
            rw [le_div_iff₀ hQpos0]
            linarith [hvis_n1 n1 hn1]
          have hp_ge : c ≤ data.condPdfs 0 n1 data.nG φi0.2.1 := by
            rw [hpdf]; exact hp_n1 n1 hn1
          exact mul_le_mul hq hp_ge hc_pos.le
            (div_nonneg (visibleFluxSmooth_nonneg _ _) hQpos0.le)
        rw [singleReflectionIntegrand_def,
          show K2 (transformPhaseState (localFrameIsoOfNormal n1) φi0)
              (transformPhaseState (localFrameIsoOfNormal n1) φr0) *
            (visibleFluxSmooth φi0.2.1 n1.1 / visibleFlux
              (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1) *
            data.condPdfs 0 n1 data.nG φi0.2.1 =
            K2 (transformPhaseState (tf n1) φi0) (transformPhaseState (tf n1) φr0) *
              ((visibleFluxSmooth φi0.2.1 n1.1 / visibleFlux
                (fun nm ↦ data.condPdfs 0 nm data.nG φi0.2.1) φi0.2.1) *
                data.condPdfs 0 n1 data.nG φi0.2.1) from mul_assoc _ _ _,
          ENNReal.ofReal_mul (hK2_nn.apply _ _)]
        exact mul_le_mul (hlower_n1 n1 hn1) (ENNReal.ofReal_le_ofReal hdiv)
          (by positivity) (by positivity)
    _ ≤ ∫⁻ n1, ENNReal.ofReal (singleReflectionIntegrand K2
          (fun _ nm ↦ data.condPdfs 0 nm data.nG _) φi0 φr0 n1)
          ∂(sphereMeasure 3) := setLIntegral_le_lintegral W1 _

private theorem iterated_pos_on_witness :
    0 < scatteringOperator (dataUnit 1) (fun _ ↦ 1)
      (scatteringOperator (dataUnit 1) (fun _ ↦ 1) compKernel) φi0 φr0 := by
  change 0 < scatteringOperator (dataOfCondDensity compUniformCondDensity) (fun _ ↦ 1)
    (scatteringOperator (dataOfCondDensity compUniformCondDensity) (fun _ ↦ 1) compKernel) φi0 φr0
  exact iterated_pos_on_witness_of_condDensity compUniformCondDensity
    (inv_pos.mpr (sphereArea_pos (by omega))) (fun _ _ ↦ le_rfl)

private theorem iterated_pos_on_witness_upper :
    0 < scatteringOperator (dataOfCondDensity slopeInducedUpperCondDensity) (fun _ ↦ 1)
      (scatteringOperator (dataOfCondDensity slopeInducedUpperCondDensity) (fun _ ↦ 1) compKernel)
      φi0 φr0 := by
  refine iterated_pos_on_witness_of_condDensity slopeInducedUpperCondDensity
    (by positivity : 0 < Real.pi⁻¹ * (1 / 2 : ℝ)) fun nm hnm ↦ ?_
  rw [slopeInducedUpperCondDensity_apply, upperHemisphereNormalFun_def]
  exact mul_le_mul_of_nonneg_left (hnm.le.trans (le_max_left _ _))
    (inv_nonneg.mpr Real.pi_pos.le)

/-! ### 6. Disproofs of `theorem:scattering_kernel_composition` and `summation` -/

private def upperHeightSurface : MultiscaleHeightSurface 1 where
  components _ := sinHeightSurface
  nG := stdE2CompSphere
  condPdfs _ := slopeInducedUpperCondDensity
  upperHemisphere _ nCurr _ hk := by
    rw [slopeInducedUpperCondDensity_apply, upperHemisphereNormalFun_def]
    have hle : nCurr.1 2 ≤ 0 := by
      have h2 : nCurr.1 2 = ⟪nCurr.1, stdE2CompSphere.1⟫_ℝ := by
        rw [show stdE2CompSphere.1 = stdE2 from rfl, stdE2_def,
          EuclideanSpace.inner_single_right]
        simp
      linarith
    rw [max_eq_right hle, mul_zero]
  componentRealized _ := by
    refine ⟨0, 0, ?_, ?_⟩
    · intro h0
      apply sinHeightSurface_nonflat
      have hraw : sinHeightSurface.rawNormal 0 0 = stdE2 := by
        rw [HeightSurface.rawNormal_eq_vec3OfXY_neg_slope, h0, neg_zero]
        ext i; fin_cases i <;> simp [vec3OfXY_def, stdE2_apply]
      rw [localNormal_heightSurface_eq, hraw, norm_stdE2, inv_one, one_smul]
    · rw [slopeInducedUpperCondDensity_apply, upperHemisphereNormalFun_def]
      have hloc : (sinHeightSurface.localNormalInFrame stdE2CompSphere 0 0).1 =
          sinHeightSurface.toLevelSetSurface.localNormal
            (vec3OfXY 0 (sinHeightSurface.ξ (0, 0))) 0 :=
        HeightSurface.localNormalInFrame_stdE2 rfl sinHeightSurface 0 0
      have hpos2 : 0 < (sinHeightSurface.localNormalInFrame stdE2CompSphere 0 0).1 2 := by
        rw [hloc, localNormal_heightSurface_eq, PiLp.smul_apply, smul_eq_mul,
          HeightSurface.rawNormal_two, mul_one]
        have hne : sinHeightSurface.rawNormal 0 0 ≠ 0 := fun h ↦ by
          have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
          simp at h2
        exact inv_pos.mpr (norm_pos_iff.mpr hne)
      exact mul_pos (inv_pos.mpr Real.pi_pos) (lt_max_of_lt_left hpos2)

/-- Disproof of the operator composition identity (`eq:scattering_operator_composition`,
`SatisfiesCompositionEquation 1 1`) using `compKernel`. -/
theorem erratum_compositionEquation_false : ¬ SatisfiesCompositionEquation 1 1 := by
  intro hcomp
  obtain ⟨data12, hEq⟩ := (SatisfiesCompositionEquation_def 1 1).mp hcomp
    (dataUnit 1) (dataUnit 1) compKernel
    (fun _ ↦ unitShadowingSystem_admissible) (fun _ ↦ unitShadowingSystem_admissible)
    compKernel_mem_kernelSet
  have h0 := hEq φi0 φr0
  rw [composite_vanishes_on_witness 2 data12] at h0
  linarith [iterated_pos_on_witness]

/-- Disproof of `theorem:scattering_kernel_composition` (`SatisfiesCompositionAdmissibility 1 1`)
using `compKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0`. -/
theorem erratum_compositionAdmissibility_false : ¬ SatisfiesCompositionAdmissibility 1 1 := by
  intro hadm
  obtain ⟨data12, hEq, _⟩ := (SatisfiesCompositionAdmissibility_def 1 1).mp hadm
    (dataUnit 1) (dataUnit 1) compKernel compFφ0
    (fun _ ↦ unitShadowingSystem_admissible) (fun _ ↦ unitShadowingSystem_admissible)
    compKernel_mem_pointwise
  have h0 := hEq φi0 φr0
  rw [composite_vanishes_on_witness 2 data12] at h0
  linarith [iterated_pos_on_witness]

/-- Disproof of `theorem:scattering_kernel_summation` (`SatisfiesSummationActionLaw`,
`eq:scattering_operator_summation`) using non-flat height surfaces `H1, H2` (`sinHeightSurface`),
slope-induced upper-hemisphere density `slopeInducedUpperCondDensity`, and `compKernel`. -/
theorem erratum_summationActionLaw_false : ¬ SatisfiesSummationActionLaw := by
  intro hsum
  let H1 : MultiscaleHeightSurface 1 := upperHeightSurface
  let H2 : MultiscaleHeightSurface 1 := upperHeightSurface
  let dataUpper : MultiscaleShadowingData 1 := dataOfCondDensity slopeInducedUpperCondDensity
  have hact := ((SatisfiesSummationActionLaw_def).mp hsum).2 1 1 Nat.one_pos Nat.one_pos
    H1 H2 dataUpper dataUpper compKernel rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    (fun _ ↦ unitShadowingSystem_admissible) (fun _ ↦ unitShadowingSystem_admissible)
    compKernel_mem_kernelSet φi0 φr0
  have hsm : smoothScatteringOperator dataUpper compKernel =
      scatteringOperator dataUpper (fun _ ↦ 1) compKernel := by
    ext a b; exact smoothScatteringOperator_def _ _ a b
  rw [smoothScatteringOperator_def, heightSurfaceScatteringOperator_def,
    smoothScatteringOperator_def, hsm] at hact
  have hvan : scatteringOperator
      (heightSurfaceShadowingData (H1.append H2 rfl) (Fin.append dataUpper.systems
        dataUpper.systems)) (fun _ ↦ 1) compKernel φi0 φr0 = 0 :=
    composite_vanishes_on_witness 2 _
  change scatteringOperator dataUpper (fun _ ↦ 1)
      (scatteringOperator dataUpper (fun _ ↦ 1) compKernel) φi0 φr0 =
      scatteringOperator (heightSurfaceShadowingData (H1.append H2 rfl)
        (Fin.append dataUpper.systems dataUpper.systems)) (fun _ ↦ 1) compKernel φi0 φr0
    at hact
  rw [hvan] at hact
  have hpos : 0 < scatteringOperator dataUpper (fun _ ↦ 1)
      (scatteringOperator dataUpper (fun _ ↦ 1) compKernel) φi0 φr0 :=
    iterated_pos_on_witness_upper
  linarith

/-- Hypothesis-certified counterexample witness for `theorem:scattering_kernel_composition` and
`theorem:scattering_kernel_summation`: both `dataU` and `dataH` (paired with non-flat
`upperHeightSurface`) satisfy all standing single-scale shadowing axioms plus
`HasMultiscaleShadowingCondition1` and `HasMultiscaleShadowingCondition2`, `compKernel` lies in
`pointwiseScatteringKernelSet` and `kernelSet`, every single composite operator vanishes on
`((0, -stdE2, 0), (0, (2 : ℝ) • stdE2, 5 / 4))`, and iterated application is strictly
positive for both `dataU` and `dataH`. -/
theorem compCounterexample_hypotheses_satisfied :
    ∃ (dataU : MultiscaleShadowingData 1) (H : MultiscaleHeightSurface 1)
      (dataH : MultiscaleShadowingData 1),
      (∀ k, HasShadowingLimits (dataU.systems k) ∧
        HasTimeReversalSymmetry (dataU.systems k) ∧
        HasShadowingReciprocity (dataU.systems k) ∧
        HasCorrectedHazardRate (dataU.systems k) ∧
        HasShadowingIntegralCondition (dataU.systems k)) ∧
      HasMultiscaleShadowingCondition1 dataU ∧
      HasMultiscaleShadowingCondition2 dataU ∧
      (∀ k, HasShadowingLimits (dataH.systems k) ∧
        HasTimeReversalSymmetry (dataH.systems k) ∧
        HasShadowingReciprocity (dataH.systems k) ∧
        HasCorrectedHazardRate (dataH.systems k) ∧
        HasShadowingIntegralCondition (dataH.systems k)) ∧
      HasMultiscaleShadowingCondition1 dataH ∧
      HasMultiscaleShadowingCondition2 dataH ∧
      H.nG = dataH.nG ∧
      (∀ k, dataH.condPdfs k = VelConditionalNormalDensity.ofVelIndependent (H.condPdfs k)) ∧
      compKernel ∈ pointwiseScatteringKernelSet (fun v ↦ visibleFluxSmooth v stdE2) compFφ0 ∧
      compKernel ∈ kernelSet ∧
      (∀ (m : ℕ) (data12 : MultiscaleShadowingData m),
        scatteringOperator data12 (fun _ ↦ 1) compKernel
          (0, -stdE2, 0) (0, (2 : ℝ) • stdE2, 5 / 4) = 0) ∧
      0 < smoothScatteringOperator dataU (smoothScatteringOperator dataU compKernel)
        (0, -stdE2, 0) (0, (2 : ℝ) • stdE2, 5 / 4) ∧
      0 < smoothScatteringOperator dataH (smoothScatteringOperator dataH compKernel)
        (0, -stdE2, 0) (0, (2 : ℝ) • stdE2, 5 / 4) := by
  have hcU := unitData_cond12 compUniformCondDensity
  have hcH := unitData_cond12 slopeInducedUpperCondDensity
  have hsmU : smoothScatteringOperator (dataOfCondDensity compUniformCondDensity) compKernel =
      scatteringOperator (dataOfCondDensity compUniformCondDensity) (fun _ ↦ 1) compKernel := by
    ext a b; exact smoothScatteringOperator_def _ _ a b
  have hsmH : smoothScatteringOperator (dataOfCondDensity slopeInducedUpperCondDensity)
      compKernel =
      scatteringOperator (dataOfCondDensity slopeInducedUpperCondDensity)
        (fun _ ↦ 1) compKernel := by
    ext a b; exact smoothScatteringOperator_def _ _ a b
  refine ⟨dataOfCondDensity compUniformCondDensity, upperHeightSurface,
    dataOfCondDensity slopeInducedUpperCondDensity,
    (fun _ ↦ unitShadowingSystem_admissible), hcU.1, hcU.2,
    (fun _ ↦ unitShadowingSystem_admissible), hcH.1, hcH.2, rfl, (fun _ ↦ rfl),
    compKernel_mem_pointwise, compKernel_mem_kernelSet, composite_vanishes_on_witness, ?_, ?_⟩
  · rw [smoothScatteringOperator_def, hsmU]
    exact iterated_pos_on_witness
  · rw [smoothScatteringOperator_def, hsmH]
    exact iterated_pos_on_witness_upper

end

end Papers.arxiv_2605_31109

end
